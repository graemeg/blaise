{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for Security.Gcm, AES-GCM (NIST SP 800-38D).  Every vector runs
  with software AES and GHASH and, where the CPU has AES and carry-less
  multiply instructions, with both in hardware.  Self-registers via the
  initialization section. }

unit Gcm.Tests;

interface

uses
  blaise.testing, SysUtils, Security.Aes, Security.Gcm, CipherTest.Support, OpenSSL.Reference;

type
  TGcmTests = class(TTestCase)
  private
    procedure NeedHardware;
    { Encrypts and expects ACipher and ATag, then decrypts and expects
      APlain (hex arguments; the tag length is ATag's). }
    procedure CheckGcm(const ALabel: string; AImpl: TAesImplementation;
      const AKey, AIV, AAad, APlain, ACipher, ATag: string);
    procedure CheckMcGrewViega(AImpl: TAesImplementation);
    procedure CheckCavpAndShortForms(AImpl: TAesImplementation);
  published
    { The GCM specification's test cases 1 to 18 (McGrew and Viega, "The
      Galois/Counter Mode of Operation", as in NIST's revised GCM spec):
      AES-128, AES-192 and AES-256, with and without AAD, 96-bit, 64-bit
      and 480-bit IVs. }
    procedure TestSpecCases_Software;
    procedure TestSpecCases_Hardware;
    { NIST CAVP gcmEncryptExtIV128.rsp and gcmDecrypt128.rsp samples (the
      decrypt sample with Result FAIL must be rejected), and Go's
      crypto/cipher gcm_test.go cases with an 8-bit nonce and 15- to
      12-byte tags. }
    procedure TestCavpAndNonStandardSizes_Software;
    procedure TestCavpAndNonStandardSizes_Hardware;
    { A flipped bit in the ciphertext, the tag, the AAD or the IV makes
      decryption fail, return no plaintext and zero the output buffer. }
    procedure TestTampering_Rejected;
    { Seal gives ciphertext || tag and Open reverses it; Open of something
      shorter than a tag fails. }
    procedure TestSealOpen;
    { Random keys, IVs (12 bytes and other lengths), AAD and lengths: the
      software and default paths agree with each other and with OpenSSL's
      aes-*-gcm (ignored without OpenSSL 3). }
    procedure TestMatchesOpenSsl_Random;
    { An empty IV and an unsupported tag length raise EAesError. }
    procedure TestBadParameters_Raise;
  end;

implementation

const
  K3 = 'feffe9928665731c6d6a8f9467308308';
  P64 = 'd9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a72'
    + '1c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b391aafd255';
  P60 = 'd9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a72'
    + '1c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b39';
  A20 = 'feedfacedeadbeeffeedfacedeadbeefabaddad2';
  IV96 = 'cafebabefacedbaddecaf888';
  IV64 = 'cafebabefacedbad';
  IV480 = '9313225df88406e555909c5aff5269aa6a7a9538534f7da1e4c303d2a318a728'
    + 'c3c0c95156809539fcf0e2429a6b525416aedbf5a0de6a57a637b39b';
  Z12 = '000000000000000000000000';
  Z16 = '00000000000000000000000000000000';

procedure TGcmTests.NeedHardware;
begin
  if not (AesHardwareAvailable() and ClmulHardwareAvailable()) then
    Ignore('this CPU has no AES or carry-less multiply instructions');
end;

procedure TGcmTests.CheckGcm(const ALabel: string; AImpl: TAesImplementation;
  const AKey, AIV, AAad, APlain, ACipher, ATag: string);
var
  G: TAesGcm;
  C, T, P: string;
begin
  G := TAesGcm.Create(UnHex(AKey), AImpl);
  G.Encrypt(UnHex(AIV), UnHex(AAad), UnHex(APlain), C, T, Length(ATag) div 2);
  AssertEquals(ALabel + ' ciphertext', ACipher, ToHex(C));
  AssertEquals(ALabel + ' tag', ATag, ToHex(T));
  AssertTrue(ALabel + ' decrypts', G.Decrypt(UnHex(AIV), UnHex(AAad), UnHex(ACipher),
    UnHex(ATag), P, Length(ATag) div 2));
  AssertEquals(ALabel + ' plaintext', APlain, ToHex(P));
end;

procedure TGcmTests.CheckMcGrewViega(AImpl: TAesImplementation);
const
  K9 = K3 + 'feffe9928665731c';
  K15 = K3 + K3;
begin
  { GCM spec test cases 1-6: AES-128 }
  CheckGcm('case 1', AImpl, Z16, Z12, '', '', '', '58e2fccefa7e3061367f1d57a4e7455a');
  CheckGcm('case 2', AImpl, Z16, Z12, '', Z16, '0388dace60b6a392f328c2b971b2fe78',
    'ab6e47d42cec13bdf53a67b21257bddf');
  CheckGcm('case 3', AImpl, K3, IV96, '', P64,
    '42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e'
    + '21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091473f5985',
    '4d5c2af327cd64a62cf35abd2ba6fab4');
  CheckGcm('case 4', AImpl, K3, IV96, A20, P60,
    '42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e'
    + '21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091',
    '5bc94fbc3221a5db94fae95ae7121a47');
  CheckGcm('case 5', AImpl, K3, IV64, A20, P60,
    '61353b4c2806934a777ff51fa22a4755699b2a714fcdc6f83766e5f97b6c7423'
    + '73806900e49f24b22b097544d4896b424989b5e1ebac0f07c23f4598',
    '3612d2e79e3b0785561be14aaca2fccb');
  CheckGcm('case 6', AImpl, K3, IV480, A20, P60,
    '8ce24998625615b603a033aca13fb894be9112a5c3a211a8ba262a3cca7e2ca7'
    + '01e4a9a4fba43c90ccdcb281d48c7c6fd62875d2aca417034c34aee5',
    '619cc5aefffe0bfa462af43c1699d050');
  { GCM spec test cases 7-12: AES-192 }
  CheckGcm('case 7', AImpl, Z16 + '0000000000000000', Z12, '', '', '',
    'cd33b28ac773f74ba00ed1f312572435');
  CheckGcm('case 8', AImpl, Z16 + '0000000000000000', Z12, '', Z16,
    '98e7247c07f0fe411c267e4384b0f600', '2ff58d80033927ab8ef4d4587514f0fb');
  CheckGcm('case 9', AImpl, K9, IV96, '', P64,
    '3980ca0b3c00e841eb06fac4872a2757859e1ceaa6efd984628593b40ca1e19c'
    + '7d773d00c144c525ac619d18c84a3f4718e2448b2fe324d9ccda2710acade256',
    '9924a7c8587336bfb118024db8674a14');
  CheckGcm('case 10', AImpl, K9, IV96, A20, P60,
    '3980ca0b3c00e841eb06fac4872a2757859e1ceaa6efd984628593b40ca1e19c'
    + '7d773d00c144c525ac619d18c84a3f4718e2448b2fe324d9ccda2710',
    '2519498e80f1478f37ba55bd6d27618c');
  CheckGcm('case 11', AImpl, K9, IV64, A20, P60,
    '0f10f599ae14a154ed24b36e25324db8c566632ef2bbb34f8347280fc4507057'
    + 'fddc29df9a471f75c66541d4d4dad1c9e93a19a58e8b473fa0f062f7',
    '65dcc57fcf623a24094fcca40d3533f8');
  CheckGcm('case 12', AImpl, K9, IV480, A20, P60,
    'd27e88681ce3243c4830165a8fdcf9ff1de9a1d8e6b447ef6ef7b79828666e45'
    + '81e79012af34ddd9e2f037589b292db3e67c036745fa22e7e9b7373b',
    'dcf566ff291c25bbb8568fc3d376a6d9');
  { GCM spec test cases 13-18: AES-256 }
  CheckGcm('case 13', AImpl, Z16 + Z16, Z12, '', '', '',
    '530f8afbc74536b9a963b4f1c4cb738b');
  CheckGcm('case 14', AImpl, Z16 + Z16, Z12, '', Z16,
    'cea7403d4d606b6e074ec5d3baf39d18', 'd0d1c8a799996bf0265b98b5d48ab919');
  CheckGcm('case 15', AImpl, K15, IV96, '', P64,
    '522dc1f099567d07f47f37a32a84427d643a8cdcbfe5c0c97598a2bd2555d1aa'
    + '8cb08e48590dbb3da7b08b1056828838c5f61e6393ba7a0abcc9f662898015ad',
    'b094dac5d93471bdec1a502270e3cc6c');
  CheckGcm('case 16', AImpl, K15, IV96, A20, P60,
    '522dc1f099567d07f47f37a32a84427d643a8cdcbfe5c0c97598a2bd2555d1aa'
    + '8cb08e48590dbb3da7b08b1056828838c5f61e6393ba7a0abcc9f662',
    '76fc6ece0f4e1768cddf8853bb2d551b');
  CheckGcm('case 17', AImpl, K15, IV64, A20, P60,
    'c3762df1ca787d32ae47c13bf19844cbaf1ae14d0b976afac52ff7d79bba9de0'
    + 'feb582d33934a4f0954cc2363bc73f7862ac430e64abe499f47c9b1f',
    '3a337dbf46a792c45e454913fe2ea8f2');
  CheckGcm('case 18', AImpl, K15, IV480, A20, P60,
    '5a8def2f0c9e53f1f75d7853659e2a20eeb2b22aafde6419a058ab4f6f746bf4'
    + '0fc0c3b780f244452da3ebf1c5d82cdea2418997200ef82e44ae7e3f',
    'a44a8266ee1c8eb0c8b5d4cf5ae9f19a');
end;

procedure TGcmTests.CheckCavpAndShortForms(AImpl: TAesImplementation);
var
  G: TAesGcm;
  P: string;
begin
  { CAVP gcmEncryptExtIV128.rsp, [Keylen = 128] [IVlen = 96] [PTlen = 0]
    [AADlen = 0] [Taglen = 128], Count = 0 }
  CheckGcm('ExtIV128 0', AImpl, '11754cd72aec309bf52f7687212e8957',
    '3c819d9a9bed087615030b65', '', '', '', '250327c674aaf477aef2675748cf6971');
  { CAVP gcmDecrypt128.rsp, same section, Count = 0 (passes) }
  G := TAesGcm.Create(UnHex('cf063a34d4a9a76c2c86787d3f96db71'), AImpl);
  AssertTrue('gcmDecrypt128 count 0 passes', G.Decrypt(UnHex('113b9785971864c83b01c787'),
    '', '', UnHex('72ac8493e3a5228b5d130a69d2510e42'), P));
  AssertEquals('gcmDecrypt128 count 0 plaintext', '', P);
  { CAVP gcmDecrypt128.rsp, same section, Count = 1: Result FAIL }
  G := TAesGcm.Create(UnHex('a49a5e26a2f8cb63d05546c2a62f5343'), AImpl);
  AssertFalse('gcmDecrypt128 count 1 FAIL', G.Decrypt(UnHex('907763b19b9b4ab6bd4f0281'),
    '', '', UnHex('a2be08210d8c470a8df6e8fbd79ec5cf'), P));
  { Go crypto/cipher gcm_test.go: "These cases test non-standard nonce
    sizes" (a one-byte nonce) }
  CheckGcm('Go nonce 05', AImpl, '1672c3537afa82004c6b8a46f6f0d026', '05', '', '', '',
    '8e2ad721f9455f74d8b53d3141f27e8e');
  CheckGcm('Go nonce 75', AImpl, '9a4fea86a621a91ab371e492457796c0', '75',
    '4f6e2585c161f05a9ae1f2f894e9f0ab52b45d0f',
    'ca6131faf0ff210e4e693d6c31c109fc5b6f54224eb120f37de31dc59ec669b6',
    '5698c0a384241d30004290aac56bb3ece6fe8eacc5c4be98954deb9c3ff6aebf',
    '5d50e1af100509e1fba2a5e8a0af9670');
  { Go crypto/cipher gcm_test.go: "These cases test non-standard tag sizes" }
  CheckGcm('Go tag 15', AImpl, '89c54b0d3bc3c397d5039058c220685f',
    'bc7f45c00868758d62d4bb4d', '48d16cda0337105a50e2ed76fd18e114',
    '582670b0baf5540a3775b6615605bd05', 'fc2d4c4eee2209ddbba6663c02765e69',
    '55e783b00156f5da0446e2970b877f');
  CheckGcm('Go tag 14', AImpl, 'bad6049678bf75c9087b3e3ae7e72c13',
    'a0a017b83a67d8f1b883e561', 'f7c27b51d5367161dc2ff1e9e3edc6f2',
    'a1be93012f05a1958440f74a5311f4a1', '36f032f7e3dc3275ca22aedcdc68436b',
    '99a2227f8bb69d45ea5d8842cd08');
  CheckGcm('Go tag 13', AImpl, '66a3c722ccf9709525650973ecc100a9',
    '1621d42d3a6d42a2d2bf9494', 'd7a9b6523b8827068a6354a6d166c6b9',
    '61fa9dbbed2190fbc2ffabf5d2ea4ff8', 'fef3b20f40e08a49637cc82f4c89b860',
    '3fd5c0132acfab97b5fff651c4');
  CheckGcm('Go tag 12', AImpl, '562ae8aadb8d23e0f271a99a7d1bd4d1',
    'f7a5e2399413b89b6ad31aff', '2b9680b886b3efb7c6354b38c63b5373',
    'bbdc3504d803682aa08a773cde5f231a', 'e2b7e5ed5ff27fc8664148f5a628a46d',
    'cbf2015184fffb82f2651c36');
end;

procedure TGcmTests.TestSpecCases_Software;
begin
  CheckMcGrewViega(aiSoftware);
end;

procedure TGcmTests.TestSpecCases_Hardware;
begin
  NeedHardware();
  CheckMcGrewViega(aiHardware);
end;

procedure TGcmTests.TestCavpAndNonStandardSizes_Software;
begin
  CheckCavpAndShortForms(aiSoftware);
end;

procedure TGcmTests.TestCavpAndNonStandardSizes_Hardware;
begin
  NeedHardware();
  CheckCavpAndShortForms(aiHardware);
end;

{ Flips bit 0 of byte AIdx of S. }
function Flip(const S: string; AIdx: Int): string;
begin
  Result := Copy(S, 0, AIdx) + Chr(Byte(S[AIdx]) xor 1)
    + Copy(S, AIdx + 1, Length(S) - AIdx - 1);
end;

procedure TGcmTests.TestTampering_Rejected;
var
  G: TAesGcm;
  IV, Aad, Plain, C, T, P, Buf: string;
  I: Int;
  AllZero: Boolean;
begin
  G := TAesGcm.Create(UnHex(K3));
  IV := UnHex(IV96);
  Aad := UnHex(A20);
  Plain := UnHex(P60);
  G.Encrypt(IV, Aad, Plain, C, T);
  AssertTrue('untouched', G.Decrypt(IV, Aad, C, T, P));
  AssertFalse('ciphertext bit', G.Decrypt(IV, Aad, Flip(C, 17), T, P));
  AssertEquals('no plaintext after a bad ciphertext', '', P);
  AssertFalse('tag bit', G.Decrypt(IV, Aad, C, Flip(T, 15), P));
  AssertEquals('no plaintext after a bad tag', '', P);
  AssertFalse('AAD bit', G.Decrypt(IV, Flip(Aad, 0), C, T, P));
  AssertFalse('IV bit', G.Decrypt(Flip(IV, 11), Aad, C, T, P));
  { a tag of t bytes is the first t bytes of the full tag (MSB_t), so a
    truncated tag would verify as a shorter one: the tag length is fixed by
    the caller (16 by default), never taken from the tag it is given }
  AssertFalse('truncated tag rejected at the default length',
    G.Decrypt(IV, Aad, C, Copy(T, 0, 12), P));
  AssertEquals('no plaintext for a truncated tag', '', P);
  AssertFalse('4-byte prefix rejected at the default length',
    G.Decrypt(IV, Aad, C, Copy(T, 0, 4), P));
  AssertFalse('long tag rejected', G.Decrypt(IV, Aad, C, T + 'x', P));
  AssertTrue('12-byte tag accepted when 12 is asked for',
    G.Decrypt(IV, Aad, C, Copy(T, 0, 12), P, 12));
  AssertFalse('truncated, then altered', G.Decrypt(IV, Aad, C, Flip(Copy(T, 0, 12), 3), P, 12));
  AssertFalse('missing AAD', G.Decrypt(IV, '', C, T, P));
  { in place: on failure the buffer is zeroed, not left as ciphertext or
    turned into plaintext }
  Buf := Copy(C, 0, Length(C));
  T := Flip(T, 0);
  AssertFalse('in place, bad tag', G.DecryptBuf(IV, Aad, Pointer(Buf), Pointer(Buf),
    Length(Buf), Pointer(T), 16));
  AllZero := True;
  for I := 0 to Length(Buf) - 1 do
    if Byte(Buf[I]) <> 0 then
      AllZero := False;
  AssertTrue('buffer zeroed', AllZero);
end;

procedure TGcmTests.TestSealOpen;
var
  G: TAesGcm;
  S, P, C, T: string;
begin
  G := TAesGcm.Create(UnHex(K3 + K3));
  S := G.Seal(UnHex(IV96), UnHex(A20), UnHex(P60));
  G.Encrypt(UnHex(IV96), UnHex(A20), UnHex(P60), C, T);
  AssertEquals('ciphertext || tag', ToHex(C) + ToHex(T), ToHex(S));
  AssertTrue('opens', G.Open(UnHex(IV96), UnHex(A20), S, P));
  AssertEquals('plaintext', P60, ToHex(P));
  AssertFalse('shorter than a tag', G.Open(UnHex(IV96), UnHex(A20), Copy(S, 0, 15), P));
  AssertEquals('no plaintext', '', P);
  S := G.Seal(UnHex(IV96), '', '', 12);
  AssertEquals('empty message, 12-byte tag', 12, Length(S));
  AssertTrue('opens the empty message', G.Open(UnHex(IV96), '', S, P, 12));
  AssertEquals('empty plaintext', '', P);
end;

procedure TGcmTests.TestMatchesOpenSsl_Random;
var
  R: TTestBytes;
  Soft, Auto: TAesGcm;
  Key, IV, Aad, Plain, Want, WantTag, C, T, P: string;
  I, KeyLen, IVLen: Int;
  Have: Boolean;
begin
  Have := OsslCiphersAvailable();
  R := TTestBytes.Create(380038);
  for I := 0 to 59 do
  begin
    KeyLen := 16 + 8 * (I mod 3);
    Key := R.Bytes(KeyLen);
    IVLen := 12;
    if (I mod 5) = 4 then
      IVLen := 1 + R.Below(70);
    IV := R.Bytes(IVLen);
    Aad := R.Bytes(R.Below(80));
    Plain := R.Bytes(R.Below(700));
    if (I mod 10) = 0 then
      Plain := R.Bytes(4096 + R.Below(32));
    Soft := TAesGcm.Create(Key, aiSoftware);
    Auto := TAesGcm.Create(Key);
    Soft.Encrypt(IV, Aad, Plain, Want, WantTag);
    Auto.Encrypt(IV, Aad, Plain, C, T);
    AssertEquals('default ciphertext ' + IntToStr(I), ToHex(Want), ToHex(C));
    AssertEquals('default tag ' + IntToStr(I), ToHex(WantTag), ToHex(T));
    AssertTrue('decrypts ' + IntToStr(I), Auto.Decrypt(IV, Aad, C, T, P));
    AssertEquals('round trip ' + IntToStr(I), ToHex(Plain), ToHex(P));
    if Have then
    begin
      C := OsslGcmEncrypt(Key, IV, Aad, Plain, 16, T);
      AssertEquals('OpenSSL ciphertext ' + IntToStr(I), ToHex(C), ToHex(Want));
      AssertEquals('OpenSSL tag ' + IntToStr(I), ToHex(T), ToHex(WantTag));
    end;
  end;
  if not Have then
    Ignore('OpenSSL 3 libcrypto not found (software and default paths agreed)');
end;

procedure TGcmTests.TestBadParameters_Raise;
var
  G: TAesGcm;
  C, T: string;
  Raised: Boolean;
begin
  G := TAesGcm.Create(UnHex(K3));
  Raised := False;
  try
    G.Encrypt('', '', 'abc', C, T);
  except
    on E: EAesError do
      Raised := True;
  end;
  AssertTrue('empty IV', Raised);
  Raised := False;
  try
    G.Encrypt(UnHex(IV96), '', 'abc', C, T, 10);
  except
    on E: EAesError do
      Raised := True;
  end;
  AssertTrue('10-byte tag', Raised);
  Raised := False;
  try
    G := TAesGcm.Create(UnHex('0011'));
  except
    on E: EAesError do
      Raised := True;
  end;
  AssertTrue('2-byte key', Raised);
end;

initialization
  RegisterTest(TGcmTests);

end.
