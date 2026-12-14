{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for Security.Crypto (SHA-1), including the Base64-composed WebSocket
  handshake.  Self-registers via the initialization section. }

unit Crypto.Tests;

interface

uses
  blaise.testing, SysUtils, Security.Crypto, Encoding.Base64, StrUtils;

type
  TCryptoTests = class(TTestCase)
  published
    procedure TestSha1Hex_KnownVectors;
    procedure TestSha1_DigestLength;
    procedure TestSha1Base64_WebSocketHandshake;
    procedure TestSha256Hex_KnownVectors;
    procedure TestSha256_DigestLength;
    procedure TestSha256Hex_BoundaryVectors;
    procedure TestMd5Hex_KnownVectors;
    procedure TestMd5_DigestLength;
    procedure TestHmacSha256Hex_KnownVectors;
    procedure TestHmacSha256_DigestLength;
    procedure TestHmacSha256Hex_LongKey;
    procedure TestConstantTimeEqual;
    procedure TestSha512Hex_KnownVectors;
    procedure TestSha512_DigestLength;
    procedure TestSha512Hex_PaddingBoundaries;
    procedure TestDigest_ChunkedUpdatesMatchOneShot;
    procedure TestDigest_MillionAs;
    procedure TestDigest_FinishResetsForReuse;
    procedure TestDigest_UpdateFile;
    procedure TestDigest_Sizes;
  end;

  { HMAC (RFC 2104) over any THashDigest: the RFC 4231 vectors for
    HMAC-SHA-256 and HMAC-SHA-512, the RFC 2202 vectors for HMAC-SHA-1,
    the incremental THmac, and the wiping of key material. }
  THmacTests = class(TTestCase)
  published
    procedure TestHmacSha256_Rfc4231;
    procedure TestHmacSha512_Rfc4231;
    procedure TestHmacSha1_Rfc2202;
    procedure TestHmac_GenericMatchesNamed;
    procedure TestHmac_IncrementalMatchesOneShot;
    procedure TestHmac_FinishRestartsWithSameKey;
    procedure TestHmac_MacSize;
    procedure TestDigest_BlockSize;
    procedure TestDigest_WipeClearsBufferedBytes;
  end;

  { SHA-384 (FIPS 180-4 section 6.5): SHA-512 with its own initial hash
    value, truncated to 384 bits; and HMAC-SHA-384 through THmac. }
  TSha384Tests = class(TTestCase)
  published
    { The NIST CSRC example values for SHA-384 (SHA384.pdf, "Examples with
      Intermediate Values"): the one-block message "abc" and the two-block
      896-bit message; the empty message and the 448-bit message as the
      NIST CAVP SHA384ShortMsg.rsp / byte-oriented vectors give them. }
    procedure TestSha384Hex_KnownVectors;
    { Lengths either side of the 112-byte point where the 128-bit length no
      longer fits in the last block, and of the block size. }
    procedure TestSha384Hex_PaddingBoundaries;
    { The "one million 'a'" vector (FIPS 180-2 appendix D.3), fed 1000
      bytes at a time. }
    procedure TestSha384_MillionAs;
    { DigestSize 48, BlockSize 128, Finish returns 48 bytes. }
    procedure TestSha384_Sizes;
    { SHA-384 and SHA-512 share the compression function but are different
      algorithms: neither may continue from the other's state. }
    procedure TestSha384_AssignRejectsOtherAlgorithm;
    { RFC 4231 section 4.2 to 4.8, test cases 1 to 7, for HMAC-SHA-384. }
    procedure TestHmacSha384_Rfc4231;
    { THmac over TSha384Digest equals the named HmacSha384. }
    procedure TestHmacSha384_GenericMatchesNamed;
  end;

implementation

procedure TCryptoTests.TestSha1Hex_KnownVectors;
begin
  { FIPS / well-known SHA-1 test vectors. }
  AssertEquals('empty', 'da39a3ee5e6b4b0d3255bfef95601890afd80709', Sha1Hex(''));
  AssertEquals('abc',   'a9993e364706816aba3e25717850c26c9cd0d89d', Sha1Hex('abc'));
  AssertEquals('quick brown fox',
    '2fd4e1c67a2d28fced849ee1bb76e7391b93eb12',
    Sha1Hex('The quick brown fox jumps over the lazy dog'));
end;

procedure TCryptoTests.TestSha1_DigestLength;
begin
  AssertEquals('raw digest is 20 bytes', 20, Length(Sha1('anything')));
end;

procedure TCryptoTests.TestSha1Base64_WebSocketHandshake;
const
  GUID = '258EAFA5-E914-47DA-95CA-C5AB0DC85B11';
begin
  { RFC 6455 example: Sec-WebSocket-Accept = base64(sha1(key + GUID)). }
  AssertEquals('ws accept',
    's3pPLMBiTxaQ9kYGzzhZRbK+xOo=',
    Base64Encode(Sha1('dGhlIHNhbXBsZSBub25jZQ==' + GUID)));
end;

procedure TCryptoTests.TestSha256Hex_KnownVectors;
begin
  { NIST CAVP / FIPS 180-4 SHA-256 test vectors. }
  AssertEquals('empty',
    'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855',
    Sha256Hex(''));
  AssertEquals('abc',
    'ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad',
    Sha256Hex('abc'));
  AssertEquals('448-bit (56 bytes, 2-block)',
    '248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1',
    Sha256Hex('abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq'));
  AssertEquals('896-bit (112 bytes, multi-block)',
    'cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1',
    Sha256Hex('abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu'));
end;

procedure TCryptoTests.TestSha256_DigestLength;
begin
  AssertEquals('raw digest is 32 bytes', 32, Length(Sha256('anything')));
end;

procedure TCryptoTests.TestSha256Hex_BoundaryVectors;
begin
  { 55 bytes: padding (0x80 + 8-byte length = 9 bytes) fits in one 64-byte block. }
  AssertEquals('55-byte single-block boundary',
    '9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318',
    Sha256Hex('aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa'));
end;

procedure TCryptoTests.TestMd5Hex_KnownVectors;
begin
  { RFC 1321 Appendix A.5 — all 7 test vectors. }
  AssertEquals('empty',
    'd41d8cd98f00b204e9800998ecf8427e', Md5Hex(''));
  AssertEquals('a',
    '0cc175b9c0f1b6a831c399e269772661', Md5Hex('a'));
  AssertEquals('abc',
    '900150983cd24fb0d6963f7d28e17f72', Md5Hex('abc'));
  AssertEquals('message digest',
    'f96b697d7cb7938d525a2f31aaf161d0', Md5Hex('message digest'));
  AssertEquals('a..z',
    'c3fcd3d76192e4007dfb496cca67e13b', Md5Hex('abcdefghijklmnopqrstuvwxyz'));
  AssertEquals('A..Za..z0..9',
    'd174ab98d277d9f5a5611c2c9f419d9f',
    Md5Hex('ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789'));
  AssertEquals('8x 1234567890',
    '57edf4a22be3c955ac49da2e2107b67a',
    Md5Hex('12345678901234567890123456789012345678901234567890123456789012345678901234567890'));
end;

procedure TCryptoTests.TestMd5_DigestLength;
begin
  AssertEquals('raw digest is 16 bytes', 16, Length(Md5('anything')));
end;

procedure TCryptoTests.TestHmacSha256Hex_KnownVectors;
var
  KeySB, DataSB: TStringBuilder;
  I: Int;
  Key1, Data1, Key3, Data3: string;
begin
  { RFC 4231 Test Case 1: 20-byte key of 0x0b, data = "Hi There" }
  KeySB := TStringBuilder.Create();
  for I := 0 to 19 do
    KeySB.AppendByte($0b);
  Key1 := KeySB.ToString();
  KeySB.Free();
  AssertEquals('TC1',
    'b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7',
    HmacSha256Hex(Key1, 'Hi There'));

  { RFC 4231 Test Case 2: key = "Jefe", data = "what do ya want for nothing?" }
  AssertEquals('TC2',
    '5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843',
    HmacSha256Hex('Jefe', 'what do ya want for nothing?'));

  { RFC 4231 Test Case 3: 20-byte key of 0xaa, 50-byte data of 0xdd }
  KeySB := TStringBuilder.Create();
  for I := 0 to 19 do
    KeySB.AppendByte($aa);
  Key3 := KeySB.ToString();
  KeySB.Free();
  DataSB := TStringBuilder.Create();
  for I := 0 to 49 do
    DataSB.AppendByte($dd);
  Data3 := DataSB.ToString();
  DataSB.Free();
  AssertEquals('TC3',
    '773ea91e36800e46854db8ebd09181a72959098b3ef8c122d9635514ced565fe',
    HmacSha256Hex(Key3, Data3));
end;

procedure TCryptoTests.TestHmacSha256_DigestLength;
begin
  AssertEquals('raw HMAC is 32 bytes', 32,
    Length(HmacSha256('key', 'data')));
end;

procedure TCryptoTests.TestHmacSha256Hex_LongKey;
var
  KeySB, DataSB: TStringBuilder;
  I: Int;
  LongKey, Data: string;
begin
  { RFC 4231 Test Case 5: 131-byte key of 0xaa (> 64-byte block size),
    data = "Test Using Larger Than Block-Size Key - Hash Key First" }
  KeySB := TStringBuilder.Create();
  for I := 0 to 130 do
    KeySB.AppendByte($aa);
  LongKey := KeySB.ToString();
  KeySB.Free();
  AssertEquals('TC5 long key',
    '60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54',
    HmacSha256Hex(LongKey, 'Test Using Larger Than Block-Size Key - Hash Key First'));

  { RFC 4231 Test Case 6: same 131-byte key,
    data = "This is a test using a larger than block-size key and a larger than block-size data. The key needs to be hashed before being used by the HMAC algorithm." }
  AssertEquals('TC6 long key+data',
    '9b09ffa71b942fcb27635fbcd5b0e944bfdc63644f0713938a7f51535c3a35e2',
    HmacSha256Hex(LongKey,
      'This is a test using a larger than block-size key and a ' +
      'larger than block-size data. The key needs to be hashed ' +
      'before being used by the HMAC algorithm.'));
end;

procedure TCryptoTests.TestConstantTimeEqual;
begin
  AssertTrue('equal strings', ConstantTimeEqual('abc', 'abc'));
  AssertTrue('both empty', ConstantTimeEqual('', ''));
  AssertFalse('different content', ConstantTimeEqual('abc', 'abd'));
  AssertFalse('different lengths', ConstantTimeEqual('abc', 'ab'));
  AssertFalse('one empty', ConstantTimeEqual('abc', ''));
  AssertFalse('other empty', ConstantTimeEqual('', 'abc'));
  AssertTrue('long equal', ConstantTimeEqual(
    'The quick brown fox jumps over the lazy dog',
    'The quick brown fox jumps over the lazy dog'));
  AssertFalse('long differ last byte', ConstantTimeEqual(
    'The quick brown fox jumps over the lazy dog',
    'The quick brown fox jumps over the lazy doh'));
end;

const
  NIST_896 = 'abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno' +
    'ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu';

{ 256 distinct byte values repeated five times: exercises every byte value and
  a length (1280) that is not a multiple of any block size used here. }
function AllBytes: string;
var
  SB: TStringBuilder;
  I, R: Int;
begin
  SB := TStringBuilder.Create();
  for R := 1 to 5 do
    for I := 0 to 255 do
      SB.AppendByte(I);
  Result := SB.ToString();
  SB.Free();
end;

procedure TCryptoTests.TestSha512Hex_KnownVectors;
begin
  { FIPS 180-4 / NIST CAVP SHA-512 vectors. }
  AssertEquals('empty',
    'cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce' +
    '47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e',
    Sha512Hex(''));
  AssertEquals('abc',
    'ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a' +
    '2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f',
    Sha512Hex('abc'));
  AssertEquals('896-bit (two blocks)',
    '8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018' +
    '501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909',
    Sha512Hex(NIST_896));
  AssertEquals('all byte values',
    'c93f55ccf2fa8c82699ff9b58afe3591242b135d908a6d865e17e38adb41c21d' +
    '1d5359e51273036373d54d20b5659cc87e6e7b381ff027d33f971416cc590f90',
    Sha512Hex(AllBytes()));
end;

procedure TCryptoTests.TestSha512_DigestLength;
begin
  AssertEquals('raw digest is 64 bytes', 64, Length(Sha512('anything')));
end;

procedure TCryptoTests.TestSha512Hex_PaddingBoundaries;
begin
  { 111 bytes: the length still fits in the first block.  112 bytes: the
    128-bit length no longer fits, so padding spills into a second block. }
  AssertEquals('111 bytes',
    'fa9121c7b32b9e01733d034cfc78cbf67f926c7ed83e82200ef8681819692176' +
    '0b4beff48404df811b953828274461673c68d04e297b0eb7b2b4d60fc6b566a2',
    Sha512Hex(DupeString('a', 111)));
  AssertEquals('112 bytes',
    'c01d080efd492776a1c43bd23dd99d0a2e626d481e16782e75d54c2503b5dc32' +
    'bd05f0f1ba33e568b88fd2d970929b719ecbb152f58f130a407c8830604b70ca',
    Sha512Hex(DupeString('a', 112)));
end;

{ Feeds AData to ADigest in uneven pieces (1, 2, 3, ... bytes) so that block
  boundaries fall in the middle of an update. }
function DigestInPieces(ADigest: THashDigest; const AData: string): string;
var
  Pos, N: Int;
begin
  Pos := 0;
  N := 1;
  while Pos < Length(AData) do
  begin
    if Pos + N > Length(AData) then
      N := Length(AData) - Pos;
    ADigest.Update(Copy(AData, Pos, N));
    Pos := Pos + N;
    N := N + 1;
  end;
  Result := ADigest.FinishHex();
end;

procedure TCryptoTests.TestDigest_ChunkedUpdatesMatchOneShot;
var
  Data: string;
  D: THashDigest;
begin
  Data := AllBytes() + NIST_896;
  D := TSha1Digest.Create();
  AssertEquals('sha1', Sha1Hex(Data), DigestInPieces(D, Data));
  D.Free();
  D := TSha256Digest.Create();
  AssertEquals('sha256', Sha256Hex(Data), DigestInPieces(D, Data));
  D.Free();
  D := TSha512Digest.Create();
  AssertEquals('sha512', Sha512Hex(Data), DigestInPieces(D, Data));
  D.Free();
end;

procedure TCryptoTests.TestDigest_MillionAs;
var
  Chunk: string;
  D1, D256, D512: THashDigest;
  I: Int;
begin
  { FIPS 180 "one million 'a'" vectors, fed 1000 bytes at a time: the
    message is never held in memory whole. }
  Chunk := DupeString('a', 1000);
  D1 := TSha1Digest.Create();
  D256 := TSha256Digest.Create();
  D512 := TSha512Digest.Create();
  for I := 1 to 1000 do
  begin
    D1.Update(Chunk);
    D256.Update(Chunk);
    D512.Update(Chunk);
  end;
  AssertEquals('sha1', '34aa973cd4c4daa4f61eeb2bdbad27316534016f', D1.FinishHex());
  AssertEquals('sha256',
    'cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0',
    D256.FinishHex());
  AssertEquals('sha512',
    'e718483d0ce769644e2e42c7bc15b4638e1f98b13b2044285632a803afa973eb' +
    'de0ff244877ea60a4cb0432ce577c31beb009c5c2c49aa2e4eadb217ad8cc09b',
    D512.FinishHex());
  D1.Free();
  D256.Free();
  D512.Free();
end;

procedure TCryptoTests.TestDigest_FinishResetsForReuse;
var
  D: THashDigest;
begin
  D := TSha256Digest.Create();
  D.Update('discarded');
  D.Finish();
  D.Update('abc');
  AssertEquals('after finish',
    'ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad',
    D.FinishHex());
  D.Update('discarded');
  D.Reset();
  AssertEquals('after reset',
    'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855',
    D.FinishHex());
  D.Free();
end;

procedure TCryptoTests.TestDigest_UpdateFile;
var
  Path, Data: string;
  D: THashDigest;
begin
  { Larger than the internal read buffer, so the file is read in pieces. }
  Data := DupeString('x', 100000) + AllBytes();
  Path := ExcludeTrailingPathDelimiter(GetTempDir()) + '/blaise-digest-' +
    IntToStr(GetProcessID()) + '.bin';
  WriteFile(Path, Data);
  try
    D := TSha512Digest.Create();
    D.UpdateFile(Path);
    AssertEquals('sha512 of file', Sha512Hex(Data), D.FinishHex());
    D.Free();
    AssertEquals('Sha1FileHex', Sha1Hex(Data), Sha1FileHex(Path));
    AssertEquals('Sha256FileHex', Sha256Hex(Data), Sha256FileHex(Path));
    AssertEquals('Sha512FileHex', Sha512Hex(Data), Sha512FileHex(Path));
  finally
    DeleteFile(Path);
  end;
end;

procedure TCryptoTests.TestDigest_Sizes;
var
  D: THashDigest;
begin
  D := TSha1Digest.Create();
  AssertEquals('sha1 size', 20, D.DigestSize());
  AssertEquals('sha1 raw', 20, Length(D.Finish()));
  D.Free();
  D := TSha256Digest.Create();
  AssertEquals('sha256 size', 32, D.DigestSize());
  D.Free();
  D := TSha512Digest.Create();
  AssertEquals('sha512 size', 64, D.DigestSize());
  D.Free();
end;

{ ------------------------------------------------------------------ }
{ THmacTests                                                          }
{ ------------------------------------------------------------------ }

{ The bytes a hex string spells (two digits a byte, either case). }
function Unhex(const AHex: string): string;
var
  I, Hi, Lo: Int;

  function Nibble(C: Int): Int;
  begin
    if (C >= Ord('0')) and (C <= Ord('9')) then
      Result := C - Ord('0')
    else if (C >= Ord('a')) and (C <= Ord('f')) then
      Result := C - Ord('a') + 10
    else
      Result := C - Ord('A') + 10;
  end;

begin
  SetLength(Result, Length(AHex) div 2);
  for I := 0 to Length(AHex) div 2 - 1 do
  begin
    Hi := Nibble(Byte(AHex[2 * I]));
    Lo := Nibble(Byte(AHex[2 * I + 1]));
    Result[I] := Chr(Hi * 16 + Lo);
  end;
end;

function HexOf(const ARaw: string): string;
const
  Digits = '0123456789abcdef';
var
  I: Int;
begin
  Result := '';
  for I := 0 to Length(ARaw) - 1 do
    Result := Result + Copy(Digits, Byte(ARaw[I]) div 16, 1) +
      Copy(Digits, Byte(ARaw[I]) mod 16, 1);
end;

const
  RFC4231_KEY4 = '0102030405060708090a0b0c0d0e0f10111213141516171819';
  RFC4231_DATA6 = 'Test Using Larger Than Block-Size Key - Hash Key First';
  RFC4231_DATA7 = 'This is a test using a larger than block-size key and a ' +
    'larger than block-size data. The key needs to be hashed before being ' +
    'used by the HMAC algorithm.';

procedure THmacTests.TestHmacSha256_Rfc4231;
begin
  { RFC 4231 section 4.2 to 4.8, test cases 1 to 7. }
  AssertEquals('case 1',
    'b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7',
    HmacSha256Hex(DupeString(Chr($0B), 20), 'Hi There'));
  AssertEquals('case 2',
    '5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843',
    HmacSha256Hex('Jefe', 'what do ya want for nothing?'));
  AssertEquals('case 3',
    '773ea91e36800e46854db8ebd09181a72959098b3ef8c122d9635514ced565fe',
    HmacSha256Hex(DupeString(Chr($AA), 20), DupeString(Chr($DD), 50)));
  AssertEquals('case 4',
    '82558a389a443c0ea4cc819899f2083a85f0faa3e578f8077a2e3ff46729665b',
    HmacSha256Hex(Unhex(RFC4231_KEY4), DupeString(Chr($CD), 50)));
  { case 5 truncates the output to 128 bits }
  AssertEquals('case 5 (truncated)', 'a3b6167473100ee06e0c796c2955552b',
    Copy(HmacSha256Hex(DupeString(Chr($0C), 20), 'Test With Truncation'), 0, 32));
  AssertEquals('case 6',
    '60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54',
    HmacSha256Hex(DupeString(Chr($AA), 131), RFC4231_DATA6));
  AssertEquals('case 7',
    '9b09ffa71b942fcb27635fbcd5b0e944bfdc63644f0713938a7f51535c3a35e2',
    HmacSha256Hex(DupeString(Chr($AA), 131), RFC4231_DATA7));
end;

procedure THmacTests.TestHmacSha512_Rfc4231;
begin
  { RFC 4231 section 4.2 to 4.8, test cases 1 to 7. }
  AssertEquals('case 1',
    '87aa7cdea5ef619d4ff0b4241a1d6cb02379f4e2ce4ec2787ad0b30545e17cde' +
    'daa833b7d6b8a702038b274eaea3f4e4be9d914eeb61f1702e696c203a126854',
    HmacSha512Hex(DupeString(Chr($0B), 20), 'Hi There'));
  AssertEquals('case 2',
    '164b7a7bfcf819e2e395fbe73b56e0a387bd64222e831fd610270cd7ea250554' +
    '9758bf75c05a994a6d034f65f8f0e6fdcaeab1a34d4a6b4b636e070a38bce737',
    HmacSha512Hex('Jefe', 'what do ya want for nothing?'));
  AssertEquals('case 3',
    'fa73b0089d56a284efb0f0756c890be9b1b5dbdd8ee81a3655f83e33b2279d39' +
    'bf3e848279a722c806b485a47e67c807b946a337bee8942674278859e13292fb',
    HmacSha512Hex(DupeString(Chr($AA), 20), DupeString(Chr($DD), 50)));
  AssertEquals('case 4',
    'b0ba465637458c6990e5a8c5f61d4af7e576d97ff94b872de76f8050361ee3db' +
    'a91ca5c11aa25eb4d679275cc5788063a5f19741120c4f2de2adebeb10a298dd',
    HmacSha512Hex(Unhex(RFC4231_KEY4), DupeString(Chr($CD), 50)));
  AssertEquals('case 5 (truncated)', '415fad6271580a531d4179bc891d87a6',
    Copy(HmacSha512Hex(DupeString(Chr($0C), 20), 'Test With Truncation'), 0, 32));
  AssertEquals('case 6',
    '80b24263c7c1a3ebb71493c1dd7be8b49b46d1f41b4aeec1121b013783f8f352' +
    '6b56d037e05f2598bd0fd2215d6a1e5295e64f73f63f0aec8b915a985d786598',
    HmacSha512Hex(DupeString(Chr($AA), 131), RFC4231_DATA6));
  AssertEquals('case 7',
    'e37b6a775dc87dbaa4dfa9f96e5e3ffddebd71f8867289865df5a32d20cdc944' +
    'b6022cac3c4982b10d5eeb55c3e4de15134676fb6de0446065c97440fa8c6a58',
    HmacSha512Hex(DupeString(Chr($AA), 131), RFC4231_DATA7));
end;

procedure THmacTests.TestHmacSha1_Rfc2202;
begin
  { RFC 2202 section 3, test cases 1 to 7 (case 5 untruncated). }
  AssertEquals('case 1', 'b617318655057264e28bc0b6fb378c8ef146be00',
    HmacHex(TSha1Digest, DupeString(Chr($0B), 20), 'Hi There'));
  AssertEquals('case 2', 'effcdf6ae5eb2fa2d27416d5f184df9c259a7c79',
    HmacHex(TSha1Digest, 'Jefe', 'what do ya want for nothing?'));
  AssertEquals('case 3', '125d7342b9ac11cd91a39af48aa17b4f63f175d3',
    HmacHex(TSha1Digest, DupeString(Chr($AA), 20), DupeString(Chr($DD), 50)));
  AssertEquals('case 4', '4c9007f4026250c6bc8414f9bf50c86c2d7235da',
    HmacHex(TSha1Digest, Unhex(RFC4231_KEY4), DupeString(Chr($CD), 50)));
  AssertEquals('case 5', '4c1a03424b55e07fe7f27be1d58bb9324a9a5a04',
    HmacHex(TSha1Digest, DupeString(Chr($0C), 20), 'Test With Truncation'));
  AssertEquals('case 6', 'aa4ae5e15272d00e95705637ce8a3b55ed402112',
    HmacHex(TSha1Digest, DupeString(Chr($AA), 80),
      'Test Using Larger Than Block-Size Key - Hash Key First'));
  AssertEquals('case 7', 'e8e99d0f45237d786d6bbaa7965c7808bbff1a91',
    HmacHex(TSha1Digest, DupeString(Chr($AA), 80),
      'Test Using Larger Than Block-Size Key and Larger Than One Block-Size Data'));
end;

procedure THmacTests.TestHmac_GenericMatchesNamed;
var
  Key, Data: string;
begin
  Key := AllBytes();
  Data := AllBytes() + AllBytes();
  AssertEquals('sha256', HmacSha256(Key, Data), Hmac(TSha256Digest, Key, Data));
  AssertEquals('sha512', HmacSha512(Key, Data), Hmac(TSha512Digest, Key, Data));
  AssertEquals('sha256 hex', HexOf(HmacSha256(Key, Data)), HmacSha256Hex(Key, Data));
  AssertEquals('sha512 hex', HexOf(HmacSha512(Key, Data)), HmacSha512Hex(Key, Data));
  { a key of exactly one block is used as it is, one byte more is hashed }
  AssertEquals('64-byte key',
    HmacSha256(Copy(Key, 0, 64), 'x'), Hmac(TSha256Digest, Copy(Key, 0, 64), 'x'));
  AssertEquals('65-byte key hashed',
    HmacSha256(Sha256(Copy(Key, 0, 65)), 'x'), HmacSha256(Copy(Key, 0, 65), 'x'));
  AssertEquals('129-byte key hashed',
    HmacSha512(Sha512(Copy(Key, 0, 129)), 'x'), HmacSha512(Copy(Key, 0, 129), 'x'));
end;

procedure THmacTests.TestHmac_IncrementalMatchesOneShot;
var
  M: THmac;
  Data: string;
  I: Int;
begin
  Data := AllBytes() + AllBytes() + AllBytes();
  M := THmac.Create(TSha512Digest, 'Jefe');
  I := 0;
  while I < Length(Data) do
  begin
    M.Update(Copy(Data, I, 7));
    I := I + 7;
  end;
  AssertEquals('pieces', HmacSha512Hex('Jefe', Data), M.FinishHex());
  M.UpdateBuf(Pointer(Data), 100);
  M.Update('');
  M.UpdateBuf(Pointer(Data) + 100, Length(Data) - 100);
  AssertEquals('buffers', HmacSha512('Jefe', Data), M.Finish());
  M.Free();
end;

procedure THmacTests.TestHmac_FinishRestartsWithSameKey;
var
  M: THmac;
begin
  M := THmac.Create(TSha256Digest, 'Jefe');
  M.Update('what do ya want ');
  M.Update('for nothing?');
  AssertEquals('first',
    '5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843',
    M.FinishHex());
  M.Update('what do ya want for nothing?');
  AssertEquals('second, same key',
    '5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843',
    M.FinishHex());
  M.Update('discarded');
  M.Reset();
  AssertEquals('after reset', HmacSha256Hex('Jefe', ''), M.FinishHex());
  M.Free();
end;

procedure THmacTests.TestHmac_MacSize;
var
  M: THmac;
begin
  M := THmac.Create(TSha1Digest, 'k');
  AssertEquals('sha1', 20, M.MacSize());
  M.Free();
  M := THmac.Create(TSha512Digest, 'k');
  AssertEquals('sha512', 64, M.MacSize());
  AssertEquals('sha512 raw', 64, Length(M.Finish()));
  M.Free();
end;

procedure THmacTests.TestDigest_BlockSize;
var
  D: THashDigest;
begin
  D := TSha1Digest.Create();
  AssertEquals('sha1', 64, D.BlockSize());
  D.Free();
  D := TSha256Digest.Create();
  AssertEquals('sha256', 64, D.BlockSize());
  D.Free();
  D := TSha512Digest.Create();
  AssertEquals('sha512', 128, D.BlockSize());
  D.Free();
end;

type
  { Exposes the buffered-block bytes so that Wipe can be checked. }
  TSpySha256 = class(TSha256Digest)
  public
    function BufferedNonZero: Int;
  end;

function TSpySha256.BufferedNonZero: Int;
var
  I: Int;
begin
  Result := 0;
  for I := 0 to High(Self.FBlock) do
    if Self.FBlock[I] <> 0 then
      Result := Result + 1;
end;

procedure THmacTests.TestDigest_WipeClearsBufferedBytes;
var
  D: TSpySha256;
begin
  D := TSpySha256.Create();
  { a whole block and part of the next stay in FBlock after compression }
  D.Update(DupeString(Chr($5C), 100));
  AssertTrue('bytes buffered', D.BufferedNonZero() > 0);
  D.Wipe();
  AssertEquals('wiped', 0, D.BufferedNonZero());
  { a wiped digest starts a new message }
  D.Update('abc');
  AssertEquals('usable after wipe',
    'ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad',
    D.FinishHex());
  D.Free();
end;

{ ------------------------------------------------------------------ }
{ TSha384Tests                                                        }
{ ------------------------------------------------------------------ }

procedure TSha384Tests.TestSha384Hex_KnownVectors;
begin
  AssertEquals('empty',
    '38b060a751ac96384cd9327eb1b1e36a21fdb71114be07434c0cc7bf63f6e1da' +
    '274edebfe76f65fbd51ad2f14898b95b',
    Sha384Hex(''));
  AssertEquals('abc (one block)',
    'cb00753f45a35e8bb5a03d699ac65007272c32ab0eded1631a8b605a43ff5bed' +
    '8086072ba1e7cc2358baeca134c825a7',
    Sha384Hex('abc'));
  AssertEquals('448-bit message',
    '3391fdddfc8dc7393707a65b1b4709397cf8b1d162af05abfe8f450de5f36bc6' +
    'b0455a8520bc4e6f5fe95b1fe3c8452b',
    Sha384Hex('abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq'));
  AssertEquals('896-bit message (two blocks)',
    '09330c33f71147e83d192fc782cd1b4753111b173b3b05d22fa08086e3b0f712' +
    'fcc7c71a557e2db966c3e9fa91746039',
    Sha384Hex('abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmn' +
      'hijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu'));
  AssertEquals('raw form', 48, Length(Sha384('abc')));
end;

procedure TSha384Tests.TestSha384Hex_PaddingBoundaries;
begin
  AssertEquals('111 bytes',
    '3c37955051cb5c3026f94d551d5b5e2ac38d572ae4e07172085fed81f8466b8f' +
    '90dc23a8ffcdea0b8d8e58e8fdacc80a', Sha384Hex(DupeString('a', 111)));
  AssertEquals('112 bytes',
    '187d4e07cb306103c69967bf544d0dfbe9042577599c73c330abc0cb64c61236' +
    'd5ed565ee19119d8c31779a38f791fcd', Sha384Hex(DupeString('a', 112)));
  AssertEquals('127 bytes',
    '9bd06b1763c2cf7aef40e795dc65bc96d59c41b537f3ad72ebdefd485476b571' +
    '7c1aeb37c327fe9c1831b12b9efd08ae', Sha384Hex(DupeString('a', 127)));
  AssertEquals('128 bytes',
    'edb12730a366098b3b2beac75a3bef1b0969b15c48e2163c23d96994f8d1bef7' +
    '60c7e27f3c464d3829f56c0d53808b0b', Sha384Hex(DupeString('a', 128)));
  AssertEquals('129 bytes',
    '39b6f5a7b0e781dbc419f72e49b30eaac10f2c98c4403bc610da31067fd1b48f' +
    '324138c8615d2b496d08d73d5e865326', Sha384Hex(DupeString('a', 129)));
  AssertEquals('239 bytes',
    'e247c35f4bc1aa38026f8880c8c97305545d00d3f859e00c57d1c1f0a176b3c6' +
    'b749c4eb081f08bd0fba500969cd056a', Sha384Hex(DupeString('a', 239)));
  AssertEquals('240 bytes',
    '4d86957beab348a29180f02d02564ac1d32f5b4c217ece2b038f7c184f0cafc8' +
    'c8e438eb82aa03796170e0a7ce8c0675', Sha384Hex(DupeString('a', 240)));
end;

procedure TSha384Tests.TestSha384_MillionAs;
var
  Chunk: string;
  D: THashDigest;
  I: Int;
begin
  Chunk := DupeString('a', 1000);
  D := TSha384Digest.Create();
  for I := 1 to 1000 do
    D.Update(Chunk);
  AssertEquals('million a',
    '9d0e1809716474cb086e834e310a4a1ced149e9c00f248527972cec5704c2a5b' +
    '07b8b3dc38ecc4ebae97ddd87f3d8985', D.FinishHex());
  D.Free();
end;

procedure TSha384Tests.TestSha384_Sizes;
var
  D: THashDigest;
begin
  D := TSha384Digest.Create();
  AssertEquals('digest size', 48, D.DigestSize());
  AssertEquals('block size', 128, D.BlockSize());
  AssertEquals('raw', 48, Length(D.Finish()));
  D.Free();
end;

procedure TSha384Tests.TestSha384_AssignRejectsOtherAlgorithm;
var
  A, B: THashDigest;
  Raised: Boolean;
begin
  A := TSha384Digest.Create();
  B := TSha512Digest.Create();
  Raised := False;
  try
    A.Assign(B);
  except
    on E: ECryptoError do
      Raised := True;
  end;
  AssertTrue('SHA-512 state into SHA-384', Raised);
  Raised := False;
  try
    B.Assign(A);
  except
    on E: ECryptoError do
      Raised := True;
  end;
  AssertTrue('SHA-384 state into SHA-512', Raised);
  { a SHA-384 continues from another SHA-384 }
  B := TSha384Digest.Create();
  B.Update('ab');
  A.Assign(B);
  A.Update('c');
  AssertEquals('continues',
    'cb00753f45a35e8bb5a03d699ac65007272c32ab0eded1631a8b605a43ff5bed' +
    '8086072ba1e7cc2358baeca134c825a7', A.FinishHex());
  A.Free();
  B.Free();
end;

procedure TSha384Tests.TestHmacSha384_Rfc4231;
begin
  AssertEquals('case 1',
    'afd03944d84895626b0825f4ab46907f15f9dadbe4101ec682aa034c7cebc59c' +
    'faea9ea9076ede7f4af152e8b2fa9cb6',
    HmacSha384Hex(DupeString(Chr($0B), 20), 'Hi There'));
  AssertEquals('case 2',
    'af45d2e376484031617f78d2b58a6b1b9c7ef464f5a01b47e42ec3736322445e' +
    '8e2240ca5e69e2c78b3239ecfab21649',
    HmacSha384Hex('Jefe', 'what do ya want for nothing?'));
  AssertEquals('case 3',
    '88062608d3e6ad8a0aa2ace014c8a86f0aa635d947ac9febe83ef4e55966144b' +
    '2a5ab39dc13814b94e3ab6e101a34f27',
    HmacSha384Hex(DupeString(Chr($AA), 20), DupeString(Chr($DD), 50)));
  AssertEquals('case 4',
    '3e8a69b7783c25851933ab6290af6ca77a9981480850009cc5577c6e1f573b4e' +
    '6801dd23c4a7d679ccf8a386c674cffb',
    HmacSha384Hex(Unhex(RFC4231_KEY4), DupeString(Chr($CD), 50)));
  AssertEquals('case 5 (truncated)', '3abf34c3503b2a23a46efc619baef897',
    Copy(HmacSha384Hex(DupeString(Chr($0C), 20), 'Test With Truncation'), 0, 32));
  AssertEquals('case 6',
    '4ece084485813e9088d2c63a041bc5b44f9ef1012a2b588f3cd11f05033ac4c6' +
    '0c2ef6ab4030fe8296248df163f44952',
    HmacSha384Hex(DupeString(Chr($AA), 131), RFC4231_DATA6));
  AssertEquals('case 7',
    '6617178e941f020d351e2f254e8fd32c602420feb0b8fb9adccebb82461e99c5' +
    'a678cc31e799176d3860e6110c46523e',
    HmacSha384Hex(DupeString(Chr($AA), 131), RFC4231_DATA7));
end;

procedure TSha384Tests.TestHmacSha384_GenericMatchesNamed;
var
  M: THmac;
begin
  AssertEquals('generic', HmacSha384Hex('key', 'The quick brown fox'),
    HmacHex(TSha384Digest, 'key', 'The quick brown fox'));
  M := THmac.Create(TSha384Digest, 'key');
  AssertEquals('mac size', 48, M.MacSize());
  M.Update('The quick ');
  M.Update('brown fox');
  AssertEquals('incremental', HmacSha384Hex('key', 'The quick brown fox'),
    M.FinishHex());
  M.Free();
end;

initialization
  RegisterTest(TCryptoTests);
  RegisterTest(THmacTests);
  RegisterTest(TSha384Tests);

end.
