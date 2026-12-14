{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for Security.ChaCha: ChaCha20, Poly1305 and the ChaCha20-Poly1305
  AEAD, against the RFC 8439 vectors (sections 2.1.1, 2.2.1, 2.3.2, 2.4.2,
  2.5.2, 2.6.2, 2.8.2 and appendix A.1 to A.5) and against OpenSSL's
  chacha20, POLY1305 and chacha20-poly1305 on random inputs.
  Self-registers via the initialization section. }

unit ChaCha.Tests;

interface

uses
  blaise.testing, SysUtils, StrUtils, Security.Crypto, Security.ChaCha,
  CipherTest.Support, OpenSSL.Reference;

type
  TChaCha20Tests = class(TTestCase)
  published
    { RFC 8439 2.1.1: one quarter round on four words. }
    procedure TestQuarterRound_Rfc8439_2_1_1;
    { RFC 8439 2.2.1: QUARTERROUND(2, 7, 8, 13) on the example state. }
    procedure TestQuarterRoundOnState_Rfc8439_2_2_1;
    { RFC 8439 2.3.2 and appendix A.1 test vectors 1 to 5: the serialised
      block for a key, counter and nonce. }
    procedure TestBlock_Rfc8439;
    { RFC 8439 2.4.2 and appendix A.2 test vectors 1 to 3: encryption,
      including a counter of 42 and a message of several blocks; and
      decryption is the same operation. }
    procedure TestEncrypt_Rfc8439;
    { Random keys, nonces, counters and lengths around the 64-byte block:
      the string and in-place pointer forms agree with OpenSSL's chacha20
      (ignored without OpenSSL 3). }
    procedure TestMatchesOpenSsl_Random;
    { A key other than 32 bytes, a nonce other than 12, and a message that
      would run the 32-bit block counter past 2^32 - 1 raise ECryptoError. }
    procedure TestBadParameters_Raise;
  end;

  TPoly1305Tests = class(TTestCase)
  published
    { RFC 8439 2.5.2 and appendix A.3 test vectors 1 to 11, which include
      the edge cases of the final reduction modulo 2^130 - 5 (an
      accumulator just above p, a carry out of the top limb, a result that
      wraps 2^128). }
    procedure TestMac_Rfc8439;
    { Feeding the message in pieces of every size gives the one-shot tag;
      Finish starts a new message under the same key only through a new
      object (Poly1305 is a one-time MAC). }
    procedure TestIncremental_MatchesOneShot;
    { Random keys and messages around the 16-byte block against OpenSSL's
      POLY1305 EVP_MAC (ignored without OpenSSL 3). }
    procedure TestMatchesOpenSsl_Random;
  end;

  TChaCha20Poly1305Tests = class(TTestCase)
  published
    { RFC 8439 2.6.2 and appendix A.4 test vectors 1 to 3: the one-time
      Poly1305 key from the first ChaCha20 block. }
    procedure TestPolyKeyGen_Rfc8439;
    { RFC 8439 2.8.2: the AEAD example (sunscreen), sealed and opened. }
    procedure TestAead_Rfc8439_2_8_2;
    { RFC 8439 appendix A.5: the AEAD decryption example. }
    procedure TestAeadDecrypt_Rfc8439_A5;
    { A flipped bit in the ciphertext, the tag, the AAD or the nonce, and a
      truncated message, make decryption fail with no plaintext and the
      output buffer zeroed. }
    procedure TestTampering_Rejected;
    { EncryptBuf and DecryptBuf work in place. }
    procedure TestInPlace;
    { Random keys, nonces, AAD and lengths around the block boundaries
      against OpenSSL's chacha20-poly1305 (ignored without OpenSSL 3). }
    procedure TestMatchesOpenSsl_Random;
    { A key other than 32 bytes or a nonce other than 12 raises
      ECryptoError. }
    procedure TestBadParameters_Raise;
  end;

implementation

const
  SUNSCREEN =
    'Ladies and Gentlemen of the class of ''99: If I could offer y' +
    'ou only one tip for the future, sunscreen would be it.';
  IETF_TEXT =
    'Any submission to the IETF intended by the Contributor for pu' +
    'blication as all or part of an IETF Internet-Draft or RFC and' +
    ' any statement made within the context of an IETF activity is' +
    ' considered an "IETF Contribution". Such statements include o' +
    'ral statements in IETF sessions, as well as written and elect' +
    'ronic communications made at any time or place, which are add' +
    'ressed to';
  JABBERWOCKY_HEX =
    '2754776173206272696c6c69672c20616e642074686520736c6974687920746f' +
    '7665730a446964206779726520616e642067696d626c6520696e207468652077' +
    '6162653a0a416c6c206d696d737920776572652074686520626f726f676f7665' +
    '732c0a416e6420746865206d6f6d65207261746873206f757467726162652e';
  CT_2_4_2 =
    '6e2e359a2568f98041ba0728dd0d6981e97e7aec1d4360c20a27afccfd9fae0b' +
    'f91b65c5524733ab8f593dabcd62b3571639d624e65152ab8f530c359f0861d8' +
    '07ca0dbf500d6a6156a38e088a22b65e52bc514d16ccf806818ce91ab7793736' +
    '5af90bbf74a35be6b40b8eedf2785e42874d';
  CT_2_8_2 =
    'd31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d6' +
    '3dbea45e8ca9671282fafb69da92728b1a71de0a9e060b2905d6a5b67ecd3b36' +
    '92ddbd7f2d778b8c9803aee328091b58fab324e4fad675945585808b4831d7bc' +
    '3ff4def08e4b7a9de576d26586cec64b6116';
  CT_A2_2 =
    'a3fbf07df3fa2fde4f376ca23e82737041605d9f4f4f57bd8cff2c1d4b7955ec' +
    '2a97948bd3722915c8f3d337f7d370050e9e96d647b7c39f56e031ca5eb6250d' +
    '4042e02785ececfa4b4bb5e8ead0440e20b6e8db09d881a7c6132f420e527950' +
    '42bdfa7773d8a9051447b3291ce1411c680465552aa6c405b7764d5e87bea85a' +
    'd00f8449ed8f72d0d662ab052691ca66424bc86d2df80ea41f43abf937d3259d' +
    'c4b2d0dfb48a6c9139ddd7f76966e928e635553ba76c5c879d7b35d49eb2e62b' +
    '0871cdac638939e25e8a1e0ef9d5280fa8ca328b351c3c765989cbcf3daa8b6c' +
    'cc3aaf9f3979c92b3720fc88dc95ed84a1be059c6499b9fda236e7e818b04b0b' +
    'c39c1e876b193bfe5569753f88128cc08aaa9b63d1a16f80ef2554d7189c411f' +
    '5869ca52c5b83fa36ff216b9c1d30062bebcfd2dc5bce0911934fda79a86f6e6' +
    '98ced759c3ff9b6477338f3da4f9cd8514ea9982ccafb341b2384dd902f3d1ab' +
    '7ac61dd29c6f21ba5b862f3730e37cfdc4fd806c22f221';
  CT_A2_3 =
    '62e6347f95ed87a45ffae7426f27a1df5fb69110044c0d73118effa95b01e5cf' +
    '166d3df2d721caf9b21e5fb14c616871fd84c54f9d65b283196c7fe4f60553eb' +
    'f39c6402c42234e32a356b3e764312a61a5532055716ead6962568f87d3f3f77' +
    '04c6a8d1bcd1bf4d50d6154b6da731b187b58dfd728afa36757a797ac188d1';
  CT_A5 =
    '64a0861575861af460f062c79be643bd5e805cfd345cf389f108670ac76c8cb2' +
    '4c6cfc18755d43eea09ee94e382d26b0bdb7b73c321b0100d4f03b7f355894cf' +
    '332f830e710b97ce98c8a84abd0b948114ad176e008d33bd60f982b1ff37c855' +
    '9797a06ef4f0ef61c186324e2b3506383606907b6a7c02b0f9f6157b53c867e4' +
    'b9166c767b804d46a59b5216cde7a4e99040c5a40433225ee282a1b0a06c523e' +
    'af4534d7f83fa1155b0047718cbc546a0d072b04b3564eea1b422273f548271a' +
    '0bb2316053fa76991955ebd63159434ecebb4e466dae5a1073a6727627097a10' +
    '49e617d91d361094fa68f0ff77987130305beaba2eda04df997b714d6c6f2c29' +
    'a6ad5cb4022b02709b';
  PT_A5_HEX =
    '496e7465726e65742d4472616674732061726520647261667420646f63756d65' +
    '6e74732076616c696420666f722061206d6178696d756d206f6620736978206d' +
    '6f6e74687320616e64206d617920626520757064617465642c207265706c6163' +
    '65642c206f72206f62736f6c65746564206279206f7468657220646f63756d65' +
    '6e747320617420616e792074696d652e20497420697320696e617070726f7072' +
    '6961746520746f2075736520496e7465726e65742d4472616674732061732072' +
    '65666572656e6365206d6174657269616c206f7220746f206369746520746865' +
    '6d206f74686572207468616e206173202fe2809c776f726b20696e2070726f67' +
    '726573732e2fe2809d';
  KEY_0_31 = '000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f';
  KEY_80_9F = '808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f';
  KEY_1C92 = '1c9240a5eb55d38af333888604f6b5f0473917c1402b80099dca5cbc207075c0';
  KEY_ONE = '0000000000000000000000000000000000000000000000000000000000000001';
  Z32 = '0000000000000000000000000000000000000000000000000000000000000000';
  Z12 = '000000000000000000000000';
  NONCE_2 = '000000000000000000000002';

function Hex(const S: string): string;
begin
  Result := ToHex(S);
end;

function Flip(const S: string; AIdx: Int): string;
begin
  Result := Copy(S, 0, Length(S));
  Result[AIdx] := Byte(S[AIdx]) xor 1;
end;

{ ---- TChaCha20Tests ----------------------------------------------------- }

procedure TChaCha20Tests.TestQuarterRound_Rfc8439_2_1_1;
var
  A, B, C, D: UInt32;
begin
  A := $11111111;
  B := $01020304;
  C := $9b8d6f43;
  D := $01234567;
  ChaCha20QuarterRound(A, B, C, D);
  AssertEquals('a', Int64($ea2a92f4), Int64(A));
  AssertEquals('b', Int64($cb1cf8ce), Int64(B));
  AssertEquals('c', Int64($4581472e), Int64(C));
  AssertEquals('d', Int64($5881c4bb), Int64(D));
end;

procedure TChaCha20Tests.TestQuarterRoundOnState_Rfc8439_2_2_1;
var
  S: array[0..15] of UInt32;
const
  Before: array[0..15] of UInt32 = (
    $879531e0, $c5ecf37d, $516461b1, $c9a62f8a,
    $44c20ef3, $3390af7f, $d9fc690b, $2a5f714c,
    $53372767, $b00a5631, $974c541a, $359e9963,
    $5c971061, $3d631689, $2098d9d6, $91dbd320);
  After: array[0..15] of UInt32 = (
    $879531e0, $c5ecf37d, $bdb886dc, $c9a62f8a,
    $44c20ef3, $3390af7f, $d9fc690b, $cfacafd2,
    $e46bea80, $b00a5631, $974c541a, $359e9963,
    $5c971061, $ccc07c79, $2098d9d6, $91dbd320);
var
  I: Int;
begin
  for I := 0 to 15 do
    S[I] := Before[I];
  ChaCha20QuarterRound(S[2], S[7], S[8], S[13]);
  for I := 0 to 15 do
    AssertEquals('word ' + IntToStr(I), Int64(After[I]), Int64(S[I]));
end;

procedure TChaCha20Tests.TestBlock_Rfc8439;
begin
  AssertEquals('2.3.2',
    '10f1e7e4d13b5915500fdd1fa32071c4c7d1f4c733c068030422aa9ac3d46c4e' +
    'd2826446079faa0914c2d705d98b02a2b5129cd1de164eb9cbd083e8a2503c4e',
    Hex(ChaCha20Block(UnHex(KEY_0_31), 1, UnHex('000000090000004a00000000'))));
  AssertEquals('A.1 #1',
    '76b8e0ada0f13d90405d6ae55386bd28bdd219b8a08ded1aa836efcc8b770dc7' +
    'da41597c5157488d7724e03fb8d84a376a43b8f41518a11cc387b669b2ee6586',
    Hex(ChaCha20Block(UnHex(Z32), 0, UnHex(Z12))));
  AssertEquals('A.1 #2',
    '9f07e7be5551387a98ba977c732d080dcb0f29a048e3656912c6533e32ee7aed' +
    '29b721769ce64e43d57133b074d839d531ed1f28510afb45ace10a1f4b794d6f',
    Hex(ChaCha20Block(UnHex(Z32), 1, UnHex(Z12))));
  AssertEquals('A.1 #3',
    '3aeb5224ecf849929b9d828db1ced4dd832025e8018b8160b82284f3c949aa5a' +
    '8eca00bbb4a73bdad192b5c42f73f2fd4e273644c8b36125a64addeb006c13a0',
    Hex(ChaCha20Block(UnHex(KEY_ONE), 1, UnHex(Z12))));
  AssertEquals('A.1 #4',
    '72d54dfbf12ec44b362692df94137f328fea8da73990265ec1bbbea1ae9af0ca' +
    '13b25aa26cb4a648cb9b9d1be65b2c0924a66c54d545ec1b7374f4872e99f096',
    Hex(ChaCha20Block(UnHex('00ff' + Copy(Z32, 0, 60)), 2, UnHex(Z12))));
  AssertEquals('A.1 #5',
    'c2c64d378cd536374ae204b9ef933fcd1a8b2288b3dfa49672ab765b54ee27c7' +
    '8a970e0e955c14f3a88e741b97c286f75f8fc299e8148362fa198a39531bed6d',
    Hex(ChaCha20Block(UnHex(Z32), 0, UnHex(NONCE_2))));
end;

procedure TChaCha20Tests.TestEncrypt_Rfc8439;
var
  C: string;
begin
  C := ChaCha20Xor(UnHex(KEY_0_31), UnHex('000000000000004a00000000'), 1, SUNSCREEN);
  AssertEquals('2.4.2', CT_2_4_2, Hex(C));
  AssertEquals('2.4.2 decrypts', SUNSCREEN,
    ChaCha20Xor(UnHex(KEY_0_31), UnHex('000000000000004a00000000'), 1, C));
  AssertEquals('A.2 #1',
    '76b8e0ada0f13d90405d6ae55386bd28bdd219b8a08ded1aa836efcc8b770dc7' +
    'da41597c5157488d7724e03fb8d84a376a43b8f41518a11cc387b669b2ee6586',
    Hex(ChaCha20Xor(UnHex(Z32), UnHex(Z12), 0, DupeString(Chr(0), 64))));
  AssertEquals('A.2 #2', CT_A2_2,
    Hex(ChaCha20Xor(UnHex(KEY_ONE), UnHex(NONCE_2), 1, IETF_TEXT)));
  AssertEquals('A.2 #3', CT_A2_3,
    Hex(ChaCha20Xor(UnHex(KEY_1C92), UnHex(NONCE_2), 42, UnHex(JABBERWOCKY_HEX))));
end;

procedure TChaCha20Tests.TestMatchesOpenSsl_Random;
const
  Edges: array[0..11] of Int = (0, 1, 15, 16, 63, 64, 65, 127, 128, 129, 191, 192);
var
  R: TTestBytes;
  Key, Nonce, Data, Want, C, Buf: string;
  I, Len: Int;
  Ctr: UInt32;
  Have: Boolean;
begin
  Have := OsslCiphersAvailable();
  R := TTestBytes.Create(843901);
  for I := 0 to 79 do
  begin
    Key := R.Bytes(32);
    Nonce := R.Bytes(12);
    Ctr := UInt32(R.Next() and $FFFF);
    if I < 12 then
      Len := Edges[I]
    else
      Len := R.Below(1200);
    Data := R.Bytes(Len);
    C := ChaCha20Xor(Key, Nonce, Ctr, Data);
    Buf := Copy(Data, 0, Length(Data));
    if Len > 0 then
      ChaCha20XorBuf(Key, Nonce, Ctr, Pointer(Buf), Pointer(Buf), Len);
    AssertEquals('in place ' + IntToStr(I), Hex(C), Hex(Buf));
    if Have then
    begin
      { OpenSSL's chacha20 takes a 16-byte IV: the 32-bit counter,
        little-endian, then the nonce }
      Want := OsslCipher('chacha20', Key,
        Chr(Ctr and $FF) + Chr((Ctr shr 8) and $FF) + Chr((Ctr shr 16) and $FF)
        + Chr((Ctr shr 24) and $FF) + Nonce, Data, False);
      AssertEquals('OpenSSL ' + IntToStr(I) + ' length ' + IntToStr(Len),
        Hex(Want), Hex(C));
    end;
  end;
  if not Have then
    Ignore('OpenSSL 3 libcrypto not found (pointer and string forms agreed)');
end;

procedure TChaCha20Tests.TestBadParameters_Raise;
var
  Raised: Boolean;
begin
  Raised := False;
  try
    ChaCha20Xor(UnHex('0011'), UnHex(Z12), 0, 'abc');
  except
    on E: ECryptoError do
      Raised := True;
  end;
  AssertTrue('2-byte key', Raised);
  Raised := False;
  try
    ChaCha20Xor(UnHex(Z32), UnHex('0011'), 0, 'abc');
  except
    on E: ECryptoError do
      Raised := True;
  end;
  AssertTrue('2-byte nonce', Raised);
  Raised := False;
  try
    { the last block counter, then one more block }
    ChaCha20Xor(UnHex(Z32), UnHex(Z12), $FFFFFFFF, DupeString('x', 65));
  except
    on E: ECryptoError do
      Raised := True;
  end;
  AssertTrue('counter wraps', Raised);
  AssertEquals('the last block alone is allowed', 64,
    Length(ChaCha20Xor(UnHex(Z32), UnHex(Z12), $FFFFFFFF, DupeString('x', 64))));
end;

{ ---- TPoly1305Tests ----------------------------------------------------- }

procedure TPoly1305Tests.TestMac_Rfc8439;
const
  S36 = '36e5f6b5c5e06070f0efca96227a863e';
  Z16 = '00000000000000000000000000000000';
  F16 = 'ffffffffffffffffffffffffffffffff';
  KEY_A3_10 = '0100000000000000040000000000000000000000000000000000000000000000';
  MSG_A3_10 = 'e33594d7505e43b900000000000000003394d7505e4379cd0100000000000000' +
    '0000000000000000000000000000000001000000000000000000000000000000';
begin
  AssertEquals('2.5.2', 'a8061dc1305136c6c22b8baf0c0127a9',
    Hex(Poly1305(UnHex('85d6be7857556d337f4452fe42d506a80103808afb0db2fd4abff6af4149f51b'),
      'Cryptographic Forum Research Group')));
  AssertEquals('A.3 #1', Z16, Hex(Poly1305(UnHex(Z32), DupeString(Chr(0), 64))));
  AssertEquals('A.3 #2', S36, Hex(Poly1305(UnHex(Z16 + S36), IETF_TEXT)));
  AssertEquals('A.3 #3', 'f3477e7cd95417af89a6b8794c310cf0',
    Hex(Poly1305(UnHex(S36 + Z16), IETF_TEXT)));
  AssertEquals('A.3 #4', '4541669a7eaaee61e708dc7cbcc5eb62',
    Hex(Poly1305(UnHex(KEY_1C92), UnHex(JABBERWOCKY_HEX))));
  AssertEquals('A.3 #5', '03000000000000000000000000000000',
    Hex(Poly1305(UnHex('02' + Copy(Z32, 0, 62)), UnHex(F16))));
  AssertEquals('A.3 #6', '03000000000000000000000000000000',
    Hex(Poly1305(UnHex('02' + Copy(Z16, 0, 30) + F16), UnHex('02' + Copy(Z16, 0, 30)))));
  AssertEquals('A.3 #7', '05000000000000000000000000000000',
    Hex(Poly1305(UnHex('01' + Copy(Z32, 0, 62)),
      UnHex(F16 + 'f0ffffffffffffffffffffffffffffff' + '11000000000000000000000000000000'))));
  AssertEquals('A.3 #8', Z16,
    Hex(Poly1305(UnHex('01' + Copy(Z32, 0, 62)),
      UnHex(F16 + 'fbfefefefefefefefefefefefefefefe' + '01010101010101010101010101010101'))));
  AssertEquals('A.3 #9', 'faffffffffffffffffffffffffffffff',
    Hex(Poly1305(UnHex('02' + Copy(Z32, 0, 62)), UnHex('fdffffffffffffffffffffffffffffff'))));
  AssertEquals('A.3 #10', '14000000000000005500000000000000',
    Hex(Poly1305(UnHex(KEY_A3_10), UnHex(MSG_A3_10))));
  AssertEquals('A.3 #11', '13000000000000000000000000000000',
    Hex(Poly1305(UnHex(KEY_A3_10), UnHex(Copy(MSG_A3_10, 0, 96)))));
end;

procedure TPoly1305Tests.TestIncremental_MatchesOneShot;
var
  R: TTestBytes;
  Key, Msg, Want: string;
  M: TPoly1305;
  Piece, P, N: Int;
begin
  R := TTestBytes.Create(1305);
  Key := R.Bytes(32);
  Msg := R.Bytes(300);
  Want := Hex(Poly1305(Key, Msg));
  for Piece := 1 to 40 do
  begin
    M := TPoly1305.Create(Key);
    P := 0;
    while P < Length(Msg) do
    begin
      N := Piece;
      if P + N > Length(Msg) then
        N := Length(Msg) - P;
      M.UpdateBuf(@Msg[P], N);
      P := P + N;
    end;
    AssertEquals('pieces of ' + IntToStr(Piece), Want, Hex(M.Finish()));
    M.Free();
  end;
  M := TPoly1305.Create(Key);
  M.Update(Copy(Msg, 0, 100));
  M.Update('');
  M.Update(Copy(Msg, 100, 200));
  AssertEquals('string pieces', Want, Hex(M.Finish()));
  M.Free();
end;

procedure TPoly1305Tests.TestMatchesOpenSsl_Random;
const
  Edges: array[0..9] of Int = (0, 1, 15, 16, 17, 31, 32, 33, 64, 65);
var
  R: TTestBytes;
  Key, Msg: string;
  I, Len: Int;
begin
  if not OsslMacAvailable() then
  begin
    Ignore('OpenSSL 3 libcrypto not found');
    Exit;
  end;
  AssertEquals('reference', 'a8061dc1305136c6c22b8baf0c0127a9',
    Hex(OsslMac('POLY1305', UnHex('85d6be7857556d337f4452fe42d506a80103808afb0db2fd4abff6af4149f51b'),
      'Cryptographic Forum Research Group')));
  R := TTestBytes.Create(130513);
  for I := 0 to 199 do
  begin
    Key := R.Bytes(32);
    { keys whose r or s halves are all ones exercise the reduction }
    if (I mod 7) = 3 then
      Key := DupeString(Chr($FF), 32);
    if I < 10 then
      Len := Edges[I]
    else
      Len := R.Below(600);
    Msg := R.Bytes(Len);
    if (I mod 5) = 4 then
      Msg := DupeString(Chr($FF), Len);
    AssertEquals('round ' + IntToStr(I) + ' length ' + IntToStr(Len),
      Hex(OsslMac('POLY1305', Key, Msg)), Hex(Poly1305(Key, Msg)));
  end;
end;

{ ---- TChaCha20Poly1305Tests --------------------------------------------- }

procedure TChaCha20Poly1305Tests.TestPolyKeyGen_Rfc8439;
begin
  AssertEquals('2.6.2', '8ad5a08b905f81cc815040274ab29471a833b637e3fd0da508dbb8e2fdd1a646',
    Hex(Poly1305KeyGen(UnHex(KEY_80_9F), UnHex('000000000001020304050607'))));
  AssertEquals('A.4 #1', '76b8e0ada0f13d90405d6ae55386bd28bdd219b8a08ded1aa836efcc8b770dc7',
    Hex(Poly1305KeyGen(UnHex(Z32), UnHex(Z12))));
  AssertEquals('A.4 #2', 'ecfa254f845f647473d3cb140da9e87606cb33066c447b87bc2666dde3fbb739',
    Hex(Poly1305KeyGen(UnHex(KEY_ONE), UnHex(NONCE_2))));
  AssertEquals('A.4 #3', '965e3bc6f9ec7ed9560808f4d229f94b137ff275ca9b3fcbdd59deaad23310ae',
    Hex(Poly1305KeyGen(UnHex(KEY_1C92), UnHex(NONCE_2))));
end;

procedure TChaCha20Poly1305Tests.TestAead_Rfc8439_2_8_2;
var
  A: TChaCha20Poly1305;
  C, T, P, S: string;
const
  NONCE = '070000004041424344454647';
  AAD = '50515253c0c1c2c3c4c5c6c7';
  TAG = '1ae10b594f09e26a7e902ecbd0600691';
begin
  A := TChaCha20Poly1305.Create(UnHex(KEY_80_9F));
  A.Encrypt(UnHex(NONCE), UnHex(AAD), SUNSCREEN, C, T);
  AssertEquals('ciphertext', CT_2_8_2, Hex(C));
  AssertEquals('tag', TAG, Hex(T));
  AssertTrue('decrypts', A.Decrypt(UnHex(NONCE), UnHex(AAD), C, T, P));
  AssertEquals('plaintext', SUNSCREEN, P);
  S := A.Seal(UnHex(NONCE), UnHex(AAD), SUNSCREEN);
  AssertEquals('sealed', CT_2_8_2 + TAG, Hex(S));
  AssertTrue('opens', A.Open(UnHex(NONCE), UnHex(AAD), S, P));
  AssertEquals('opened', SUNSCREEN, P);
  A.Free();
end;

procedure TChaCha20Poly1305Tests.TestAeadDecrypt_Rfc8439_A5;
var
  A: TChaCha20Poly1305;
  P: string;
begin
  A := TChaCha20Poly1305.Create(UnHex(KEY_1C92));
  AssertTrue('tag verifies', A.Decrypt(UnHex('000000000102030405060708'),
    UnHex('f33388860000000000004e91'), UnHex(CT_A5),
    UnHex('eead9d67890cbb22392336fea1851f38'), P));
  AssertEquals('plaintext', PT_A5_HEX, Hex(P));
  A.Free();
end;

procedure TChaCha20Poly1305Tests.TestTampering_Rejected;
var
  A: TChaCha20Poly1305;
  Nonce, Aad, S, P, Buf: string;
  I: Int;
begin
  A := TChaCha20Poly1305.Create(UnHex(KEY_80_9F));
  Nonce := UnHex('070000004041424344454647');
  Aad := UnHex('50515253c0c1c2c3c4c5c6c7');
  S := A.Seal(Nonce, Aad, SUNSCREEN);
  AssertTrue('untouched opens', A.Open(Nonce, Aad, S, P));
  for I := 0 to Length(S) - 1 do
  begin
    AssertFalse('flipped byte ' + IntToStr(I), A.Open(Nonce, Aad, Flip(S, I), P));
    AssertEquals('no plaintext ' + IntToStr(I), '', P);
  end;
  AssertFalse('AAD', A.Open(Nonce, Flip(Aad, 3), S, P));
  AssertFalse('nonce', A.Open(Flip(Nonce, 11), Aad, S, P));
  AssertFalse('truncated', A.Open(Nonce, Aad, Copy(S, 0, Length(S) - 1), P));
  AssertFalse('shorter than a tag', A.Open(Nonce, Aad, Copy(S, 0, 15), P));
  { the output buffer of a failed DecryptBuf is zeroed }
  Buf := Flip(S, 0);
  AssertFalse('in place', A.DecryptBuf(Nonce, Aad, Pointer(Buf), Pointer(Buf),
    Length(SUNSCREEN), @Buf[Length(SUNSCREEN)]));
  AssertEquals('zeroed', DupeString(Chr(0), Length(SUNSCREEN)),
    Copy(Buf, 0, Length(SUNSCREEN)));
  A.Free();
end;

procedure TChaCha20Poly1305Tests.TestInPlace;
var
  A: TChaCha20Poly1305;
  Nonce, Buf, Tag: string;
begin
  A := TChaCha20Poly1305.Create(UnHex(KEY_80_9F));
  Nonce := UnHex('070000004041424344454647');
  Buf := Copy(SUNSCREEN, 0, Length(SUNSCREEN));
  SetLength(Tag, 16);
  A.EncryptBuf(Nonce, UnHex('50515253c0c1c2c3c4c5c6c7'), Pointer(Buf), Pointer(Buf),
    Length(Buf), Pointer(Tag));
  AssertEquals('ciphertext in place', CT_2_8_2, Hex(Buf));
  AssertEquals('tag', '1ae10b594f09e26a7e902ecbd0600691', Hex(Tag));
  AssertTrue('decrypts in place', A.DecryptBuf(Nonce, UnHex('50515253c0c1c2c3c4c5c6c7'),
    Pointer(Buf), Pointer(Buf), Length(Buf), Pointer(Tag)));
  AssertEquals('plaintext in place', SUNSCREEN, Buf);
  A.Free();
end;

procedure TChaCha20Poly1305Tests.TestMatchesOpenSsl_Random;
const
  Edges: array[0..11] of Int = (0, 1, 15, 16, 17, 63, 64, 65, 127, 128, 129, 256);
var
  R: TTestBytes;
  A: TChaCha20Poly1305;
  Key, Nonce, Aad, Plain, C, T, WantC, WantT, P: string;
  I, Len: Int;
  Have: Boolean;
begin
  Have := OsslCiphersAvailable();
  R := TTestBytes.Create(8439);
  for I := 0 to 79 do
  begin
    Key := R.Bytes(32);
    Nonce := R.Bytes(12);
    Aad := R.Bytes(R.Below(40));
    if I < 12 then
      Len := Edges[I]
    else
      Len := R.Below(1500);
    Plain := R.Bytes(Len);
    A := TChaCha20Poly1305.Create(Key);
    A.Encrypt(Nonce, Aad, Plain, C, T);
    AssertTrue('round trip ' + IntToStr(I), A.Decrypt(Nonce, Aad, C, T, P));
    AssertEquals('plaintext ' + IntToStr(I), Hex(Plain), Hex(P));
    if Have then
    begin
      WantC := OsslAeadEncrypt('chacha20-poly1305', Key, Nonce, Aad, Plain, 16, WantT);
      AssertEquals('OpenSSL ciphertext ' + IntToStr(I), Hex(WantC), Hex(C));
      AssertEquals('OpenSSL tag ' + IntToStr(I), Hex(WantT), Hex(T));
    end;
    A.Free();
  end;
  if not Have then
    Ignore('OpenSSL 3 libcrypto not found (round trips passed)');
end;

procedure TChaCha20Poly1305Tests.TestBadParameters_Raise;
var
  A: TChaCha20Poly1305;
  C, T: string;
  Raised: Boolean;
begin
  Raised := False;
  try
    A := TChaCha20Poly1305.Create(UnHex('0011'));
  except
    on E: ECryptoError do
      Raised := True;
  end;
  AssertTrue('2-byte key', Raised);
  A := TChaCha20Poly1305.Create(UnHex(KEY_80_9F));
  Raised := False;
  try
    A.Encrypt(UnHex('0011'), '', 'abc', C, T);
  except
    on E: ECryptoError do
      Raised := True;
  end;
  AssertTrue('2-byte nonce', Raised);
  A.Free();
end;

initialization
  RegisterTest(TChaCha20Tests);
  RegisterTest(TPoly1305Tests);
  RegisterTest(TChaCha20Poly1305Tests);

end.
