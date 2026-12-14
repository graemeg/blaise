{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for Security.Aes, the AES block function.  Every vector runs on the
  constant-time software (bitsliced) path and, where the CPU has AES
  instructions, on the hardware path; the hardware tests are ignored on a
  CPU without them.  Self-registers via the initialization section. }

unit Aes.Tests;

interface

uses
  blaise.testing, SysUtils, Security.Aes, CipherTest.Support, OpenSSL.Reference;

type
  TAesTests = class(TTestCase)
  private
    procedure NeedHardware;
    { Encrypts APlain under AKey with AImpl, expects ACipher, and decrypts
      it back (hex arguments). }
    procedure CheckEcb(const ALabel: string; AImpl: TAesImplementation;
      const AKey, APlain, ACipher: string);
    procedure CheckFips197(AImpl: TAesImplementation);
    procedure CheckSp80038a(AImpl: TAesImplementation);
    procedure CheckAesavs(AImpl: TAesImplementation);
  published
    { FIPS-197 appendix C.1, C.2, C.3: the AES-128, AES-192 and AES-256
      example vectors, encrypt and decrypt. }
    procedure TestFips197AppendixC_Software;
    procedure TestFips197AppendixC_Hardware;
    { NIST SP 800-38A appendix F.1: ECB-AES128, ECB-AES192 and ECB-AES256,
      four blocks each, encrypt and decrypt. }
    procedure TestSp80038aEcb_Software;
    procedure TestSp80038aEcb_Hardware;
    { NIST CAVP AESAVS known-answer samples (ECBGFSbox, ECBKeySbox,
      ECBVarTxt, ECBVarKey; 128- and 256-bit keys), encrypt and decrypt. }
    procedure TestAesavsKat_Software;
    procedure TestAesavsKat_Hardware;
    { The software path groups four blocks; counts 1..9 cover every
      partial group, in place and between buffers. }
    procedure TestBlockCounts_InPlaceAndOutOfPlace;
    { Random keys and blocks: the software and hardware paths agree. }
    procedure TestSoftwareMatchesHardware_Random;
    { Random keys and blocks against OpenSSL's libcrypto (ignored without
      OpenSSL 3). }
    procedure TestMatchesOpenSsl_Random;
    { A key of the wrong length, a block of the wrong length and ECB data
      that is not whole blocks raise EAesError. }
    procedure TestBadSizes_Raise;
    { aiHardware raises exactly when the CPU has no AES instructions; the
      object reports the path it took. }
    procedure TestImplementationSelection;
  end;

implementation

procedure TAesTests.NeedHardware;
begin
  if not AesHardwareAvailable() then
    Ignore('this CPU has no AES instructions');
end;

procedure TAesTests.CheckEcb(const ALabel: string; AImpl: TAesImplementation;
  const AKey, APlain, ACipher: string);
var
  A: TAes;
begin
  A := TAes.Create(UnHex(AKey), AImpl);
  AssertEquals(ALabel + ' encrypt', ACipher, ToHex(A.EncryptEcb(UnHex(APlain))));
  AssertEquals(ALabel + ' decrypt', APlain, ToHex(A.DecryptEcb(UnHex(ACipher))));
end;

procedure TAesTests.CheckFips197(AImpl: TAesImplementation);
begin
  { FIPS-197 appendix C.1 (AES-128) }
  CheckEcb('C.1', AImpl, '000102030405060708090a0b0c0d0e0f',
    '00112233445566778899aabbccddeeff', '69c4e0d86a7b0430d8cdb78070b4c55a');
  { FIPS-197 appendix C.2 (AES-192) }
  CheckEcb('C.2', AImpl, '000102030405060708090a0b0c0d0e0f1011121314151617',
    '00112233445566778899aabbccddeeff', 'dda97ca4864cdfe06eaf70a0ec0d7191');
  { FIPS-197 appendix C.3 (AES-256) }
  CheckEcb('C.3', AImpl,
    '000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f',
    '00112233445566778899aabbccddeeff', '8ea2b7ca516745bfeafc49904b496089');
end;

procedure TAesTests.CheckSp80038a(AImpl: TAesImplementation);
const
  Plain = '6bc1bee22e409f96e93d7e117393172a' + 'ae2d8a571e03ac9c9eb76fac45af8e51'
    + '30c81c46a35ce411e5fbc1191a0a52ef' + 'f69f2445df4f9b17ad2b417be66c3710';
begin
  { SP 800-38A F.1.1 / F.1.2 ECB-AES128 }
  CheckEcb('F.1.1', AImpl, '2b7e151628aed2a6abf7158809cf4f3c', Plain,
    '3ad77bb40d7a3660a89ecaf32466ef97' + 'f5d3d58503b9699de785895a96fdbaaf'
    + '43b1cd7f598ece23881b00e3ed030688' + '7b0c785e27e8ad3f8223207104725dd4');
  { SP 800-38A F.1.3 / F.1.4 ECB-AES192 }
  CheckEcb('F.1.3', AImpl, '8e73b0f7da0e6452c810f32b809079e562f8ead2522c6b7b', Plain,
    'bd334f1d6e45f25ff712a214571fa5cc' + '974104846d0ad3ad7734ecb3ecee4eef'
    + 'ef7afd2270e2e60adce0ba2face6444e' + '9a4b41ba738d6c72fb16691603c18e0e');
  { SP 800-38A F.1.5 / F.1.6 ECB-AES256 }
  CheckEcb('F.1.5', AImpl,
    '603deb1015ca71be2b73aef0857d77811f352c073b6108d72d9810a30914dff4', Plain,
    'f3eed1bdb5d2a03c064b5a7e3db181f8' + '591ccb10d410ed26dc5ba74a31362870'
    + 'b6ed21b99ca6f4f9f153e7b1beafed1d' + '23304b7a39f9f3ff067d8d8f9e24ecc7');
end;

procedure TAesTests.CheckAesavs(AImpl: TAesImplementation);
const
  Z16 = '00000000000000000000000000000000';
  Z32 = Z16 + Z16;
begin
  { CAVP AESAVS ECBGFSbox128.rsp (key all zero) }
  CheckEcb('GFSbox128 0', AImpl, Z16, 'f34481ec3cc627bacd5dc3fb08f273e6',
    '0336763e966d92595a567cc9ce537f5e');
  CheckEcb('GFSbox128 1', AImpl, Z16, '9798c4640bad75c7c3227db910174e72',
    'a9a1631bf4996954ebc093957b234589');
  CheckEcb('GFSbox128 2', AImpl, Z16, '96ab5c2ff612d9dfaae8c31f30c42168',
    'ff4f8391a6a40ca5b25d23bedd44a597');
  { CAVP AESAVS ECBKeySbox128.rsp (plaintext all zero) }
  CheckEcb('KeySbox128 0', AImpl, '10a58869d74be5a374cf867cfb473859', Z16,
    '6d251e6944b051e04eaa6fb4dbf78465');
  CheckEcb('KeySbox128 1', AImpl, 'caea65cdbb75e9169ecd22ebe6e54675', Z16,
    '6e29201190152df4ee058139def610bb');
  { CAVP AESAVS ECBVarTxt128.rsp count 0 and ECBVarKey128.rsp count 0 }
  CheckEcb('VarTxt128 0', AImpl, Z16, '80000000000000000000000000000000',
    '3ad78e726c1ec02b7ebfe92b23d9ec34');
  CheckEcb('VarKey128 0', AImpl, '80000000000000000000000000000000', Z16,
    '0edd33d3c621e546455bd8ba1418bec8');
  { CAVP AESAVS ECBGFSbox256.rsp (key all zero) }
  CheckEcb('GFSbox256 0', AImpl, Z32, '014730f80ac625fe84f026c60bfd547d',
    '5c9d844ed46f9885085e5d6a4f94c7d7');
  CheckEcb('GFSbox256 1', AImpl, Z32, '0b24af36193ce4665f2825d7b4749c98',
    'a9ff75bd7cf6613d3731c77c3b6d0c04');
  { CAVP AESAVS ECBKeySbox256.rsp count 0 }
  CheckEcb('KeySbox256 0', AImpl,
    'c47b0294dbbbee0fec4757f22ffeee3587ca4730c3d33b691df38bab076bc558', Z16,
    '46f2fb342d6f0ab477476fc501242c5f');
  { CAVP AESAVS ECBVarTxt256.rsp count 0 and ECBVarKey256.rsp count 0 }
  CheckEcb('VarTxt256 0', AImpl, Z32, '80000000000000000000000000000000',
    'ddc6bf790c15760d8d9aeb6f9a75fd4e');
  CheckEcb('VarKey256 0', AImpl,
    '8000000000000000000000000000000000000000000000000000000000000000', Z16,
    'e35a6dcb19b201a01ebcfa8aa22b5759');
end;

procedure TAesTests.TestFips197AppendixC_Software;
begin
  CheckFips197(aiSoftware);
end;

procedure TAesTests.TestFips197AppendixC_Hardware;
begin
  NeedHardware();
  CheckFips197(aiHardware);
end;

procedure TAesTests.TestSp80038aEcb_Software;
begin
  CheckSp80038a(aiSoftware);
end;

procedure TAesTests.TestSp80038aEcb_Hardware;
begin
  NeedHardware();
  CheckSp80038a(aiHardware);
end;

procedure TAesTests.TestAesavsKat_Software;
begin
  CheckAesavs(aiSoftware);
end;

procedure TAesTests.TestAesavsKat_Hardware;
begin
  NeedHardware();
  CheckAesavs(aiHardware);
end;

procedure TAesTests.TestBlockCounts_InPlaceAndOutOfPlace;
var
  R: TTestBytes;
  Soft, Auto: TAes;
  Key, Plain, Ref, Buf, Out1: string;
  N: Int;
begin
  R := TTestBytes.Create(1197);
  Key := R.Bytes(32);
  Soft := TAes.Create(Key, aiSoftware);
  Auto := TAes.Create(Key);
  for N := 1 to 9 do
  begin
    Plain := R.Bytes(16 * N);
    { the reference: one block at a time }
    Ref := '';
    while Length(Ref) < Length(Plain) do
      Ref := Ref + Soft.EncryptBlock(Copy(Plain, Length(Ref), 16));
    Buf := Copy(Plain, 0, Length(Plain));
    Soft.EncryptBlocks(Pointer(Buf), Pointer(Buf), N);
    AssertEquals('software in place, ' + IntToStr(N) + ' blocks', ToHex(Ref), ToHex(Buf));
    Soft.DecryptBlocks(Pointer(Buf), Pointer(Buf), N);
    AssertEquals('software decrypt in place', ToHex(Plain), ToHex(Buf));
    Out1 := Auto.EncryptEcb(Plain);
    AssertEquals('default path, ' + IntToStr(N) + ' blocks', ToHex(Ref), ToHex(Out1));
    AssertEquals('default path decrypt', ToHex(Plain), ToHex(Auto.DecryptEcb(Out1)));
  end;
end;

procedure TAesTests.TestSoftwareMatchesHardware_Random;
var
  R: TTestBytes;
  Soft, Hard: TAes;
  Key, Data: string;
  I, KeyLen: Int;
begin
  NeedHardware();
  R := TTestBytes.Create(4242);
  for I := 0 to 59 do
  begin
    KeyLen := 16 + 8 * (I mod 3);
    Key := R.Bytes(KeyLen);
    Data := R.Bytes(16 * (1 + R.Below(12)));
    Soft := TAes.Create(Key, aiSoftware);
    Hard := TAes.Create(Key, aiHardware);
    AssertEquals('encrypt, key ' + IntToStr(KeyLen), ToHex(Soft.EncryptEcb(Data)),
      ToHex(Hard.EncryptEcb(Data)));
    AssertEquals('decrypt, key ' + IntToStr(KeyLen), ToHex(Soft.DecryptEcb(Data)),
      ToHex(Hard.DecryptEcb(Data)));
  end;
end;

procedure TAesTests.TestMatchesOpenSsl_Random;
var
  R: TTestBytes;
  Soft, Auto: TAes;
  Key, Data, Name, Want: string;
  I, KeyLen: Int;
begin
  if not OsslCiphersAvailable() then
    Ignore('OpenSSL 3 libcrypto not found');
  R := TTestBytes.Create(77);
  for I := 0 to 47 do
  begin
    KeyLen := 16 + 8 * (I mod 3);
    Key := R.Bytes(KeyLen);
    Data := R.Bytes(16 * (1 + R.Below(9)));
    Name := 'aes-' + IntToStr(KeyLen * 8) + '-ecb';
    Soft := TAes.Create(Key, aiSoftware);
    Auto := TAes.Create(Key);
    Want := ToHex(OsslCipher(Name, Key, '', Data, False));
    AssertEquals(Name + ' software', Want, ToHex(Soft.EncryptEcb(Data)));
    AssertEquals(Name + ' default', Want, ToHex(Auto.EncryptEcb(Data)));
    Want := ToHex(OsslCipher(Name, Key, '', Data, True));
    AssertEquals(Name + ' software decrypt', Want, ToHex(Soft.DecryptEcb(Data)));
    AssertEquals(Name + ' default decrypt', Want, ToHex(Auto.DecryptEcb(Data)));
  end;
end;

procedure TAesTests.TestBadSizes_Raise;
var
  A: TAes;
  Raised: Boolean;
begin
  Raised := False;
  try
    A := TAes.Create(UnHex('0001020304050607'));
  except
    on E: EAesError do
      Raised := True;
  end;
  AssertTrue('8-byte key', Raised);
  Raised := False;
  try
    A := TAes.Create(UnHex('000102030405060708090a0b0c0d0e0f10'));
  except
    on E: EAesError do
      Raised := True;
  end;
  AssertTrue('17-byte key', Raised);
  A := TAes.Create(UnHex('000102030405060708090a0b0c0d0e0f'));
  Raised := False;
  try
    A.EncryptBlock('short');
  except
    on E: EAesError do
      Raised := True;
  end;
  AssertTrue('short block', Raised);
  Raised := False;
  try
    A.DecryptEcb(UnHex('000102030405060708090a0b0c0d0e0f10'));
  except
    on E: EAesError do
      Raised := True;
  end;
  AssertTrue('17 bytes of ECB data', Raised);
  AssertEquals('empty ECB data', '', A.EncryptEcb(''));
end;

procedure TAesTests.TestImplementationSelection;
var
  A: TAes;
  Raised: Boolean;
begin
  A := TAes.Create(UnHex('000102030405060708090a0b0c0d0e0f'), aiSoftware);
  AssertFalse('aiSoftware', A.UsesHardware);
  AssertEquals('rounds', 10, A.Rounds);
  AssertEquals('key size', 16, A.KeySize);
  A := TAes.Create(UnHex('000102030405060708090a0b0c0d0e0f'));
  AssertEquals('aiAuto follows the CPU', AesHardwareAvailable(), A.UsesHardware);
  Raised := False;
  try
    A := TAes.Create(UnHex('000102030405060708090a0b0c0d0e0f'), aiHardware);
    AssertTrue('aiHardware', A.UsesHardware);
  except
    on E: EAesError do
      Raised := True;
  end;
  AssertEquals('aiHardware raises only without AES instructions',
    not AesHardwareAvailable(), Raised);
end;

initialization
  RegisterTest(TAesTests);

end.
