{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for Security.X25519 against the RFC 7748 vectors (section 5.2 and
  the section 6.1 Diffie-Hellman example) and against OpenSSL's X25519 on
  random keys.  Self-registers via the initialization section. }

unit X25519.Tests;

interface

uses
  blaise.testing, SysUtils, StrUtils, Security.Crypto, Security.X25519,
  CipherTest.Support, OpenSSL.Reference;

type
  TX25519Tests = class(TTestCase)
  published
    { RFC 7748 section 5.2: the two single scalar multiplications. }
    procedure TestScalarMult_Rfc7748_5_2;
    { RFC 7748 section 5.2: k := X25519(k, u), u := old k, from k = u = 9,
      after 1 and 1,000 iterations. }
    procedure TestIterated_Rfc7748_5_2;
    { The same after 1,000,000 iterations: minutes of work, so it runs only
      when BLAISE_SLOW_TESTS=1 and is ignored otherwise. }
    procedure TestIterated_Million_OptIn;
    { RFC 7748 section 6.1: Alice's and Bob's public keys and their shared
      secret, computed from either side. }
    procedure TestDiffieHellman_Rfc7748_6_1;
    { The top bit of u is ignored, and u values from p to 2^255 - 1 act as
      u - p (RFC 7748 section 5); the scalar's clamped bits are ignored. }
    procedure TestInputMasking;
    { Points of small order (0, 1, the order-8 points, p - 1, p, p + 1)
      give the all-zero secret: X25519ScalarMult returns it and
      X25519SharedSecret rejects it. }
    procedure TestSmallOrderPoints_Rejected;
    { TX25519KeyPair and X25519GenerateKeyPair: random pairs agree on the
      shared secret; a pair from a private key has that key's public key. }
    procedure TestKeyPairs_Agree;
    { Random private keys: public keys and shared secrets equal OpenSSL's
      (EVP_PKEY X25519; ignored without OpenSSL 3). }
    procedure TestMatchesOpenSsl_Random;
    { A scalar, u-coordinate or private key other than 32 bytes raises
      ECryptoError. }
    procedure TestBadLengths_Raise;
  end;

implementation

const
  NINE = '0900000000000000000000000000000000000000000000000000000000000000';
  ALICE_PRIV = '77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a';
  ALICE_PUB = '8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a';
  BOB_PRIV = '5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb';
  BOB_PUB = 'de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f';
  SHARED = '4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742';
  SCALAR_1 = 'a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4';

function Iterate(ACount: Int): string;
var
  K, U, Old: string;
  I: Int;
begin
  K := UnHex(NINE);
  U := UnHex(NINE);
  for I := 1 to ACount do
  begin
    Old := K;
    K := X25519ScalarMult(K, U);
    U := Old;
  end;
  Result := ToHex(K);
end;

procedure TX25519Tests.TestScalarMult_Rfc7748_5_2;
begin
  AssertEquals('vector 1',
    'c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552',
    ToHex(X25519ScalarMult(UnHex(SCALAR_1),
      UnHex('e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c'))));
  AssertEquals('vector 2',
    '95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957',
    ToHex(X25519ScalarMult(
      UnHex('4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d'),
      UnHex('e5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493'))));
end;

procedure TX25519Tests.TestIterated_Rfc7748_5_2;
begin
  AssertEquals('1 iteration',
    '422c8e7a6227d7bca1350b3e2bb7279f7897b87bb6854b783c60e80311ae3079', Iterate(1));
  AssertEquals('1,000 iterations',
    '684cf59ba83309552800ef566f2f4d3c1c3887c49360e3875f2eb94d99532c51', Iterate(1000));
end;

procedure TX25519Tests.TestIterated_Million_OptIn;
begin
  if GetEnvironmentVariable('BLAISE_SLOW_TESTS') <> '1' then
  begin
    Ignore('set BLAISE_SLOW_TESTS=1 to run the 1,000,000-iteration vector');
    Exit;
  end;
  AssertEquals('1,000,000 iterations',
    '7c3911e0ab2586fd864497297e575e6f3bc601c0883c30df5f4dd2d24f665424',
    Iterate(1000000));
end;

procedure TX25519Tests.TestDiffieHellman_Rfc7748_6_1;
var
  S: string;
begin
  AssertEquals('Alice public', ALICE_PUB, ToHex(X25519PublicKey(UnHex(ALICE_PRIV))));
  AssertEquals('Bob public', BOB_PUB, ToHex(X25519PublicKey(UnHex(BOB_PRIV))));
  AssertTrue('Alice accepts', X25519SharedSecret(UnHex(ALICE_PRIV), UnHex(BOB_PUB), S));
  AssertEquals('Alice shared', SHARED, ToHex(S));
  AssertTrue('Bob accepts', X25519SharedSecret(UnHex(BOB_PRIV), UnHex(ALICE_PUB), S));
  AssertEquals('Bob shared', SHARED, ToHex(S));
end;

procedure TX25519Tests.TestInputMasking;
var
  K, U, Want: string;
begin
  K := UnHex(SCALAR_1);
  U := UnHex('e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c');
  Want := ToHex(X25519ScalarMult(K, U));
  { the same u with bit 255 set }
  U[31] := Byte(U[31]) or $80;
  AssertEquals('top bit of u ignored', Want, ToHex(X25519ScalarMult(K, U)));
  { 9 + p = 2^255 - 10, and the same with bit 255 set }
  AssertEquals('p + 9 acts as 9', ToHex(X25519ScalarMult(K, UnHex(NINE))),
    ToHex(X25519ScalarMult(K,
      UnHex('f6ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f'))));
  AssertEquals('p + 9 with bit 255 acts as 9', ToHex(X25519ScalarMult(K, UnHex(NINE))),
    ToHex(X25519ScalarMult(K,
      UnHex('f6ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff'))));
  { the scalar's bits 0 to 2 and 255 are cleared and 254 set by clamping }
  U := UnHex('e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c');
  K[0] := Byte(K[0]) or 7;
  K[31] := (Byte(K[31]) or $80) and $BF;
  AssertEquals('clamped bits ignored', Want, ToHex(X25519ScalarMult(K, U)));
end;

procedure TX25519Tests.TestSmallOrderPoints_Rejected;
const
  Points: array[0..6] of string = (
    '0000000000000000000000000000000000000000000000000000000000000000',
    '0100000000000000000000000000000000000000000000000000000000000000',
    'e0eb7a7c3b41b8ae1656e3faf19fc46ada098deb9c32b1fd866205165f49b800',
    '5f9c95bca3508c24b1d0b1559c83ef5b04445cc4581c8e86d8224eddd09f1157',
    'ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f',
    'edffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f',
    'eeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f');
var
  I: Int;
  S: string;
begin
  for I := 0 to High(Points) do
  begin
    AssertEquals('zeros ' + IntToStr(I), DupeString('0', 64),
      ToHex(X25519ScalarMult(UnHex(SCALAR_1), UnHex(Points[I]))));
    AssertFalse('rejected ' + IntToStr(I),
      X25519SharedSecret(UnHex(SCALAR_1), UnHex(Points[I]), S));
    AssertEquals('no secret ' + IntToStr(I), '', S);
  end;
end;

procedure TX25519Tests.TestKeyPairs_Agree;
var
  A, B, C: TX25519KeyPair;
  Sa, Sb, Priv, Pub: string;
  I: Int;
begin
  for I := 1 to 5 do
  begin
    A := TX25519KeyPair.Create();
    B := TX25519KeyPair.Create();
    AssertEquals('public key length', 32, Length(A.PublicKey));
    AssertTrue('A accepts', A.SharedSecret(B.PublicKey, Sa));
    AssertTrue('B accepts', B.SharedSecret(A.PublicKey, Sb));
    AssertEquals('agree ' + IntToStr(I), ToHex(Sa), ToHex(Sb));
    AssertTrue('different pairs', A.PublicKey <> B.PublicKey);
    A.Free();
    B.Free();
  end;
  X25519GenerateKeyPair(Priv, Pub);
  AssertEquals('generated private key', 32, Length(Priv));
  AssertEquals('generated public key', ToHex(X25519PublicKey(Priv)), ToHex(Pub));
  C := TX25519KeyPair.CreateFromPrivateKey(UnHex(ALICE_PRIV));
  AssertEquals('from a private key', ALICE_PUB, ToHex(C.PublicKey));
  AssertTrue('with Bob', C.SharedSecret(UnHex(BOB_PUB), Sa));
  AssertEquals('RFC 7748 6.1 secret', SHARED, ToHex(Sa));
  C.Free();
end;

procedure TX25519Tests.TestMatchesOpenSsl_Random;
var
  R: TTestBytes;
  A, B, PubA, PubB, S: string;
  I: Int;
begin
  if not OsslX25519Available() then
  begin
    Ignore('OpenSSL 3 libcrypto not found');
    Exit;
  end;
  AssertEquals('reference', ALICE_PUB, ToHex(OsslX25519PublicKey(UnHex(ALICE_PRIV))));
  R := TTestBytes.Create(7748);
  for I := 0 to 99 do
  begin
    A := R.Bytes(32);
    B := R.Bytes(32);
    PubA := X25519PublicKey(A);
    PubB := X25519PublicKey(B);
    AssertEquals('public key ' + IntToStr(I), ToHex(OsslX25519PublicKey(A)), ToHex(PubA));
    AssertTrue('accepts ' + IntToStr(I), X25519SharedSecret(A, PubB, S));
    AssertEquals('shared ' + IntToStr(I), ToHex(OsslX25519Derive(A, PubB)), ToHex(S));
    { a random 32-byte string as the peer's u, top bit included }
    PubB := R.Bytes(32);
    AssertEquals('random u ' + IntToStr(I), ToHex(OsslX25519Derive(A, PubB)),
      ToHex(X25519ScalarMult(A, PubB)));
  end;
end;

procedure TX25519Tests.TestBadLengths_Raise;
var
  Raised: Boolean;
  S: string;
begin
  Raised := False;
  try
    X25519ScalarMult(UnHex('0011'), UnHex(NINE));
  except
    on E: ECryptoError do
      Raised := True;
  end;
  AssertTrue('short scalar', Raised);
  Raised := False;
  try
    X25519ScalarMult(UnHex(SCALAR_1), UnHex(NINE) + 'x');
  except
    on E: ECryptoError do
      Raised := True;
  end;
  AssertTrue('long u', Raised);
  Raised := False;
  try
    X25519SharedSecret(UnHex(SCALAR_1), '', S);
  except
    on E: ECryptoError do
      Raised := True;
  end;
  AssertTrue('empty peer key', Raised);
  Raised := False;
  try
    TX25519KeyPair.CreateFromPrivateKey('short');
  except
    on E: ECryptoError do
      Raised := True;
  end;
  AssertTrue('short private key', Raised);
end;

initialization
  RegisterTest(TX25519Tests);

end.
