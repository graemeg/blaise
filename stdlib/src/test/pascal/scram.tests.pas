{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for Security.Scram: the SCRAM-SHA-256 exchange of RFC 7677
  section 3 and the SCRAM-SHA-1 exchange of RFC 5802 section 5, reproduced
  byte for byte by both sides; PostgreSQL SCRAM-SHA-256 secrets checked
  against an independent computation with Python's hashlib, hmac and
  base64; channel binding; and the failures (wrong password, tampered proof,
  nonce, channel-binding echo and server signature, malformed messages,
  iteration counts out of range).  Self-registers via the initialization
  section. }

unit Scram.Tests;

interface

uses
  blaise.testing, SysUtils, StrUtils, Security.Crypto, Security.Scram,
  Encoding.Base64;

type
  TScramTests = class(TTestCase)
  published
    procedure TestRfc7677_ClientMessages;
    procedure TestRfc7677_ServerMessages;
    procedure TestRfc5802_Sha1BothSides;
    procedure TestPostgresSecret_KnownSalt;
    procedure TestPostgresSecret_NormalisesPassword;
    procedure TestPostgresSecret_RandomSaltRoundTrip;
    procedure TestPostgresSecret_RejectsMalformed;
    procedure TestNameEscaping;
    procedure TestEmptyUserName_AsPostgresClientsSend;
    procedure TestGeneratedNonces;
    procedure TestWrongPassword;
    procedure TestTamperedProof;
    procedure TestTamperedClientFinalNonce;
    procedure TestBadChannelBindingEcho;
    procedure TestTamperedServerSignature;
    procedure TestServerErrorReachesClient;
    procedure TestClientRejectsBadServerFirst;
    procedure TestServerRejectsBadClientFirst;
    procedure TestServerRejectsMalformedClientFinal;
    procedure TestStepsOutOfOrder;
    procedure TestChannelBinding;
  end;

implementation

const
  { RFC 7677 section 3 }
  Rfc7677ClientNonce = 'rOprNGfwEbeRWgbNEkqO';
  Rfc7677ServerNonce = '%hvYDpWUa2RaTCAfuxFIlj)hNlF$k0';
  Rfc7677Salt = 'W22ZaJ0SNY7soEsUEjb6gQ==';
  Rfc7677ClientFirst = 'n,,n=user,r=rOprNGfwEbeRWgbNEkqO';
  Rfc7677ServerFirst = 'r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF$k0,' +
    's=W22ZaJ0SNY7soEsUEjb6gQ==,i=4096';
  Rfc7677ClientFinal = 'c=biws,r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF$k0,' +
    'p=dHzbZapWIk4jUhN+Ute9ytag9zjfMHgsqmmiz7AndVQ=';
  Rfc7677ServerFinal = 'v=6rriTRBi23WpRR/wtup+mMhUZUn/dB5nLTJRsjl95G4=';

  { RFC 5802 section 5 }
  Rfc5802ClientFirst = 'n,,n=user,r=fyko+d2lbbFgONRv9qkxdawL';
  Rfc5802ServerFirst = 'r=fyko+d2lbbFgONRv9qkxdawL3rfcNHYJY1ZVvWVs7j,' +
    's=QSXCR+Q6sek8bf92,i=4096';
  Rfc5802ClientFinal = 'c=biws,r=fyko+d2lbbFgONRv9qkxdawL3rfcNHYJY1ZVvWVs7j,' +
    'p=v0X8v3Bz2T0CJGbJQyF0X+HI4Ts=';
  Rfc5802ServerFinal = 'v=rmF9pqV8S7suAoZWja4dJRkFsKQ=';

{ The bytes 0, 1, ..., ACount - 1. }
function Ramp(ACount: Int): string;
var
  I: Int;
begin
  SetLength(Result, ACount);
  for I := 0 to ACount - 1 do
    Result[I] := Chr(I);
end;

function NewRfc7677Client(const APassword: string): TScramClient;
begin
  Result := TScramClient.Create(TSha256Digest, 'user', APassword);
  Result.ClientNonce := Rfc7677ClientNonce;
end;

function Rfc7677Verifier: TScramVerifier;
begin
  Result := ScramDeriveVerifier(TSha256Digest, 'pencil',
    Base64Decode(Rfc7677Salt), 4096);
end;

{ A server that has handled the RFC 7677 client-first-message and sent its
  server-first-message. }
function NewRfc7677Server: TScramServer;
var
  V: TScramVerifier;
begin
  Result := TScramServer.Create();
  Result.ServerNonce := Rfc7677ServerNonce;
  Result.HandleClientFirst(Rfc7677ClientFirst);
  V := Rfc7677Verifier();
  Result.ServerFirst(V);
  V.Free();
end;

{ 'ok', or 'error:' and the EScramError's ServerError. }
function ClientFinalOutcome(AClient: TScramClient; const AServerFirst: string): string;
begin
  try
    AClient.ClientFinal(AServerFirst);
    Result := 'ok';
  except
    on E: EScramError do
      Result := 'error:' + E.ServerError;
  end;
end;

function ServerFinalOutcome(AClient: TScramClient; const AServerFinal: string): string;
begin
  try
    AClient.VerifyServerFinal(AServerFinal);
    Result := 'ok';
  except
    on E: EScramError do
      Result := 'error:' + E.ServerError;
  end;
end;

function ClientFirstOutcome(AServer: TScramServer; const AClientFirst: string): string;
begin
  try
    AServer.HandleClientFirst(AClientFirst);
    Result := 'ok';
  except
    on E: EScramError do
      Result := 'error:' + E.ServerError;
  end;
end;

{ 'ok:' and the server-final-message, or 'refused:' and it. }
function ClientFinalAtServer(AServer: TScramServer; const AClientFinal: string): string;
var
  Reply: string;
begin
  if AServer.HandleClientFinal(AClientFinal, Reply) then
    Result := 'ok:' + Reply
  else
    Result := 'refused:' + Reply;
end;

{ AText with the character at AIndex replaced by AChar. }
function Patched(const AText: string; AIndex: Int; const AChar: string): string;
begin
  Result := Copy(AText, 0, AIndex) + AChar +
    Copy(AText, AIndex + 1, Length(AText) - AIndex - 1);
end;

{ ------------------------------------------------------------------ }

procedure TScramTests.TestRfc7677_ClientMessages;
var
  C: TScramClient;
begin
  { RFC 7677 section 3: user "user", password "pencil", the client nonce
    injected; every client message must match byte for byte. }
  C := NewRfc7677Client('pencil');
  AssertEquals('client-first', Rfc7677ClientFirst, C.ClientFirst());
  AssertEquals('client-final', Rfc7677ClientFinal, C.ClientFinal(Rfc7677ServerFirst));
  AssertFalse('not yet authenticated', C.Authenticated);
  C.VerifyServerFinal(Rfc7677ServerFinal);
  AssertTrue('server signature accepted', C.Authenticated);
  C.Free();
end;

procedure TScramTests.TestRfc7677_ServerMessages;
var
  S: TScramServer;
  V: TScramVerifier;
  Reply: string;
begin
  { RFC 7677 section 3 from the server's side, its nonce injected. }
  S := TScramServer.Create();
  S.ServerNonce := Rfc7677ServerNonce;
  S.HandleClientFirst(Rfc7677ClientFirst);
  AssertEquals('user name', 'user', S.Username);
  AssertEquals('no authzid', '', S.Authzid);
  AssertTrue('gs2 flag n', S.ClientChannelBinding = scbNone);
  V := Rfc7677Verifier();
  AssertEquals('server-first', Rfc7677ServerFirst, S.ServerFirst(V));
  V.Free();
  AssertTrue('proof accepted', S.HandleClientFinal(Rfc7677ClientFinal, Reply));
  AssertEquals('server-final', Rfc7677ServerFinal, Reply);
  AssertTrue('authenticated', S.Authenticated);
  S.Free();
end;

procedure TScramTests.TestRfc5802_Sha1BothSides;
var
  C: TScramClient;
  S: TScramServer;
  V: TScramVerifier;
  Reply: string;
begin
  { RFC 5802 section 5, SCRAM-SHA-1: user "user", password "pencil". }
  C := TScramClient.Create(TSha1Digest, 'user', 'pencil');
  C.ClientNonce := 'fyko+d2lbbFgONRv9qkxdawL';
  AssertEquals('client-first', Rfc5802ClientFirst, C.ClientFirst());
  AssertEquals('client-final', Rfc5802ClientFinal, C.ClientFinal(Rfc5802ServerFirst));
  C.VerifyServerFinal(Rfc5802ServerFinal);
  AssertTrue('client authenticated the server', C.Authenticated);
  C.Free();

  S := TScramServer.Create(TSha1Digest);
  S.ServerNonce := '3rfcNHYJY1ZVvWVs7j';
  S.HandleClientFirst(Rfc5802ClientFirst);
  V := ScramDeriveVerifier(TSha1Digest, 'pencil', Base64Decode('QSXCR+Q6sek8bf92'), 4096);
  AssertEquals('server-first', Rfc5802ServerFirst, S.ServerFirst(V));
  V.Free();
  AssertTrue('proof accepted', S.HandleClientFinal(Rfc5802ClientFinal, Reply));
  AssertEquals('server-final', Rfc5802ServerFinal, Reply);
  S.Free();
end;

procedure TScramTests.TestPostgresSecret_KnownSalt;
var
  V: TScramVerifier;
begin
  (* No PostgreSQL was at hand, so the expected secrets come from an
     independent computation with Python 3 (no Blaise code involved):

       def pg_secret(pw, salt, i):
           salted = hashlib.pbkdf2_hmac('sha256', pw, salt, i)
           ck = hmac.new(salted, b'Client Key', 'sha256').digest()
           sk = hmac.new(salted, b'Server Key', 'sha256').digest()
           b = lambda x: base64.b64encode(x).decode()
           return 'SCRAM-SHA-256$%d:%s$%s:%s' % (i, b(salt),
               b(hashlib.sha256(ck).digest()), b(sk))

     with salt = bytes(range(16)) and pw the password bytes. *)
  V := ScramDeriveVerifier(TSha256Digest, 'pencil', Ramp(16), 4096);
  AssertEquals('pencil',
    'SCRAM-SHA-256$4096:AAECAwQFBgcICQoLDA0ODw==$zHCdol2044/ZyWzPLi7oxApCkamKw9Z+E4U/QApd/5Y=' +
    ':dd5peBOitVnLNFu7VmwP+HiDaaw4OUCv396eVCWhYiE=', ScramFormatPostgresSecret(V));
  V.Free();
  { a password SASLprep rejects (U+0007) is used as raw bytes }
  V := ScramDeriveVerifier(TSha256Digest, 'pass' + Chr(7) + 'word', Ramp(16), 10000);
  AssertEquals('prohibited character, raw bytes',
    'SCRAM-SHA-256$10000:AAECAwQFBgcICQoLDA0ODw==$FbffEnJbB+vXycRu0vnAUxB72WQ9gIaIfWJ/BtSQcVM=' +
    ':aQGaQ0WA19Q4BBE8C83o8l3UD5qVA1uhoD/QwzQMiWM=', ScramFormatPostgresSecret(V));
  V.Free();
  { so is one that is not UTF-8 }
  V := ScramDeriveVerifier(TSha256Digest, Chr($FF) + Chr($FE) + 'pw', Ramp(16), 4096);
  AssertEquals('invalid UTF-8, raw bytes',
    'SCRAM-SHA-256$4096:AAECAwQFBgcICQoLDA0ODw==$qrK/DL5BYkOO+q7Gx5PLX5MPEvfb9pw9VPRyYni4yEY=' +
    ':oLpBsA9K5uoI/cCefrmEUyVCSpRsqRw742g+jwJihHY=', ScramFormatPostgresSecret(V));
  V.Free();
end;

procedure TScramTests.TestPostgresSecret_NormalisesPassword;
var
  V: TScramVerifier;
begin
  { Python: the secret of the SASLprep'd password, computed from 'IX' and
    from NFKC('pa' U+0308 'ss') = 'p' U+00E4 'ss'. }
  V := ScramDeriveVerifier(TSha256Digest, 'I' + Chr($C2) + Chr($AD) + 'X', Ramp(16), 4096);
  AssertEquals('soft hyphen mapped to nothing',
    'SCRAM-SHA-256$4096:AAECAwQFBgcICQoLDA0ODw==$Hvybl93RfCHqfqLiTzsBHz9FA2JH0lY8NzX3ES+JAB0=' +
    ':36RFvraaEsq6EdU8f0zs6/hpb0vgxhjNZecZXSUZKgs=', ScramFormatPostgresSecret(V));
  V.Free();
  { U+2168 ROMAN NUMERAL NINE normalises to 'IX' too (RFC 4013 example 5) }
  V := ScramDeriveVerifier(TSha256Digest, Chr($E2) + Chr($85) + Chr($A8), Ramp(16), 4096);
  AssertEquals('roman numeral nine',
    'SCRAM-SHA-256$4096:AAECAwQFBgcICQoLDA0ODw==$Hvybl93RfCHqfqLiTzsBHz9FA2JH0lY8NzX3ES+JAB0=' +
    ':36RFvraaEsq6EdU8f0zs6/hpb0vgxhjNZecZXSUZKgs=', ScramFormatPostgresSecret(V));
  V.Free();
  V := ScramDeriveVerifier(TSha256Digest, 'pa' + Chr($CC) + Chr($88) + 'ss', Ramp(16), 4096);
  AssertEquals('combining diaeresis composed',
    'SCRAM-SHA-256$4096:AAECAwQFBgcICQoLDA0ODw==$u3AjPEemlhsKOdePKZzAp/fVMuY+LC5exylHwtPxlxQ=' +
    ':Kl3HMF4T8sL9xEXS8gdDCpEJEDmEaV2xaMtpjJC8j5c=', ScramFormatPostgresSecret(V));
  V.Free();
  AssertEquals('ScramNormalizePassword', 'IX',
    ScramNormalizePassword('I' + Chr($C2) + Chr($AD) + 'X'));
  AssertEquals('ScramNormalizePassword raw', 'a' + Chr(7),
    ScramNormalizePassword('a' + Chr(7)));
end;

procedure TScramTests.TestPostgresSecret_RandomSaltRoundTrip;
var
  Secret, Secret2, Reply: string;
  V: TScramVerifier;
  C: TScramClient;
  S: TScramServer;
begin
  Secret := ScramPostgresSecret('correct horse');
  AssertTrue('prefix', StartsStr('SCRAM-SHA-256$4096:', Secret));
  Secret2 := ScramPostgresSecret('correct horse');
  AssertNotEquals('a fresh salt each time', Secret, Secret2);
  V := ScramParsePostgresSecret(Secret);
  AssertNotNull('parsed', V);
  AssertEquals('iterations', 4096, V.Iterations);
  AssertEquals('16-byte salt', 16, Length(V.Salt));
  AssertEquals('formats back', Secret, ScramFormatPostgresSecret(V));

  { the server needs only the parsed secret }
  C := TScramClient.Create(TSha256Digest, '', 'correct horse');
  S := TScramServer.Create();
  S.HandleClientFirst(C.ClientFirst());
  AssertTrue('accepted', S.HandleClientFinal(C.ClientFinal(S.ServerFirst(V)), Reply));
  C.VerifyServerFinal(Reply);
  AssertTrue('client accepted the server', C.Authenticated);
  C.Free();
  S.Free();
  V.Free();

  V := ScramParsePostgresSecret(ScramPostgresSecret('pw', 12345, 24));
  AssertEquals('custom iterations', 12345, V.Iterations);
  AssertEquals('custom salt length', 24, Length(V.Salt));
  V.Free();
end;

procedure TScramTests.TestPostgresSecret_RejectsMalformed;
const
  Keys = '$zHCdol2044/ZyWzPLi7oxApCkamKw9Z+E4U/QApd/5Y=:dd5peBOitVnLNFu7VmwP+HiDaaw4OUCv396eVCWhYiE=';
  Salt = 'AAECAwQFBgcICQoLDA0ODw==';
begin
  AssertNotNull('well-formed', ScramParsePostgresSecret('SCRAM-SHA-256$4096:' + Salt + Keys));
  AssertNull('empty', ScramParsePostgresSecret(''));
  AssertNull('md5 secret', ScramParsePostgresSecret('md5a3556571e93b0d20722ba62be61e8c2d'));
  AssertNull('other mechanism', ScramParsePostgresSecret('SCRAM-SHA-1$4096:' + Salt + Keys));
  AssertNull('zero iterations', ScramParsePostgresSecret('SCRAM-SHA-256$0:' + Salt + Keys));
  AssertNull('negative iterations', ScramParsePostgresSecret('SCRAM-SHA-256$-1:' + Salt + Keys));
  AssertNull('huge iterations',
    ScramParsePostgresSecret('SCRAM-SHA-256$99999999999:' + Salt + Keys));
  AssertNull('non-numeric iterations', ScramParsePostgresSecret('SCRAM-SHA-256$4k:' + Salt + Keys));
  AssertNull('empty salt', ScramParsePostgresSecret('SCRAM-SHA-256$4096:' + Keys));
  AssertNull('bad base64 salt', ScramParsePostgresSecret('SCRAM-SHA-256$4096:AA*A' + Keys));
  AssertNull('missing server key', ScramParsePostgresSecret('SCRAM-SHA-256$4096:' + Salt +
    '$zHCdol2044/ZyWzPLi7oxApCkamKw9Z+E4U/QApd/5Y='));
  AssertNull('short stored key', ScramParsePostgresSecret('SCRAM-SHA-256$4096:' + Salt +
    '$AAAA:dd5peBOitVnLNFu7VmwP+HiDaaw4OUCv396eVCWhYiE='));
  AssertNull('missing iterations', ScramParsePostgresSecret('SCRAM-SHA-256$' + Salt + Keys));
end;

procedure TScramTests.TestNameEscaping;
var
  Unescaped: string;
  S: TScramServer;
  C: TScramClient;
begin
  { RFC 5802 section 5.1: ',' and '=' in a saslname are =2C and =3D }
  AssertEquals('escape', 'a=2Cb=3Dc=3D=2C', ScramEscapeName('a,b=c=,'));
  AssertTrue('unescape', ScramUnescapeName('a=2Cb=3Dc', Unescaped));
  AssertEquals('unescaped', 'a,b=c', Unescaped);
  AssertFalse('lower-case escape', ScramUnescapeName('a=2cb', Unescaped));
  AssertFalse('unknown escape', ScramUnescapeName('a=41', Unescaped));
  AssertFalse('truncated escape', ScramUnescapeName('a=2', Unescaped));
  AssertFalse('bare comma', ScramUnescapeName('a,b', Unescaped));

  C := TScramClient.Create(TSha256Digest, 'jo,e=x', 'pw');
  C.ClientNonce := 'abc';
  AssertEquals('client escapes', 'n,,n=jo=2Ce=3Dx,r=abc', C.ClientFirst());
  C.Free();
  S := TScramServer.Create();
  S.HandleClientFirst('n,a=adm=3Din,n=jo=2Ce=3Dx,r=abc');
  AssertEquals('server unescapes the user', 'jo,e=x', S.Username);
  AssertEquals('server unescapes the authzid', 'adm=in', S.Authzid);
  S.Free();
end;

procedure TScramTests.TestEmptyUserName_AsPostgresClientsSend;
var
  C: TScramClient;
  S: TScramServer;
  V: TScramVerifier;
  First, Reply: string;
begin
  C := TScramClient.Create(TSha256Digest, '', 'pencil');
  C.ClientNonce := Rfc7677ClientNonce;
  First := C.ClientFirst();
  AssertEquals('libpq-style client-first', 'n,,n=,r=rOprNGfwEbeRWgbNEkqO', First);
  S := TScramServer.Create();
  S.HandleClientFirst(First);
  AssertEquals('empty user name', '', S.Username);
  V := Rfc7677Verifier();
  AssertTrue('accepted', S.HandleClientFinal(C.ClientFinal(S.ServerFirst(V)), Reply));
  C.VerifyServerFinal(Reply);
  AssertTrue('mutual', C.Authenticated);
  V.Free();
  C.Free();
  S.Free();
end;

procedure TScramTests.TestGeneratedNonces;
var
  C1, C2: TScramClient;
  S: TScramServer;
  V: TScramVerifier;
  First1, First2, ServerFirst: string;
begin
  C1 := TScramClient.Create(TSha256Digest, 'u', 'p');
  C2 := TScramClient.Create(TSha256Digest, 'u', 'p');
  First1 := C1.ClientFirst();
  First2 := C2.ClientFirst();
  { 18 random bytes, base64: 24 characters }
  AssertEquals('nonce length', Length('n,,n=u,r=') + 24, Length(First1));
  AssertEquals('client nonce kept', Copy(First1, 9, 24), C1.ClientNonce);
  AssertNotEquals('nonces differ', First1, First2);
  S := TScramServer.Create();
  S.HandleClientFirst(First1);
  V := Rfc7677Verifier();
  ServerFirst := S.ServerFirst(V);
  AssertEquals('server nonce length', 24, Length(S.ServerNonce));
  AssertTrue('combined nonce', StartsStr('r=' + C1.ClientNonce + S.ServerNonce + ',', ServerFirst));
  V.Free();
  C1.Free();
  C2.Free();
  S.Free();
end;

procedure TScramTests.TestWrongPassword;
var
  C: TScramClient;
  S: TScramServer;
  Final: string;
begin
  C := NewRfc7677Client('pencil!');
  C.ClientFirst();
  Final := C.ClientFinal(Rfc7677ServerFirst);
  AssertNotEquals('a different proof', Rfc7677ClientFinal, Final);
  S := NewRfc7677Server();
  AssertEquals('server refuses', 'refused:e=invalid-proof', ClientFinalAtServer(S, Final));
  AssertFalse('not authenticated', S.Authenticated);
  { the client then sees the server's error }
  AssertEquals('client sees it', 'error:invalid-proof', ServerFinalOutcome(C, 'e=invalid-proof'));
  AssertFalse('client not authenticated', C.Authenticated);
  { a client with the wrong password also rejects the genuine server signature }
  C.Free();
  C := NewRfc7677Client('Pencil');
  C.ClientFirst();
  C.ClientFinal(Rfc7677ServerFirst);
  AssertEquals('server signature for another password', 'error:other-error',
    ServerFinalOutcome(C, Rfc7677ServerFinal));
  C.Free();
  S.Free();
end;

procedure TScramTests.TestTamperedProof;
var
  S: TScramServer;
  ProofAt: Int;
begin
  ProofAt := Pos('p=', Rfc7677ClientFinal) + 2;
  S := NewRfc7677Server();
  AssertEquals('first proof byte changed', 'refused:e=invalid-proof',
    ClientFinalAtServer(S, Patched(Rfc7677ClientFinal, ProofAt, 'e')));
  S.Free();
  S := NewRfc7677Server();
  { the last proof character before the padding: 'Q' to 'g' keeps the
    unused low bits zero, so the base64 stays canonical }
  AssertEquals('last proof byte changed', 'refused:e=invalid-proof',
    ClientFinalAtServer(S, Patched(Rfc7677ClientFinal, Length(Rfc7677ClientFinal) - 2, 'g')));
  S.Free();
  S := NewRfc7677Server();
  AssertEquals('non-canonical base64 proof', 'refused:e=other-error',
    ClientFinalAtServer(S, Patched(Rfc7677ClientFinal, Length(Rfc7677ClientFinal) - 2, 'R')));
  S.Free();
  S := NewRfc7677Server();
  AssertEquals('short proof', 'refused:e=invalid-proof',
    ClientFinalAtServer(S, 'c=biws,r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF$k0,p=AAAA'));
  S.Free();
  S := NewRfc7677Server();
  AssertEquals('empty proof', 'refused:e=invalid-proof',
    ClientFinalAtServer(S, 'c=biws,r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF$k0,p='));
  S.Free();
end;

procedure TScramTests.TestTamperedClientFinalNonce;
var
  S: TScramServer;
begin
  S := NewRfc7677Server();
  AssertEquals('nonce changed', 'refused:e=other-error', ClientFinalAtServer(S,
    'c=biws,r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF$k1,' +
    'p=dHzbZapWIk4jUhN+Ute9ytag9zjfMHgsqmmiz7AndVQ='));
  S.Free();
  S := NewRfc7677Server();
  AssertEquals('only the client nonce', 'refused:e=other-error', ClientFinalAtServer(S,
    'c=biws,r=rOprNGfwEbeRWgbNEkqO,p=dHzbZapWIk4jUhN+Ute9ytag9zjfMHgsqmmiz7AndVQ='));
  S.Free();
end;

procedure TScramTests.TestBadChannelBindingEcho;
var
  S: TScramServer;
begin
  { "biws" is base64 of "n,,"; "eSws" of "y,," }
  S := NewRfc7677Server();
  AssertEquals('y,, echoed for n,,', 'refused:e=channel-bindings-dont-match',
    ClientFinalAtServer(S, 'c=eSws,r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF$k0,' +
    'p=dHzbZapWIk4jUhN+Ute9ytag9zjfMHgsqmmiz7AndVQ='));
  S.Free();
  S := NewRfc7677Server();
  AssertEquals('binding data appended', 'refused:e=channel-bindings-dont-match',
    ClientFinalAtServer(S, 'c=' + Base64Encode('n,,xyz') +
    ',r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF$k0,' +
    'p=dHzbZapWIk4jUhN+Ute9ytag9zjfMHgsqmmiz7AndVQ='));
  S.Free();
  S := NewRfc7677Server();
  AssertEquals('c= not base64', 'refused:e=other-error',
    ClientFinalAtServer(S, 'c=bi*s,r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF$k0,' +
    'p=dHzbZapWIk4jUhN+Ute9ytag9zjfMHgsqmmiz7AndVQ='));
  S.Free();
end;

procedure TScramTests.TestTamperedServerSignature;
var
  C: TScramClient;
begin
  C := NewRfc7677Client('pencil');
  C.ClientFirst();
  C.ClientFinal(Rfc7677ServerFirst);
  AssertEquals('one character changed', 'error:other-error',
    ServerFinalOutcome(C, Patched(Rfc7677ServerFinal, 2, '7')));
  AssertFalse('not authenticated', C.Authenticated);
  C.Free();
  C := NewRfc7677Client('pencil');
  C.ClientFirst();
  C.ClientFinal(Rfc7677ServerFirst);
  AssertEquals('truncated signature', 'error:other-error',
    ServerFinalOutcome(C, 'v=6rriTRBi23WpRR/wtup+mMhUZUn/dB5nLTJRsjl9'));
  C.Free();
  C := NewRfc7677Client('pencil');
  C.ClientFirst();
  C.ClientFinal(Rfc7677ServerFirst);
  AssertEquals('no v=', 'error:other-error', ServerFinalOutcome(C, 'x'));
  C.Free();
end;

procedure TScramTests.TestServerErrorReachesClient;
var
  C: TScramClient;
begin
  C := NewRfc7677Client('pencil');
  C.ClientFirst();
  C.ClientFinal(Rfc7677ServerFirst);
  AssertEquals('e=other-error', 'error:other-error', ServerFinalOutcome(C, 'e=other-error'));
  C.Free();
  C := NewRfc7677Client('pencil');
  C.ClientFirst();
  C.ClientFinal(Rfc7677ServerFirst);
  AssertEquals('e=unknown-user', 'error:unknown-user', ServerFinalOutcome(C, 'e=unknown-user'));
  C.Free();
end;

procedure TScramTests.TestClientRejectsBadServerFirst;

  procedure Check(const AWhat, AServerFirst, AExpected: string);
  var
    C: TScramClient;
  begin
    C := NewRfc7677Client('pencil');
    C.ClientFirst();
    AssertEquals(AWhat, AExpected, ClientFinalOutcome(C, AServerFirst));
    C.Free();
  end;

begin
  Check('well-formed', Rfc7677ServerFirst, 'ok');
  Check('optional extension ignored', Rfc7677ServerFirst + ',x=1', 'ok');
  Check('empty', '', 'error:other-error');
  Check('mandatory extension', 'm=x,' + Rfc7677ServerFirst, 'error:extensions-not-supported');
  Check('nonce of another client',
    'r=XOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF$k0,s=W22ZaJ0SNY7soEsUEjb6gQ==,i=4096',
    'error:other-error');
  Check('no server part in the nonce',
    'r=rOprNGfwEbeRWgbNEkqO,s=W22ZaJ0SNY7soEsUEjb6gQ==,i=4096', 'error:other-error');
  Check('truncated client nonce', 'r=rOprNGfw,s=W22ZaJ0SNY7soEsUEjb6gQ==,i=4096',
    'error:other-error');
  Check('iteration count 0',
    'r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF$k0,s=W22ZaJ0SNY7soEsUEjb6gQ==,i=0',
    'error:other-error');
  Check('negative iteration count',
    'r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF$k0,s=W22ZaJ0SNY7soEsUEjb6gQ==,i=-1',
    'error:other-error');
  Check('iteration count above MaxIterations',
    'r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF$k0,s=W22ZaJ0SNY7soEsUEjb6gQ==,i=10000001',
    'error:other-error');
  Check('huge iteration count',
    'r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF$k0,s=W22ZaJ0SNY7soEsUEjb6gQ==,' +
    'i=99999999999999999999999', 'error:other-error');
  Check('non-numeric iteration count',
    'r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF$k0,s=W22ZaJ0SNY7soEsUEjb6gQ==,i=4096x',
    'error:other-error');
  Check('salt not base64',
    'r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF$k0,s=W22ZaJ0SNY7so*sUEjb6gQ==,i=4096',
    'error:other-error');
  Check('empty salt', 'r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF$k0,s=,i=4096',
    'error:other-error');
  Check('attributes out of order',
    's=W22ZaJ0SNY7soEsUEjb6gQ==,r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF$k0,i=4096',
    'error:other-error');
  Check('no iteration count',
    'r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF$k0,s=W22ZaJ0SNY7soEsUEjb6gQ==',
    'error:other-error');
end;

procedure TScramTests.TestServerRejectsBadClientFirst;

  procedure Check(const AWhat, AClientFirst, AExpected: string);
  var
    S: TScramServer;
  begin
    S := TScramServer.Create();
    AssertEquals(AWhat, AExpected, ClientFirstOutcome(S, AClientFirst));
    S.Free();
  end;

begin
  Check('well-formed', Rfc7677ClientFirst, 'ok');
  Check('y flag, server without binding', 'y,,n=user,r=abc', 'ok');
  Check('optional extension ignored', Rfc7677ClientFirst + ',x=1', 'ok');
  Check('empty', '', 'error:other-error');
  Check('no GS2 header', 'n=user,r=abc', 'error:other-error');
  Check('unknown GS2 flag', 'x,,n=user,r=abc', 'error:other-error');
  Check('authzid without a=', 'n,user,n=user,r=abc', 'error:invalid-username-encoding');
  Check('mandatory extension', 'n,,m=ext,n=user,r=abc', 'error:extensions-not-supported');
  Check('no user name', 'n,,r=abc', 'error:other-error');
  Check('user name not first', 'n,,r=abc,n=user', 'error:invalid-username-encoding');
  Check('bad escape in user name', 'n,,n=a=2cb,r=abc', 'error:invalid-username-encoding');
  Check('no nonce', 'n,,n=user', 'error:other-error');
  Check('empty nonce', 'n,,n=user,r=', 'error:other-error');
  Check('nonce with a space', 'n,,n=user,r=a b', 'error:other-error');
  Check('p= to a server without binding', 'p=tls-server-end-point,,n=user,r=abc',
    'error:channel-binding-not-supported');
  Check('malformed attribute', 'n,,n=user,r=abc,garbage', 'error:other-error');
end;

procedure TScramTests.TestServerRejectsMalformedClientFinal;
var
  S: TScramServer;
begin
  S := NewRfc7677Server();
  AssertEquals('empty', 'refused:e=other-error', ClientFinalAtServer(S, ''));
  S.Free();
  S := NewRfc7677Server();
  AssertEquals('no proof', 'refused:e=other-error', ClientFinalAtServer(S,
    'c=biws,r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF$k0'));
  S.Free();
  S := NewRfc7677Server();
  AssertEquals('proof not base64', 'refused:e=other-error', ClientFinalAtServer(S,
    'c=biws,r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF$k0,p=dHzb*apWIk4jUhN+Ute9ytag9zjfMHgsqmmiz7AndVQ='));
  S.Free();
  S := NewRfc7677Server();
  AssertEquals('proof not last', 'refused:e=other-error', ClientFinalAtServer(S,
    'c=biws,r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF$k0,' +
    'p=dHzbZapWIk4jUhN+Ute9ytag9zjfMHgsqmmiz7AndVQ=,x=1'));
  S.Free();
  S := NewRfc7677Server();
  { an extension before the proof is part of the signed message: it is
    accepted syntactically, and the proof (made without it) then fails }
  AssertEquals('extension before the proof', 'refused:e=invalid-proof', ClientFinalAtServer(S,
    'c=biws,r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF$k0,x=1,' +
    'p=dHzbZapWIk4jUhN+Ute9ytag9zjfMHgsqmmiz7AndVQ='));
  S.Free();
end;

procedure TScramTests.TestStepsOutOfOrder;
var
  C: TScramClient;
  S: TScramServer;
  V: TScramVerifier;
  Raised: Boolean;
  Reply: string;
begin
  C := NewRfc7677Client('pencil');
  AssertEquals('ClientFinal before ClientFirst', 'error:',
    ClientFinalOutcome(C, Rfc7677ServerFirst));
  C.Free();
  C := NewRfc7677Client('pencil');
  C.ClientFirst();
  AssertEquals('VerifyServerFinal before ClientFinal', 'error:',
    ServerFinalOutcome(C, Rfc7677ServerFinal));
  C.Free();
  C := NewRfc7677Client('pencil');
  C.ClientFirst();
  C.ClientFinal(Rfc7677ServerFirst);
  C.VerifyServerFinal(Rfc7677ServerFinal);
  AssertEquals('VerifyServerFinal twice', 'error:', ServerFinalOutcome(C, Rfc7677ServerFinal));
  C.Free();

  S := TScramServer.Create();
  V := Rfc7677Verifier();
  Raised := False;
  try
    S.ServerFirst(V);
  except
    on E: EScramError do
      Raised := True;
  end;
  AssertTrue('ServerFirst before HandleClientFirst', Raised);
  S.Free();
  S := NewRfc7677Server();
  AssertTrue('first final accepted', S.HandleClientFinal(Rfc7677ClientFinal, Reply));
  Raised := False;
  try
    S.HandleClientFinal(Rfc7677ClientFinal, Reply);
  except
    on E: EScramError do
      Raised := True;
  end;
  AssertTrue('a replayed client-final is not handled twice', Raised);
  S.Free();
  S := TScramServer.Create();
  S.HandleClientFirst(Rfc7677ClientFirst);
  Raised := False;
  try
    S.ServerFirst(nil);
  except
    on E: EScramError do
      Raised := E.ServerError = 'unknown-user';
  end;
  AssertTrue('no verifier', Raised);
  S.Free();
  V.Free();
end;

procedure TScramTests.TestChannelBinding;
const
  { what a TLS layer would supply for tls-server-end-point (RFC 5929): the
    hash of the server certificate; any bytes do for the mechanism }
  CertHash = 'certificate-hash-0123456789abcdef';
var
  C: TScramClient;
  S: TScramServer;
  V: TScramVerifier;
  Final, Reply: string;
begin
  V := Rfc7677Verifier();
  { p=tls-server-end-point, matching data }
  C := TScramClient.Create(TSha256Digest, 'user', 'pencil');
  C.SetChannelBinding(scbRequired, 'tls-server-end-point', CertHash);
  S := TScramServer.Create();
  S.SetChannelBinding('tls-server-end-point', CertHash);
  S.HandleClientFirst(C.ClientFirst());
  AssertTrue('client required binding', S.ClientChannelBinding = scbRequired);
  AssertEquals('binding type', 'tls-server-end-point', S.ClientChannelBindingType);
  Final := C.ClientFinal(S.ServerFirst(V));
  AssertTrue('c= carries header and data', StartsStr('c=' +
    Base64Encode('p=tls-server-end-point,,' + CertHash) + ',', Final));
  AssertTrue('bound exchange accepted', S.HandleClientFinal(Final, Reply));
  C.VerifyServerFinal(Reply);
  AssertTrue('mutual', C.Authenticated);
  C.Free();
  S.Free();

  { the client sees another certificate (a man in the middle) }
  C := TScramClient.Create(TSha256Digest, 'user', 'pencil');
  C.SetChannelBinding(scbRequired, 'tls-server-end-point', 'another-certificate-hash');
  S := TScramServer.Create();
  S.SetChannelBinding('tls-server-end-point', CertHash);
  S.HandleClientFirst(C.ClientFirst());
  AssertEquals('different binding data', 'refused:e=channel-bindings-dont-match',
    ClientFinalAtServer(S, C.ClientFinal(S.ServerFirst(V))));
  C.Free();
  S.Free();

  { 'y' to a server that offers binding: a downgrade }
  C := TScramClient.Create(TSha256Digest, 'user', 'pencil');
  C.SetChannelBinding(scbNotUsed);
  S := TScramServer.Create();
  S.SetChannelBinding('tls-server-end-point', CertHash);
  AssertEquals('y to a binding server', 'error:server-does-support-channel-binding',
    ClientFirstOutcome(S, C.ClientFirst()));
  C.Free();
  S.Free();

  { 'y' to a server without binding: fine, and c= is base64("y,,") }
  C := TScramClient.Create(TSha256Digest, 'user', 'pencil');
  C.SetChannelBinding(scbNotUsed);
  S := TScramServer.Create();
  S.HandleClientFirst(C.ClientFirst());
  Final := C.ClientFinal(S.ServerFirst(V));
  AssertTrue('c=eSws', StartsStr('c=eSws,', Final));
  AssertTrue('y exchange accepted', S.HandleClientFinal(Final, Reply));
  C.Free();
  S.Free();

  { an unsupported binding type }
  S := TScramServer.Create();
  S.SetChannelBinding('tls-server-end-point', CertHash);
  AssertEquals('tls-unique not offered', 'error:unsupported-channel-binding-type',
    ClientFirstOutcome(S, 'p=tls-unique,,n=user,r=abc'));
  S.Free();
  V.Free();
end;

initialization
  RegisterTest(TScramTests);

end.
