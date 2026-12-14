{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Security.Scram - the SCRAM SASL mechanism (RFC 5802), SCRAM-SHA-256
  (RFC 7677) by default, both sides, and the SCRAM verifier format
  PostgreSQL stores in pg_authid.rolpassword.

  TScramClient and TScramServer are message-level state machines: they
  build and check the four SCRAM messages and do no I/O, so a protocol
  (PostgreSQL's SASL messages, IMAP or SMTP AUTH, ...) can carry them over
  any transport.

    Client:                               Server:
      C := TScramClient.Create(            S := TScramServer.Create();
             TSha256Digest, User, Pw);
      Send(C.ClientFirst());           ->   S.HandleClientFirst(Msg);
                                            V := LookUp(S.Username);
                                       <-   Send(S.ServerFirst(V));
      Send(C.ClientFinal(Msg));        ->   Ok := S.HandleClientFinal(Msg, Reply);
                                       <-   Send(Reply);
      C.VerifyServerFinal(Msg);

  A step out of order, a malformed or failing message raises EScramError;
  for the server it carries the RFC 5802 server-error-value to report
  (TScramServer.HandleClientFinal instead returns False and the "e="
  reply).  The proof and the server signature are compared in constant
  time, and the salted password, client key, keys and signatures are zeroed
  as soon as they are used.

  The password goes through ScramNormalizePassword: SASLprep as PostgreSQL
  applies it (Security.SaslPrep's SaslPrepPostgres), or the raw bytes when
  it is not valid UTF-8 or SASLprep rejects it, as RFC 5802 leaves room for
  and PostgreSQL does.  So a verifier built here for any password is the
  one PostgreSQL builds.

  The user name is sent "saslname" escaped (',' as =2C, '=' as =3D).
  PostgreSQL clients send an empty name, as the server takes the role from
  the start-up packet; TScramServer accepts that, and Username is then ''.

  Channel binding: the client sends 'n' (it does not support channel
  binding) unless SetChannelBinding asks for 'y' (it does, but thinks the
  server does not) or 'p=<type>' with the binding data, such as
  tls-server-end-point's hash of the server certificate (RFC 5929) that a
  TLS layer provides; the mechanism is then SCRAM-SHA-256-PLUS.  The server
  checks the c= echo against the GS2 header and its own binding data. }

unit Security.Scram;

interface

uses
  SysUtils, Security.Crypto;

const
  { PostgreSQL's defaults (scram_iterations, SCRAM_DEFAULT_SALT_LEN). }
  ScramDefaultIterations = 4096;
  ScramDefaultSaltLength = 16;
  { The highest iteration count a TScramClient accepts by default, so that
    a server cannot make it compute for hours. }
  ScramDefaultMaxIterations = 10000000;

type
  { A SCRAM exchange failed.  ServerError is the RFC 5802 server-error-value
    that applies ('invalid-proof', 'invalid-encoding', ...), or for a client
    the value the server sent in "e="; '' when none applies. }
  EScramError = class(ECryptoError)
  public
    ServerError: string;
    constructor CreateError(const AMessage, AServerError: string);
  end;

  { What the client says about channel binding in its GS2 header. }
  TScramChannelBinding = (
    scbNone,          { 'n': the client does not support it }
    scbNotUsed,       { 'y': supported, but the server seems not to be }
    scbRequired       { 'p=<type>': binding to the channel, the -PLUS mechanism }
  );

  { What a server keeps for a user: the salt, the iteration count, StoredKey
    = H(ClientKey) and ServerKey, all raw bytes.  It cannot be used to log
    in as the user, only to check that a client knows the password.  Destroy
    zeroes the keys. }
  TScramVerifier = class
  public
    Iterations: Int;
    Salt: string;
    StoredKey: string;
    ServerKey: string;
    destructor Destroy; override;
  end;

  TScramClient = class
  private
    FHash: THashDigestClass;
    FUser: string;
    FPassword: string;
    FBinding: TScramChannelBinding;
    FBindingType: string;
    FBindingData: string;
    FClientNonce: string;
    FMaxIterations: Int;
    FFirstBare: string;
    FExpectedServerSignature: string;
    FState: Int;
    FAuthenticated: Boolean;
    function Gs2Header: string;
  public
    { A client logging in as AUser (UTF-8; '' as PostgreSQL clients send)
      with APassword, over the digest algorithm AHash (TSha256Digest for
      SCRAM-SHA-256, TSha1Digest for SCRAM-SHA-1). }
    constructor Create(AHash: THashDigestClass; const AUser, APassword: string);
    { Wipes the password and the expected server signature. }
    destructor Destroy; override;
    { Chooses the GS2 channel-binding flag; for scbRequired, ABindingType is
      the binding name (such as 'tls-server-end-point') and ABindingData
      its data.  Call before ClientFirst. }
    procedure SetChannelBinding(ABinding: TScramChannelBinding;
      const ABindingType: string = ''; const ABindingData: string = '');
    { The client-first-message. }
    function ClientFirst: string;
    { Checks the server-first-message AServerFirst (the server's nonce must
      extend ours, the salt be base64, the iteration count be 1 to
      MaxIterations) and returns the client-final-message with the proof. }
    function ClientFinal(const AServerFirst: string): string;
    { Checks the server-final-message: raises EScramError, with the server's
      error, for "e=", and for a server signature that does not match. }
    procedure VerifyServerFinal(const AServerFinal: string);
    { The client nonce: printable ASCII except ','.  Left empty, ClientFirst
      makes one of 18 random bytes, base64 encoded, as libpq does; set it
      only to reproduce a recorded exchange. }
    property ClientNonce: string read FClientNonce write FClientNonce;
    { The highest iteration count accepted from a server. }
    property MaxIterations: Int read FMaxIterations write FMaxIterations;
    { True once VerifyServerFinal has accepted the server's signature. }
    property Authenticated: Boolean read FAuthenticated;
  end;

  TScramServer = class
  private
    FHash: THashDigestClass;
    FSupportsBinding: Boolean;
    FBindingType: string;
    FBindingData: string;
    FServerNonce: string;
    FUsername: string;
    FAuthzid: string;
    FGs2Header: string;
    FClientBinding: TScramChannelBinding;
    FClientBindingType: string;
    FClientNonce: string;
    FFirstBare: string;
    FServerFirst: string;
    FIterations: Int;
    FSalt: string;
    FStoredKey: string;
    FServerKey: string;
    FState: Int;
    FAuthenticated: Boolean;
  public
    { A server for the digest algorithm AHash (SCRAM-SHA-256 by default). }
    constructor Create(AHash: THashDigestClass = nil);
    { Wipes the keys it was given. }
    destructor Destroy; override;
    { Offers channel binding of type ABindingType ('tls-server-end-point')
      with this connection's binding data: a client that sends 'y' is then
      refused, and one that sends 'p=' must echo ABindingData.  Call before
      HandleClientFirst. }
    procedure SetChannelBinding(const ABindingType, ABindingData: string);
    { Parses the client-first-message; raises EScramError for a malformed
      one, an "m=" extension, or a channel binding the server cannot
      honour. }
    procedure HandleClientFirst(const AClientFirst: string);
    { The server-first-message, for the user's verifier AVerifier (which
      the server copies; the caller keeps ownership). }
    function ServerFirst(AVerifier: TScramVerifier): string;
    { Checks the client-final-message: the channel-binding echo, the nonce
      and the proof.  Returns True and the server-final-message "v=..." in
      AServerFinal when the client knows the password, else False and the
      "e=..." message to send.  Malformed messages also give False. }
    function HandleClientFinal(const AClientFinal: string;
      out AServerFinal: string): Boolean;
    { The server's part of the nonce.  Left empty, ServerFirst makes one of
      18 random bytes, base64 encoded, as PostgreSQL does; set it only to
      reproduce a recorded exchange. }
    property ServerNonce: string read FServerNonce write FServerNonce;
    { The user name and authorisation identity from the client-first-message,
      unescaped ('' when absent). }
    property Username: string read FUsername;
    property Authzid: string read FAuthzid;
    { The client's channel-binding flag and, for scbRequired, its type. }
    property ClientChannelBinding: TScramChannelBinding read FClientBinding;
    property ClientChannelBindingType: string read FClientBindingType;
    { True once HandleClientFinal has accepted the proof. }
    property Authenticated: Boolean read FAuthenticated;
  end;

{ The password as SCRAM hashes it: SASLprep as PostgreSQL applies it, or
  APassword unchanged when it is not UTF-8 or SASLprep rejects it. }
function ScramNormalizePassword(const APassword: string): string;

{ SaltedPassword = Hi(Normalize(APassword), ASalt, AIterations) (RFC 5802
  section 3), with PBKDF2 over HMAC-AHash. }
function ScramSaltedPassword(AHash: THashDigestClass; const APassword,
  ASalt: string; AIterations: Int): string;

{ A verifier derived from APassword: ClientKey = HMAC(SaltedPassword,
  "Client Key"), StoredKey = H(ClientKey), ServerKey = HMAC(SaltedPassword,
  "Server Key").  The caller owns the result. }
function ScramDeriveVerifier(AHash: THashDigestClass; const APassword,
  ASalt: string; AIterations: Int): TScramVerifier;

{ PostgreSQL's SCRAM-SHA-256 secret for APassword, as CREATE ROLE ...
  PASSWORD stores it:
    SCRAM-SHA-256$<iterations>:<base64 salt>$<base64 StoredKey>:<base64 ServerKey>
  with a fresh random salt of ASaltLength bytes. }
function ScramPostgresSecret(const APassword: string;
  AIterations: Int = ScramDefaultIterations;
  ASaltLength: Int = ScramDefaultSaltLength): string;

{ The PostgreSQL secret of a SCRAM-SHA-256 verifier. }
function ScramFormatPostgresSecret(AVerifier: TScramVerifier): string;

{ Parses a PostgreSQL SCRAM-SHA-256 secret.  Returns nil when ASecret is not
  one (another prefix, a bad iteration count, base64 or key length); the
  caller owns the result. }
function ScramParsePostgresSecret(const ASecret: string): TScramVerifier;

{ AName escaped as an RFC 5802 saslname: ',' as =2C and '=' as =3D. }
function ScramEscapeName(const AName: string): string;

{ The inverse of ScramEscapeName.  False when AName holds an '=' that is not
  =2C or =3D, or a ','. }
function ScramUnescapeName(const AName: string; out AResult: string): Boolean;

implementation

uses
  StrUtils, Generics.Collections, Encoding.Base64, Security.Kdf,
  Security.Random, Security.SaslPrep;

const
  StateInitial = 0;
  StateFirstDone = 1;     { client: first sent; server: client-first parsed }
  StateFinalDone = 2;     { client: final sent; server: server-first sent }
  StateFinished = 3;
  StateFailed = 4;

  NonceRawLength = 18;    { libpq and the PostgreSQL server: SCRAM_RAW_NONCE_LEN }

  ChComma = 44;
  ChEquals = 61;

{ ------------------------------------------------------------------ }
{ Helpers                                                             }
{ ------------------------------------------------------------------ }

{ Zeroes the bytes of S, a string this unit made and alone refers to, then
  empties it. }
procedure WipeOwned(var S: string);
var
  I: Int;
begin
  for I := 0 to Length(S) - 1 do
    S[I] := 0;
  S := '';
end;

{ A copy of S in a buffer of its own, which WipeOwned may then zero without
  touching the caller's string. }
function OwnedCopy(const S: string): string;
var
  I: Int;
begin
  SetLength(Result, Length(S));
  for I := 0 to Length(S) - 1 do
    Result[I] := S[I];
end;

function XorBytes(const A, B: string): string;
var
  I: Int;
begin
  SetLength(Result, Length(A));
  for I := 0 to Length(A) - 1 do
    Result[I] := Chr(Byte(A[I]) xor Byte(B[I]));
end;

function DigestSizeOf(AHash: THashDigestClass): Int;
var
  D: THashDigest;
begin
  D := AHash.Create();
  Result := D.DigestSize();
  D.Free();
end;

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

procedure Fail(const AMessage, AServerError: string);
begin
  raise EScramError.CreateError(AMessage, AServerError);
end;

{ Decodes standard, padded base64, rejecting anything that does not
  re-encode to exactly AText (stray characters, bad padding). }
function DecodeBase64Strict(const AText: string; out AResult: string): Boolean;
begin
  AResult := Base64Decode(AText);
  Result := Base64Encode(AResult) = AText;
  if not Result then
    AResult := '';
end;

{ RFC 5802 "printable": %x21-2B / %x2D-7E, the characters of a nonce. }
function IsPrintableNonce(const S: string): Boolean;
var
  I, B: Int;
begin
  if Length(S) = 0 then
    Exit(False);
  for I := 0 to Length(S) - 1 do
  begin
    B := Byte(S[I]);
    if (B < $21) or (B > $7E) or (B = ChComma) then
      Exit(False);
  end;
  Result := True;
end;

{ A fresh nonce: 18 random bytes, base64 encoded. }
function NewNonce: string;
begin
  Result := Base64Encode(RandomBytes(NonceRawLength));
end;

{ An attribute 'X=value' of a message, split; False when AAttr is not a
  letter followed by '='. }
function SplitAttr(const AAttr: string; out AName: Int;
  out AValue: string): Boolean;
var
  B: Int;
begin
  AName := 0;
  AValue := '';
  if (Length(AAttr) < 2) or (Byte(AAttr[1]) <> ChEquals) then
    Exit(False);
  B := Byte(AAttr[0]);
  if not (((B >= Ord('a')) and (B <= Ord('z'))) or
    ((B >= Ord('A')) and (B <= Ord('Z')))) then
    Exit(False);
  AName := B;
  AValue := Copy(AAttr, 2, Length(AAttr) - 2);
  Result := True;
end;

{ Parses a decimal iteration count: digits only, 1 to AMax. }
function ParseIterations(const AText: string; AMax: Int; out ACount: Int): Boolean;
var
  I, B: Int;
  V: Int64;
begin
  ACount := 0;
  if (Length(AText) = 0) or (Length(AText) > 18) then
    Exit(False);
  V := 0;
  for I := 0 to Length(AText) - 1 do
  begin
    B := Byte(AText[I]);
    if (B < Ord('0')) or (B > Ord('9')) then
      Exit(False);
    V := V * 10 + (B - Ord('0'));
  end;
  if (V < 1) or (V > AMax) then
    Exit(False);
  ACount := Int(V);
  Result := True;
end;

function ScramEscapeName(const AName: string): string;
var
  I, B: Int;
begin
  Result := '';
  for I := 0 to Length(AName) - 1 do
  begin
    B := Byte(AName[I]);
    if B = ChComma then
      Result := Result + '=2C'
    else if B = ChEquals then
      Result := Result + '=3D'
    else
      Result := Result + Copy(AName, I, 1);
  end;
end;

function ScramUnescapeName(const AName: string; out AResult: string): Boolean;
var
  I, B: Int;
  Esc: string;
begin
  AResult := '';
  I := 0;
  while I < Length(AName) do
  begin
    B := Byte(AName[I]);
    if B = ChComma then
      Exit(False);
    if B = ChEquals then
    begin
      Esc := Copy(AName, I, 3);
      if Esc = '=2C' then
        AResult := AResult + ','
      else if Esc = '=3D' then
        AResult := AResult + '='
      else
      begin
        AResult := '';
        Exit(False);
      end;
      I := I + 3;
    end
    else
    begin
      AResult := AResult + Copy(AName, I, 1);
      I := I + 1;
    end;
  end;
  Result := True;
end;

{ The text after the second comma of a client-first-message: the
  client-first-message-bare. }
function AfterGs2Header(const AMsg: string; out AHeader, ABare: string): Boolean;
var
  I, Commas: Int;
begin
  AHeader := '';
  ABare := '';
  Commas := 0;
  for I := 0 to Length(AMsg) - 1 do
    if Byte(AMsg[I]) = ChComma then
    begin
      Commas := Commas + 1;
      if Commas = 2 then
      begin
        AHeader := Copy(AMsg, 0, I + 1);
        ABare := Copy(AMsg, I + 1, Length(AMsg) - I - 1);
        Exit(True);
      end;
    end;
  Result := False;
end;

{ ------------------------------------------------------------------ }
{ Key derivation and the PostgreSQL secret                            }
{ ------------------------------------------------------------------ }

function ScramNormalizePassword(const APassword: string): string;
var
  Prepared: string;
begin
  if SaslPrepPostgres(APassword, Prepared) then
    Result := Prepared
  else
    Result := OwnedCopy(APassword);
end;

function ScramSaltedPassword(AHash: THashDigestClass; const APassword,
  ASalt: string; AIterations: Int): string;
var
  Normalized: string;
begin
  Normalized := ScramNormalizePassword(APassword);
  try
    Result := Pbkdf2(AHash, Normalized, ASalt, AIterations, DigestSizeOf(AHash));
  finally
    WipeOwned(Normalized);
  end;
end;

{ ClientKey and ServerKey from the salted password. }
procedure DeriveKeys(AHash: THashDigestClass; const ASalted: string;
  out AClientKey, AServerKey: string);
begin
  AClientKey := Hmac(AHash, ASalted, 'Client Key');
  AServerKey := Hmac(AHash, ASalted, 'Server Key');
end;

destructor TScramVerifier.Destroy;
begin
  WipeOwned(StoredKey);
  WipeOwned(ServerKey);
  inherited Destroy();
end;

function ScramDeriveVerifier(AHash: THashDigestClass; const APassword,
  ASalt: string; AIterations: Int): TScramVerifier;
var
  Salted, ClientKey, ServerKey: string;
begin
  Salted := ScramSaltedPassword(AHash, APassword, ASalt, AIterations);
  try
    DeriveKeys(AHash, Salted, ClientKey, ServerKey);
    Result := TScramVerifier.Create();
    Result.Iterations := AIterations;
    Result.Salt := ASalt;
    Result.StoredKey := HashOf(AHash, ClientKey);
    Result.ServerKey := ServerKey;
    ServerKey := '';
  finally
    WipeOwned(Salted);
    WipeOwned(ClientKey);
  end;
end;

function ScramFormatPostgresSecret(AVerifier: TScramVerifier): string;
begin
  Result := 'SCRAM-SHA-256$' + IntToStr(AVerifier.Iterations) + ':' +
    Base64Encode(AVerifier.Salt) + '$' + Base64Encode(AVerifier.StoredKey) +
    ':' + Base64Encode(AVerifier.ServerKey);
end;

function ScramPostgresSecret(const APassword: string; AIterations: Int;
  ASaltLength: Int): string;
var
  V: TScramVerifier;
begin
  if ASaltLength < 1 then
    raise ECryptoError.Create(Format(
      'ScramPostgresSecret: the salt length must be at least 1, not %d',
      [ASaltLength]));
  V := ScramDeriveVerifier(TSha256Digest, APassword, RandomBytes(ASaltLength),
    AIterations);
  try
    Result := ScramFormatPostgresSecret(V);
  finally
    V.Free();
  end;
end;

function ScramParsePostgresSecret(const ASecret: string): TScramVerifier;
const
  Prefix = 'SCRAM-SHA-256$';
var
  Rest, IterText, SaltText, KeysText, StoredText, ServerText: string;
  Salt, StoredKey, ServerKey: string;
  P, Iterations: Int;
begin
  Result := nil;
  if not StartsStr(Prefix, ASecret) then
    Exit;
  Rest := Copy(ASecret, Length(Prefix), Length(ASecret) - Length(Prefix));
  { <iterations>:<salt>$<StoredKey>:<ServerKey> }
  P := Pos('$', Rest);
  if P < 0 then
    Exit;
  KeysText := Copy(Rest, P + 1, Length(Rest) - P - 1);
  Rest := Copy(Rest, 0, P);
  P := Pos(':', Rest);
  if P < 0 then
    Exit;
  IterText := Copy(Rest, 0, P);
  SaltText := Copy(Rest, P + 1, Length(Rest) - P - 1);
  P := Pos(':', KeysText);
  if P < 0 then
    Exit;
  StoredText := Copy(KeysText, 0, P);
  ServerText := Copy(KeysText, P + 1, Length(KeysText) - P - 1);
  if not ParseIterations(IterText, High(Int32), Iterations) then
    Exit;
  if not DecodeBase64Strict(SaltText, Salt) or (Length(Salt) = 0) then
    Exit;
  if not DecodeBase64Strict(StoredText, StoredKey) or (Length(StoredKey) <> 32) then
    Exit;
  if not DecodeBase64Strict(ServerText, ServerKey) or (Length(ServerKey) <> 32) then
  begin
    WipeOwned(StoredKey);
    Exit;
  end;
  Result := TScramVerifier.Create();
  Result.Iterations := Iterations;
  Result.Salt := Salt;
  Result.StoredKey := StoredKey;
  Result.ServerKey := ServerKey;
end;

{ ------------------------------------------------------------------ }
{ EScramError                                                         }
{ ------------------------------------------------------------------ }

constructor EScramError.CreateError(const AMessage, AServerError: string);
begin
  inherited Create(AMessage);
  ServerError := AServerError;
end;

{ ------------------------------------------------------------------ }
{ TScramClient                                                        }
{ ------------------------------------------------------------------ }

constructor TScramClient.Create(AHash: THashDigestClass; const AUser,
  APassword: string);
var
  Prepared: string;
begin
  inherited Create();
  FHash := AHash;
  { RFC 5802 section 5.1: the client SHOULD prepare the user name with
    SASLprep, and use it as it is when that fails. }
  if SaslPrep(AUser, Prepared) then
    FUser := Prepared
  else
    FUser := AUser;
  FPassword := ScramNormalizePassword(APassword);
  FBinding := scbNone;
  FMaxIterations := ScramDefaultMaxIterations;
  FState := StateInitial;
end;

destructor TScramClient.Destroy;
begin
  WipeOwned(FPassword);
  WipeOwned(FExpectedServerSignature);
  inherited Destroy();
end;

procedure TScramClient.SetChannelBinding(ABinding: TScramChannelBinding;
  const ABindingType: string; const ABindingData: string);
begin
  if FState <> StateInitial then
    Fail('SCRAM: channel binding must be chosen before the first message', '');
  if (ABinding = scbRequired) and
    ((ABindingType = '') or (ScramEscapeName(ABindingType) <> ABindingType)) then
    Fail('SCRAM: a channel binding needs a type name', '');
  FBinding := ABinding;
  FBindingType := ABindingType;
  FBindingData := ABindingData;
end;

function TScramClient.Gs2Header: string;
begin
  case FBinding of
    scbNotUsed: Result := 'y,,';
    scbRequired: Result := 'p=' + FBindingType + ',,';
  else
    Result := 'n,,';
  end;
end;

function TScramClient.ClientFirst: string;
begin
  if FState <> StateInitial then
    Fail('SCRAM: the client-first-message was already sent', '');
  if FClientNonce = '' then
    FClientNonce := NewNonce()
  else if not IsPrintableNonce(FClientNonce) then
    Fail('SCRAM: the client nonce must be printable ASCII without '',''', '');
  FFirstBare := 'n=' + ScramEscapeName(FUser) + ',r=' + FClientNonce;
  FState := StateFirstDone;
  Result := Gs2Header() + FFirstBare;
end;

function TScramClient.ClientFinal(const AServerFirst: string): string;
var
  Attrs: TList<String>;
  Name, I, Iterations: Int;
  Value, Nonce, Salt, WithoutProof, AuthMessage: string;
  Salted, ClientKey, ServerKey, StoredKey, ClientSignature, Proof: string;
begin
  if FState <> StateFirstDone then
    Fail('SCRAM: ClientFinal before ClientFirst, or twice', '');
  FState := StateFailed;
  Attrs := SplitChar(AServerFirst, ChComma);
  if Attrs.Count < 3 then
    Fail('SCRAM: malformed server-first-message', 'other-error');
  { [reserved-mext ","] nonce "," salt "," iteration-count ["," extensions] }
  if SplitAttr(Attrs[0], Name, Value) and (Name = Ord('m')) then
    Fail('SCRAM: the server requires an unsupported extension', 'extensions-not-supported');
  if not SplitAttr(Attrs[0], Name, Nonce) or (Name <> Ord('r')) then
    Fail('SCRAM: the server-first-message has no nonce', 'other-error');
  if not IsPrintableNonce(Nonce) or (Length(Nonce) <= Length(FClientNonce)) or
    (Copy(Nonce, 0, Length(FClientNonce)) <> FClientNonce) then
    Fail('SCRAM: the server nonce does not extend the client nonce', 'other-error');
  if not SplitAttr(Attrs[1], Name, Value) or (Name <> Ord('s')) or
    not DecodeBase64Strict(Value, Salt) or (Length(Salt) = 0) then
    Fail('SCRAM: the server-first-message has no valid salt', 'other-error');
  if not SplitAttr(Attrs[2], Name, Value) or (Name <> Ord('i')) then
    Fail('SCRAM: the server-first-message has no iteration count', 'other-error');
  if not ParseIterations(Value, FMaxIterations, Iterations) then
    Fail(Format('SCRAM: the iteration count %s is not in 1..%d',
      [Value, FMaxIterations]), 'other-error');
  for I := 3 to Attrs.Count - 1 do
    if not SplitAttr(Attrs[I], Name, Value) then
      Fail('SCRAM: malformed server-first-message', 'other-error');

  WithoutProof := 'c=' + Base64Encode(Gs2Header() + FBindingData) + ',r=' + Nonce;
  AuthMessage := FFirstBare + ',' + AServerFirst + ',' + WithoutProof;
  Salted := Pbkdf2(FHash, FPassword, Salt, Iterations, DigestSizeOf(FHash));
  try
    DeriveKeys(FHash, Salted, ClientKey, ServerKey);
    StoredKey := HashOf(FHash, ClientKey);
    ClientSignature := Hmac(FHash, StoredKey, AuthMessage);
    Proof := XorBytes(ClientKey, ClientSignature);
    FExpectedServerSignature := Hmac(FHash, ServerKey, AuthMessage);
    Result := WithoutProof + ',p=' + Base64Encode(Proof);
  finally
    WipeOwned(Salted);
    WipeOwned(ClientKey);
    WipeOwned(ServerKey);
    WipeOwned(StoredKey);
    WipeOwned(ClientSignature);
    WipeOwned(Proof);
    WipeOwned(FPassword);
  end;
  FState := StateFinalDone;
end;

procedure TScramClient.VerifyServerFinal(const AServerFinal: string);
var
  Attrs: TList<String>;
  Name: Int;
  Value, Signature: string;
begin
  if FState <> StateFinalDone then
    Fail('SCRAM: VerifyServerFinal before ClientFinal, or twice', '');
  FState := StateFailed;
  try
    Attrs := SplitChar(AServerFinal, ChComma);
    if not SplitAttr(Attrs[0], Name, Value) then
      Fail('SCRAM: malformed server-final-message', 'other-error');
    if Name = Ord('e') then
      Fail('SCRAM: the server refused the authentication: ' + Value, Value);
    if (Name <> Ord('v')) or not DecodeBase64Strict(Value, Signature) then
      Fail('SCRAM: malformed server-final-message', 'other-error');
    if not ConstantTimeEqual(Signature, FExpectedServerSignature) then
      Fail('SCRAM: the server signature does not match', 'other-error');
  finally
    WipeOwned(FExpectedServerSignature);
  end;
  FAuthenticated := True;
  FState := StateFinished;
end;

{ ------------------------------------------------------------------ }
{ TScramServer                                                        }
{ ------------------------------------------------------------------ }

constructor TScramServer.Create(AHash: THashDigestClass);
begin
  inherited Create();
  if AHash = nil then
    FHash := TSha256Digest
  else
    FHash := AHash;
  FState := StateInitial;
end;

destructor TScramServer.Destroy;
begin
  WipeOwned(FStoredKey);
  WipeOwned(FServerKey);
  inherited Destroy();
end;

procedure TScramServer.SetChannelBinding(const ABindingType, ABindingData: string);
begin
  if FState <> StateInitial then
    Fail('SCRAM: channel binding must be set before the client-first-message', '');
  FSupportsBinding := True;
  FBindingType := ABindingType;
  FBindingData := ABindingData;
end;

procedure TScramServer.HandleClientFirst(const AClientFirst: string);
var
  Header, Bare, Flag, AuthzText, Value: string;
  HeaderParts, Attrs: TList<String>;
  Name, I: Int;
begin
  if FState <> StateInitial then
    Fail('SCRAM: a client-first-message was already handled', 'other-error');
  FState := StateFailed;
  if not AfterGs2Header(AClientFirst, Header, Bare) then
    Fail('SCRAM: malformed client-first-message', 'other-error');

  { gs2-header = gs2-cbind-flag "," [ authzid ] "," }
  HeaderParts := SplitChar(Header, ChComma);
  Flag := HeaderParts[0];
  AuthzText := HeaderParts[1];
  if Flag = 'n' then
    FClientBinding := scbNone
  else if Flag = 'y' then
  begin
    { the client could bind but thinks we cannot: a downgrade if we can }
    if FSupportsBinding then
      Fail('SCRAM: the client did not use the channel binding the server offers',
        'server-does-support-channel-binding');
    FClientBinding := scbNotUsed;
  end
  else if StartsStr('p=', Flag) then
  begin
    FClientBinding := scbRequired;
    FClientBindingType := Copy(Flag, 2, Length(Flag) - 2);
    if not FSupportsBinding then
      Fail('SCRAM: the client requires channel binding', 'channel-binding-not-supported');
    if FClientBindingType <> FBindingType then
      Fail('SCRAM: unsupported channel binding type ' + FClientBindingType,
        'unsupported-channel-binding-type');
  end
  else
    Fail('SCRAM: malformed GS2 header', 'other-error');
  if AuthzText <> '' then
  begin
    if not StartsStr('a=', AuthzText) or not ScramUnescapeName(
      Copy(AuthzText, 2, Length(AuthzText) - 2), FAuthzid) then
      Fail('SCRAM: malformed authorisation identity', 'invalid-username-encoding');
  end;

  { client-first-message-bare = [reserved-mext ","] username "," nonce
    ["," extensions] }
  Attrs := SplitChar(Bare, ChComma);
  if (Attrs.Count >= 1) and SplitAttr(Attrs[0], Name, Value) and
    (Name = Ord('m')) then
    Fail('SCRAM: unsupported mandatory extension', 'extensions-not-supported');
  if Attrs.Count < 2 then
    Fail('SCRAM: malformed client-first-message', 'other-error');
  { PostgreSQL clients send "n=", an empty name }
  if not StartsStr('n=', Attrs[0]) or
    not ScramUnescapeName(Copy(Attrs[0], 2, Length(Attrs[0]) - 2), FUsername) then
    Fail('SCRAM: malformed user name', 'invalid-username-encoding');
  if not SplitAttr(Attrs[1], Name, Value) or (Name <> Ord('r')) or
    not IsPrintableNonce(Value) then
    Fail('SCRAM: the client-first-message has no valid nonce', 'other-error');
  FClientNonce := Value;
  for I := 2 to Attrs.Count - 1 do
    if not SplitAttr(Attrs[I], Name, Value) then
      Fail('SCRAM: malformed client-first-message', 'other-error');
  FGs2Header := Header;
  FFirstBare := Bare;
  FState := StateFirstDone;
end;

function TScramServer.ServerFirst(AVerifier: TScramVerifier): string;
begin
  if FState <> StateFirstDone then
    Fail('SCRAM: ServerFirst before HandleClientFirst, or twice', 'other-error');
  if AVerifier = nil then
    Fail('SCRAM: no verifier for the user', 'unknown-user');
  if (Length(AVerifier.StoredKey) <> DigestSizeOf(FHash)) or
    (Length(AVerifier.ServerKey) <> DigestSizeOf(FHash)) or
    (AVerifier.Iterations < 1) or (Length(AVerifier.Salt) = 0) then
    Fail('SCRAM: the verifier does not fit the hash algorithm', 'other-error');
  if FServerNonce = '' then
    FServerNonce := NewNonce()
  else if not IsPrintableNonce(FServerNonce) then
    Fail('SCRAM: the server nonce must be printable ASCII without '',''', 'other-error');
  FIterations := AVerifier.Iterations;
  FSalt := AVerifier.Salt;
  FStoredKey := OwnedCopy(AVerifier.StoredKey);
  FServerKey := OwnedCopy(AVerifier.ServerKey);
  FServerFirst := 'r=' + FClientNonce + FServerNonce + ',s=' +
    Base64Encode(FSalt) + ',i=' + IntToStr(FIterations);
  FState := StateFinalDone;
  Result := FServerFirst;
end;

function TScramServer.HandleClientFinal(const AClientFinal: string;
  out AServerFinal: string): Boolean;
var
  Attrs: TList<String>;
  Name, I, ProofAt: Int;
  Value, Binding, ExpectedBinding, Proof, WithoutProof, AuthMessage: string;
  ClientSignature, ClientKey, StoredKey, Expected: string;

  function Refuse(const AError: string): Boolean;
  begin
    AServerFinal := 'e=' + AError;
    Result := False;
  end;

begin
  AServerFinal := '';
  if FState <> StateFinalDone then
    Fail('SCRAM: HandleClientFinal before ServerFirst, or twice', 'other-error');
  FState := StateFailed;
  { channel-binding "," nonce ["," extensions] "," proof }
  Attrs := SplitChar(AClientFinal, ChComma);
  if Attrs.Count < 3 then
    Exit(Refuse('other-error'));
  if not SplitAttr(Attrs[0], Name, Value) or (Name <> Ord('c')) or
    not DecodeBase64Strict(Value, Binding) then
    Exit(Refuse('other-error'));
  { c= is the GS2 header, followed for 'p=' by the channel's binding data }
  if FClientBinding = scbRequired then
    ExpectedBinding := FGs2Header + FBindingData
  else
    ExpectedBinding := FGs2Header;
  if Binding <> ExpectedBinding then
    Exit(Refuse('channel-bindings-dont-match'));
  if not SplitAttr(Attrs[1], Name, Value) or (Name <> Ord('r')) or
    (Value <> FClientNonce + FServerNonce) then
    Exit(Refuse('other-error'));
  for I := 2 to Attrs.Count - 2 do
    if not SplitAttr(Attrs[I], Name, Value) then
      Exit(Refuse('other-error'));
  if not SplitAttr(Attrs[Attrs.Count - 1], Name, Value) or (Name <> Ord('p')) or
    not DecodeBase64Strict(Value, Proof) then
    Exit(Refuse('other-error'));
  if Length(Proof) <> Length(FStoredKey) then
    Exit(Refuse('invalid-proof'));

  ProofAt := Length(AClientFinal) - Length(Attrs[Attrs.Count - 1]) - 1;
  WithoutProof := Copy(AClientFinal, 0, ProofAt);
  AuthMessage := FFirstBare + ',' + FServerFirst + ',' + WithoutProof;
  ClientSignature := Hmac(FHash, FStoredKey, AuthMessage);
  try
    ClientKey := XorBytes(Proof, ClientSignature);
    StoredKey := HashOf(FHash, ClientKey);
    if not ConstantTimeEqual(StoredKey, FStoredKey) then
      Exit(Refuse('invalid-proof'));
    Expected := Hmac(FHash, FServerKey, AuthMessage);
    AServerFinal := 'v=' + Base64Encode(Expected);
    FAuthenticated := True;
    FState := StateFinished;
    Result := True;
  finally
    WipeOwned(ClientSignature);
    WipeOwned(ClientKey);
    WipeOwned(StoredKey);
    WipeOwned(Expected);
    WipeOwned(Proof);
  end;
end;

end.
