{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Security.X509.Verify - certificate path validation for a TLS client: RFC
  5280 section 6 profiled for server authentication, and hostname
  verification (RFC 6125, RFC 9110 4.3.4).

    V := TChainVerifier.Create(LoadSystemTrustStore(), MyVerifier);
    R := V.Verify(Leaf, ServerSentIntermediates, 'www.example.com');
    if R <> vrOk then
      raise Exception.Create(VerifyResultName(R) + ': ' + V.ErrorText);

  Signatures are not checked here: every signature on the path goes
  through a TSignatureVerifier, a port the caller supplies, so the
  validator does not depend on any particular RSA, ECDSA or Ed25519
  implementation.  A verifier gets the parsed signature algorithm, the
  issuer's SubjectPublicKeyInfo (its DER bytes and the parsed key), the
  signed bytes (the child's tbsCertificate) and the signature, and answers
  valid, invalid, or unsupported.

  Path building.  The server's order is a hint only.  From the leaf, the
  validator looks for issuers whose subject equals the current
  certificate's issuer byte for byte, trust anchors first and then the
  certificates the server sent, preferring candidates whose
  subjectKeyIdentifier matches the authorityKeyIdentifier.  It backtracks
  depth-first, so extra, duplicated and out-of-order certificates are
  harmless, a cross-signed intermediate is found, and the first path that
  passes every check wins.  The search is bounded: at most
  MaxIntermediates certificates between leaf and anchor, at most
  MaxSignatureChecks signature checks, no certificate twice on a path.

  Checks on a complete path, leaf to anchor (each failing closed with its
  own result code):

    * every certificate valid at the verification time, anchor included
      (vrExpired, vrNotYetValid); the time is UTC Unix seconds, the system
      clock unless SetTime pinned one;
    * every signature verified (vrBadSignature); SHA-1 and unknown
      algorithms refused (vrUnsupportedSignatureAlgorithm); RSA keys under
      MinRsaBits refused (vrWeakKey);
    * no critical extension the parser does not process, except on the
      anchor (vrUnhandledCriticalExtension);
    * each intermediate a version 3 CA with basicConstraints cA TRUE, the
      anchor not cA FALSE (vrNotCA), pathLenConstraint honoured, counting
      non-self-issued intermediates below (vrPathLength);
    * keyCertSign in any CA's keyUsage, digitalSignature in the leaf's
      (vrKeyUsage); TLS 1.3 always signs, so keyEncipherment alone is not
      enough;
    * extKeyUsage, where present on any certificate of the path, holding
      serverAuth or anyExtendedKeyUsage (vrExtKeyUsage);
    * nameConstraints on any CA applied to the certificates below it
      (vrNameConstraints): dNSName and iPAddress subtrees against the
      subjectAltName entries, directoryName subtrees against the subject;
      a constraint of another form (rfc822Name, URI, ...) fails a
      certificate that has a name of that form, which this validator
      cannot evaluate;
    * the host name (vrHostnameMismatch, vrInvalidHostname); an empty one
      is vrInvalidHostname, never a reason to skip the check, unless the
      caller turns the check off with VerifyHostname := False.

  Hostname matching.  An IP address (IPv4 dotted quad, or IPv6, brackets
  allowed) matches only an iPAddress entry, octet for octet.  Anything else
  is a DNS name: ASCII only (an internationalised name must be given as
  its A-labels; a U-label is vrInvalidHostname, as no IDNA conversion is
  done), compared case-insensitively against dNSName entries, one trailing
  dot ignored.  The common name is never consulted.  A wildcard is honoured
  only as the whole left-most label of a pattern with at least two labels
  after it ('*.example.com' matches 'www.example.com', not
  'example.com', 'a.b.example.com' or anything under '*.com'); a partial
  label wildcard such as 'w*.example.com' matches nothing (RFC 6125
  6.4.3, RFC 9110 4.3.4).

  Not covered: certificate policies (a critical certificatePolicies is
  accepted, as initial-any-policy and no explicit-policy requirement
  makes it irrelevant; policyConstraints, policyMappings and
  inhibitAnyPolicy are unknown critical extensions), revocation (CRL,
  OCSP), and name comparison beyond byte equality (RFC 5280 7.1). }

unit Security.X509.Verify;

interface

uses
  SysUtils, Generics.Collections, Security.X509, Security.X509.Trust;

type
  TSignatureCheck = (scValid, scInvalid, scUnsupported);

  { The port every signature check goes through. }
  TSignatureVerifier = class
  public
    { Whether ASignature is AKey's signature over ASignedData under
      AAlgorithm.  scUnsupported for an algorithm or key the verifier
      does not implement, or a key that does not fit the algorithm. }
    function Verify(const AAlgorithm: TSignatureAlgorithmId; AKey: TPublicKeyInfo;
      const ASignedData, ASignature: string): TSignatureCheck; virtual; abstract;
  end;

  TVerifyResult = (vrOk, vrUntrustedRoot, vrExpired, vrNotYetValid,
    vrBadSignature, vrUnsupportedSignatureAlgorithm, vrWeakKey, vrNotCA,
    vrPathLength, vrKeyUsage, vrExtKeyUsage, vrUnhandledCriticalExtension,
    vrNameConstraints, vrHostnameMismatch, vrInvalidHostname, vrChainTooLong,
    vrMalformed);

  TChainVerifier = class
  private
    FTrust: TTrustStore;
    FVerifier: TSignatureVerifier;
    FTime: Int64;
    FFixedTime: Boolean;
    FNow: Int64;
    FChain: TList<TCertificate>;
    FResult: TVerifyResult;
    FErrorText: string;
    FChecks: Int;
    FAborted: Boolean;
    FIntermediates: TList<TCertificate>;
    procedure Note(ACode: TVerifyResult; const AText: string);
    function CheckEdge(AChild, AIssuer: TCertificate): Boolean;
    function CheckPath(APath: TList<TCertificate>): Boolean;
    function Build(APath: TList<TCertificate>): Boolean;
    function OnPath(APath: TList<TCertificate>; ACert: TCertificate): Boolean;
    function Ordered(AChild: TCertificate; ACandidates: TList<TCertificate>): TList<TCertificate>;
  public
    { Most certificates allowed between the leaf and the anchor. }
    MaxIntermediates: Int;
    { Most signature checks one Verify may make. }
    MaxSignatureChecks: Int;
    { Smallest RSA modulus accepted on the path, in bits. }
    MinRsaBits: Int;
    { Check the host name against the leaf (default True).  An empty host
      name is then vrInvalidHostname, so forgetting to pass one cannot
      accept any valid certificate for any site; set this False only to
      validate a chain whose name is checked some other way. }
    VerifyHostname: Boolean;
    { Require serverAuth where extKeyUsage is present (default True). }
    RequireServerAuth: Boolean;

    constructor Create(ATrust: TTrustStore; AVerifier: TSignatureVerifier);
    { Validate at AUnixSeconds (UTC) instead of the system clock. }
    procedure SetTime(AUnixSeconds: Int64);
    procedure UseSystemClock;
    { Validates ALeaf with the certificates the peer sent (any order,
      extras allowed; nil for none) against the trust store, and AHostName
      against the leaf unless VerifyHostname is False. }
    function Verify(ALeaf: TCertificate; AIntermediates: TList<TCertificate>;
      const AHostName: string): TVerifyResult;
    { The same with the peer's list as sent, leaf first. }
    function VerifyChain(APeerChain: TList<TCertificate>; const AHostName: string): TVerifyResult;
    { After vrOk: the validated path, leaf first, anchor last. }
    property Chain: TList<TCertificate> read FChain;
    property LastResult: TVerifyResult read FResult;
    { What failed, and on which certificate. }
    property ErrorText: string read FErrorText;
  end;

{ The design's one-call form: APeerChain leaf first, ANow Unix seconds. }
function ValidateChain(APeerChain: TList<TCertificate>; const AHostName: string;
  ATrust: TTrustStore; AVerifier: TSignatureVerifier; ANow: Int64): TVerifyResult;

function VerifyResultName(AResult: TVerifyResult): string;

{ vrOk, vrHostnameMismatch or vrInvalidHostname for AHost against ACert's
  subjectAltName. }
function CheckHostname(ACert: TCertificate; const AHost: string): TVerifyResult;

{ Whether a dNSName pattern matches a host; both are compared ASCII
  case-insensitively. }
function MatchDnsName(const APattern, AHost: string): Boolean;

{ The 4 or 16 octets of an IPv4 or IPv6 literal (brackets allowed). }
function ParseIpAddress(const AText: string; out AOctets: string): Boolean;

implementation

uses
  DateUtils;

function VerifyResultName(AResult: TVerifyResult): string;
begin
  case AResult of
    vrOk: Result := 'ok';
    vrUntrustedRoot: Result := 'no path to a trusted root';
    vrExpired: Result := 'certificate expired';
    vrNotYetValid: Result := 'certificate not yet valid';
    vrBadSignature: Result := 'bad signature';
    vrUnsupportedSignatureAlgorithm: Result := 'unsupported signature algorithm';
    vrWeakKey: Result := 'key too weak';
    vrNotCA: Result := 'issuer is not a CA';
    vrPathLength: Result := 'path length constraint exceeded';
    vrKeyUsage: Result := 'key usage does not allow this use';
    vrExtKeyUsage: Result := 'extended key usage does not allow server authentication';
    vrUnhandledCriticalExtension: Result := 'unhandled critical extension';
    vrNameConstraints: Result := 'name constraints violated';
    vrHostnameMismatch: Result := 'host name does not match the certificate';
    vrInvalidHostname: Result := 'invalid host name';
    vrChainTooLong: Result := 'chain too long or too complex';
    vrMalformed: Result := 'malformed certificate';
  else
    Result := 'unknown';
  end;
end;

{ --- names ---------------------------------------------------------- }

function LowerAscii(const S: string): string;
var
  I, C: Int;
begin
  Result := S;
  for I := 0 to Length(Result) - 1 do
  begin
    C := Byte(Result[I]);
    if (C >= Ord('A')) and (C <= Ord('Z')) then
      Result[I] := Chr(C + 32);
  end;
end;

function StripTrailingDot(const S: string): string;
begin
  if (Length(S) > 0) and (S[Length(S) - 1] = '.') then
    Result := Copy(S, 0, Length(S) - 1)
  else
    Result := S;
end;

function EndsWith(const S, ASuffix: string): Boolean;
begin
  Result := (Length(S) >= Length(ASuffix)) and
    (Copy(S, Length(S) - Length(ASuffix), Length(ASuffix)) = ASuffix);
end;

function CountByte(const S: string; B: Int): Int;
var
  I: Int;
begin
  Result := 0;
  for I := 0 to Length(S) - 1 do
    if Byte(S[I]) = B then
      Result := Result + 1;
end;

function MatchDnsName(const APattern, AHost: string): Boolean;
var
  P, H, Rest: string;
  Dot: Int;
begin
  P := StripTrailingDot(LowerAscii(APattern));
  H := StripTrailingDot(LowerAscii(AHost));
  if (P = '') or (H = '') then
    Exit(False);
  if CountByte(P, Ord('*')) = 0 then
    Exit(P = H);
  { only '*.' + at least two labels, the '*' the whole left-most label }
  if (Length(P) < 2) or (P[0] <> '*') or (P[1] <> '.') then
    Exit(False);
  Rest := Copy(P, 2, Length(P) - 2);
  if (CountByte(Rest, Ord('*')) <> 0) or (CountByte(Rest, Ord('.')) < 1) then
    Exit(False);
  if (Length(Rest) = 0) or (Rest[0] = '.') or (Rest[Length(Rest) - 1] = '.') then
    Exit(False);
  Dot := Pos('.', H);
  if Dot <= 0 then
    Exit(False);
  Result := Copy(H, Dot + 1, Length(H) - Dot - 1) = Rest;
end;

function ParseIpv4(const S: string; out AOctets: string): Boolean;
var
  Parts, I, V, Digits, C: Int;
begin
  Result := False;
  AOctets := '';
  Parts := 0;
  V := 0;
  Digits := 0;
  for I := 0 to Length(S) do
  begin
    if I = Length(S) then
      C := Ord('.')
    else
      C := Byte(S[I]);
    if C = Ord('.') then
    begin
      if (Digits = 0) or (Parts = 4) then
        Exit(False);
      AOctets := AOctets + Chr(V);
      Parts := Parts + 1;
      V := 0;
      Digits := 0;
    end
    else if (C >= Ord('0')) and (C <= Ord('9')) then
    begin
      { no leading zeros: '010' is octal to some resolvers }
      if (Digits = 1) and (V = 0) then
        Exit(False);
      V := V * 10 + (C - Ord('0'));
      Digits := Digits + 1;
      if V > 255 then
        Exit(False);
    end
    else
      Exit(False);
  end;
  Result := Parts = 4;
end;

function HexVal(C: Int): Int;
begin
  if (C >= Ord('0')) and (C <= Ord('9')) then
    Result := C - Ord('0')
  else if (C >= Ord('a')) and (C <= Ord('f')) then
    Result := C - Ord('a') + 10
  else if (C >= Ord('A')) and (C <= Ord('F')) then
    Result := C - Ord('A') + 10
  else
    Result := -1;
end;

function ParseIpv6(const S: string; out AOctets: string): Boolean;
var
  Head, Tail: string;
  I, N, V, Digits, Gap, Groups, C, LastColon: Int;
  V4: string;
  InTail: Boolean;
begin
  Result := False;
  AOctets := '';
  N := Length(S);
  if N < 2 then
    Exit(False);
  Head := '';
  Tail := '';
  InTail := False;
  Gap := 0;
  Groups := 0;
  I := 0;
  { a leading '::' }
  if (S[0] = ':') then
  begin
    if S[1] <> ':' then
      Exit(False);
    InTail := True;
    Gap := 1;
    I := 2;
  end;
  while I < N do
  begin
    { an embedded IPv4 address ends the text }
    LastColon := I;
    V := 0;
    Digits := 0;
    while (I < N) and (HexVal(Byte(S[I])) >= 0) do
    begin
      V := V * 16 + HexVal(Byte(S[I]));
      Digits := Digits + 1;
      I := I + 1;
      if Digits > 4 then
        Exit(False);
    end;
    if (I < N) and (S[I] = '.') then
    begin
      if not ParseIpv4(Copy(S, LastColon, N - LastColon), V4) then
        Exit(False);
      if InTail then
        Tail := Tail + V4
      else
        Head := Head + V4;
      Groups := Groups + 2;
      I := N;
      Break;
    end;
    if Digits = 0 then
      Exit(False);
    if InTail then
      Tail := Tail + Chr(V shr 8) + Chr(V and $FF)
    else
      Head := Head + Chr(V shr 8) + Chr(V and $FF);
    Groups := Groups + 1;
    if I = N then
      Break;
    if S[I] <> ':' then
      Exit(False);
    I := I + 1;
    if (I < N) and (S[I] = ':') then
    begin
      if Gap > 0 then
        Exit(False);
      Gap := 1;
      InTail := True;
      I := I + 1;
      if I = N then
        Break;
    end
    else if I = N then
      Exit(False);
  end;
  if Gap > 0 then
  begin
    if Groups > 7 then
      Exit(False);
    AOctets := Head;
    for C := 1 to (8 - Groups) * 2 do
      AOctets := AOctets + Chr(0);
    AOctets := AOctets + Tail;
  end
  else
  begin
    if Groups <> 8 then
      Exit(False);
    AOctets := Head;
  end;
  Result := Length(AOctets) = 16;
end;

function ParseIpAddress(const AText: string; out AOctets: string): Boolean;
var
  S: string;
begin
  S := AText;
  if (Length(S) >= 2) and (S[0] = '[') and (S[Length(S) - 1] = ']') then
    S := Copy(S, 1, Length(S) - 2);
  if Pos(':', S) >= 0 then
    Result := ParseIpv6(S, AOctets)
  else
    Result := ParseIpv4(S, AOctets);
end;

{ A host name of LDH labels (and '_'), ASCII only. }
function IsValidDnsHost(const H: string): Boolean;
var
  I, C, LabelLen: Int;
begin
  Result := False;
  if (Length(H) = 0) or (Length(H) > 253) then
    Exit(False);
  LabelLen := 0;
  for I := 0 to Length(H) - 1 do
  begin
    C := Byte(H[I]);
    if C = Ord('.') then
    begin
      if LabelLen = 0 then
        Exit(False);
      LabelLen := 0;
    end
    else if ((C >= Ord('a')) and (C <= Ord('z'))) or ((C >= Ord('0')) and (C <= Ord('9'))) or
       (C = Ord('-')) or (C = Ord('_')) then
    begin
      LabelLen := LabelLen + 1;
      if LabelLen > 63 then
        Exit(False);
    end
    else
      Exit(False);
  end;
  Result := LabelLen > 0;
end;

function CheckHostname(ACert: TCertificate; const AHost: string): TVerifyResult;
var
  Ip, H: string;
  I: Int;
begin
  if ParseIpAddress(AHost, Ip) then
  begin
    for I := 0 to ACert.IpAddresses.Count - 1 do
      if ACert.IpAddresses[I] = Ip then
        Exit(vrOk);
    Exit(vrHostnameMismatch);
  end;
  H := StripTrailingDot(LowerAscii(AHost));
  if not IsValidDnsHost(H) then
    Exit(vrInvalidHostname);
  for I := 0 to ACert.DnsNames.Count - 1 do
    if MatchDnsName(ACert.DnsNames[I], H) then
      Exit(vrOk);
  Result := vrHostnameMismatch;
end;

{ --- name constraints ----------------------------------------------- }

function DnsInSubtree(const AName, ABase: string): Boolean;
var
  N, B: string;
begin
  N := StripTrailingDot(LowerAscii(AName));
  B := LowerAscii(ABase);
  if B = '' then
    Exit(True);
  if B[0] = '.' then
    Exit((Length(N) > Length(B)) and EndsWith(N, B));
  Result := (N = B) or EndsWith(N, '.' + B);
end;

function IpInSubtree(const AIp, ABase: string): Boolean;
var
  I, N: Int;
begin
  N := Length(AIp);
  if Length(ABase) <> 2 * N then
    Exit(False);
  for I := 0 to N - 1 do
    if (Byte(AIp[I]) and Byte(ABase[N + I])) <> (Byte(ABase[I]) and Byte(ABase[N + I])) then
      Exit(False);
  Result := True;
end;

{ ABase's attributes are a prefix of ASubject's, RDN for RDN. }
function DnInSubtree(ASubject: TDistinguishedName; const ABaseDer: string): Boolean;
var
  Base: TDistinguishedName;
  I: Int;
  A, B: TNameAttribute;
begin
  Base := ParseName(ABaseDer);
  if Base.Attributes.Count > ASubject.Attributes.Count then
    Exit(False);
  for I := 0 to Base.Attributes.Count - 1 do
  begin
    A := Base.Attributes[I];
    B := ASubject.Attributes[I];
    if (A.Oid <> B.Oid) or (A.Value <> B.Value) or (A.RdnIndex <> B.RdnIndex) then
      Exit(False);
  end;
  if (Base.Attributes.Count > 0) and (Base.Attributes.Count < ASubject.Attributes.Count) and
     (ASubject.Attributes[Base.Attributes.Count].RdnIndex =
      Base.Attributes[Base.Attributes.Count - 1].RdnIndex) then
    Exit(False);
  Result := True;
end;

function SubtreeMatches(const ABase: TGeneralName; const AName: TGeneralName;
  ASubject: TDistinguishedName): Boolean;
begin
  case ABase.Kind of
    gnDnsName: Result := DnsInSubtree(AName.Value, ABase.Value);
    gnIpAddress: Result := IpInSubtree(AName.Value, ABase.Value);
    gnDirectoryName: Result := DnInSubtree(ASubject, ABase.Value);
  else
    Result := False;
  end;
end;

{ '' when ACert's names satisfy ACa's constraints, else why not. }
function NameConstraintViolation(ACa, ACert: TCertificate): string;
var
  Names: TList<TGeneralName>;
  I, J: Int;
  N: TGeneralName;
  HasPermittedOfKind, Matched: Boolean;
begin
  Result := '';
  Names := TList<TGeneralName>.Create();
  for I := 0 to ACert.SubjectAltNames.Count - 1 do
    Names.Add(ACert.SubjectAltNames[I]);
  if not ACert.Subject.IsEmpty() then
  begin
    N.Kind := gnDirectoryName;
    N.Value := ACert.Subject.Der;
    Names.Add(N);
  end;
  for I := 0 to Names.Count - 1 do
  begin
    N := Names[I];
    { a form this validator cannot evaluate, constrained by the CA }
    if not (N.Kind in [gnDnsName, gnIpAddress, gnDirectoryName]) then
    begin
      for J := 0 to ACa.PermittedSubtrees.Count - 1 do
        if ACa.PermittedSubtrees[J].Kind = N.Kind then
          Exit('a name of a form whose constraints are not supported');
      for J := 0 to ACa.ExcludedSubtrees.Count - 1 do
        if ACa.ExcludedSubtrees[J].Kind = N.Kind then
          Exit('a name of a form whose constraints are not supported');
      Continue;
    end;
    for J := 0 to ACa.ExcludedSubtrees.Count - 1 do
      if (ACa.ExcludedSubtrees[J].Kind = N.Kind) and
         SubtreeMatches(ACa.ExcludedSubtrees[J], N, ACert.Subject) then
        Exit('name in an excluded subtree');
    HasPermittedOfKind := False;
    Matched := False;
    for J := 0 to ACa.PermittedSubtrees.Count - 1 do
      if ACa.PermittedSubtrees[J].Kind = N.Kind then
      begin
        HasPermittedOfKind := True;
        if SubtreeMatches(ACa.PermittedSubtrees[J], N, ACert.Subject) then
          Matched := True;
      end;
    if HasPermittedOfKind and not Matched then
      Exit('name outside the permitted subtrees');
  end;
end;

{ --- TChainVerifier -------------------------------------------------- }

constructor TChainVerifier.Create(ATrust: TTrustStore; AVerifier: TSignatureVerifier);
begin
  FTrust := ATrust;
  FVerifier := AVerifier;
  FChain := TList<TCertificate>.Create();
  MaxIntermediates := 8;
  MaxSignatureChecks := 100;
  MinRsaBits := 2048;
  RequireServerAuth := True;
  Self.VerifyHostname := True;
  FFixedTime := False;
end;

procedure TChainVerifier.SetTime(AUnixSeconds: Int64);
begin
  FTime := AUnixSeconds;
  FFixedTime := True;
end;

procedure TChainVerifier.UseSystemClock;
begin
  FFixedTime := False;
end;

function Describe(ACert: TCertificate): string;
begin
  Result := '"' + ACert.Subject.ToString() + '"';
end;

procedure TChainVerifier.Note(ACode: TVerifyResult; const AText: string);
begin
  { the first failure found on the most promising path is the one reported }
  if FResult = vrUntrustedRoot then
  begin
    FResult := ACode;
    FErrorText := AText;
  end;
end;

function TChainVerifier.CheckEdge(AChild, AIssuer: TCertificate): Boolean;
var
  Alg: TSignatureAlgorithmId;
  Check: TSignatureCheck;
  Key: TPublicKeyInfo;
begin
  Result := False;
  FChecks := FChecks + 1;
  if FChecks > MaxSignatureChecks then
  begin
    FAborted := True;
    Self.Note(vrChainTooLong, Format('more than %d signature checks', [MaxSignatureChecks]));
    Exit;
  end;
  Alg := AChild.SignatureAlgorithm;
  Key := AIssuer.PublicKey;
  if (Alg.Kind = saUnknown) or (Alg.Kind = saRsaPkcs1Sha1) then
  begin
    Self.Note(vrUnsupportedSignatureAlgorithm, Describe(AChild) + ' is signed with ' +
      SignatureAlgorithmName(Alg.Kind) + ' (' + Alg.Oid + ')');
    Exit;
  end;
  if (Alg.Kind = saRsaPss) and ((Alg.Hash = haSha1) or (Alg.PssMgfHash = haSha1)) then
  begin
    Self.Note(vrUnsupportedSignatureAlgorithm, Describe(AChild) + ' is signed with RSASSA-PSS over SHA-1');
    Exit;
  end;
  if ((Key.Algorithm = pkRsa) or (Key.Algorithm = pkRsaPss)) and (Key.KeySizeBits() < MinRsaBits) then
  begin
    Self.Note(vrWeakKey, Format('%s has a %d-bit RSA key', [Describe(AIssuer), Key.KeySizeBits()]));
    Exit;
  end;
  Check := FVerifier.Verify(Alg, Key, AChild.TbsDer, AChild.SignatureValue);
  case Check of
    scValid:
      Result := True;
    scInvalid:
      Self.Note(vrBadSignature, 'the signature on ' + Describe(AChild) +
        ' does not verify with the key of ' + Describe(AIssuer));
    scUnsupported:
      Self.Note(vrUnsupportedSignatureAlgorithm, 'no verifier for ' +
        SignatureAlgorithmName(Alg.Kind) + ' on ' + Describe(AChild));
  end;
end;

function TChainVerifier.OnPath(APath: TList<TCertificate>; ACert: TCertificate): Boolean;
var
  I: Int;
begin
  Result := False;
  for I := 0 to APath.Count - 1 do
    if (APath[I].RawDer = ACert.RawDer) or
       (APath[I].Subject.SameAs(ACert.Subject) and (APath[I].PublicKey.Der = ACert.PublicKey.Der)) then
      Exit(True);
end;

function TChainVerifier.Ordered(AChild: TCertificate; ACandidates: TList<TCertificate>): TList<TCertificate>;
var
  Unknown, Mismatch: TList<TCertificate>;
  I: Int;
  C: TCertificate;
begin
  Result := TList<TCertificate>.Create();
  Unknown := TList<TCertificate>.Create();
  Mismatch := TList<TCertificate>.Create();
  for I := 0 to ACandidates.Count - 1 do
  begin
    C := ACandidates[I];
    if (AChild.AuthorityKeyId = '') or (C.SubjectKeyId = '') then
      Unknown.Add(C)
    else if AChild.AuthorityKeyId = C.SubjectKeyId then
      Result.Add(C)
    else
      Mismatch.Add(C);
  end;
  for I := 0 to Unknown.Count - 1 do
    Result.Add(Unknown[I]);
  for I := 0 to Mismatch.Count - 1 do
    Result.Add(Mismatch[I]);
end;

function HasServerAuth(C: TCertificate): Boolean;
begin
  Result := C.HasExtKeyUsageOid(OID_KP_SERVER_AUTH) or
    C.HasExtKeyUsageOid(OID_ANY_EXTENDED_KEY_USAGE);
end;

function TChainVerifier.CheckPath(APath: TList<TCertificate>): Boolean;
var
  I, J, N, Below: Int;
  C: TCertificate;
  IsAnchor: Boolean;
  Why: string;
begin
  Result := False;
  N := APath.Count;
  for I := 0 to N - 1 do
  begin
    C := APath[I];
    IsAnchor := I = N - 1;
    if FNow < C.NotBefore then
    begin
      Self.Note(vrNotYetValid, Describe(C) + ' is not valid yet');
      Exit;
    end;
    if FNow > C.NotAfter then
    begin
      Self.Note(vrExpired, Describe(C) + ' has expired');
      Exit;
    end;
    if (not IsAnchor) and (C.UnhandledCriticalExtensions.Count > 0) then
    begin
      Self.Note(vrUnhandledCriticalExtension, Describe(C) + ' has critical extension ' +
        C.UnhandledCriticalExtensions[0]);
      Exit;
    end;
    if RequireServerAuth and C.HasExtKeyUsage and not HasServerAuth(C) then
    begin
      Self.Note(vrExtKeyUsage, Describe(C) + ' does not allow serverAuth');
      Exit;
    end;
    if I = 0 then
    begin
      { the end entity }
      if C.HasKeyUsage and not C.HasKeyUsageBit(KU_DIGITAL_SIGNATURE) then
      begin
        Self.Note(vrKeyUsage, Describe(C) + ' does not allow digitalSignature');
        Exit;
      end;
      if ((C.PublicKey.Algorithm = pkRsa) or (C.PublicKey.Algorithm = pkRsaPss)) and
         (C.PublicKey.KeySizeBits() < MinRsaBits) then
      begin
        Self.Note(vrWeakKey, Format('%s has a %d-bit RSA key', [Describe(C), C.PublicKey.KeySizeBits()]));
        Exit;
      end;
      Continue;
    end;
    { a CA: an intermediate or the anchor }
    if IsAnchor then
    begin
      if C.HasBasicConstraints and not C.IsCA then
      begin
        Self.Note(vrNotCA, Describe(C) + ' is a trust anchor marked cA FALSE');
        Exit;
      end;
    end
    else if (C.Version < 3) or not C.HasBasicConstraints or not C.IsCA then
    begin
      Self.Note(vrNotCA, Describe(C) + ' is not a CA (basicConstraints)');
      Exit;
    end;
    if C.HasKeyUsage and not C.HasKeyUsageBit(KU_KEY_CERT_SIGN) then
    begin
      Self.Note(vrKeyUsage, Describe(C) + ' does not allow keyCertSign');
      Exit;
    end;
    if C.PathLenConstraint >= 0 then
    begin
      Below := 0;
      for J := 1 to I - 1 do
        if not APath[J].IsSelfIssued() then
          Below := Below + 1;
      if Below > C.PathLenConstraint then
      begin
        Self.Note(vrPathLength, Format('%s allows %d intermediates below it, the path has %d',
          [Describe(C), C.PathLenConstraint, Below]));
        Exit;
      end;
    end;
    if C.HasNameConstraints then
      for J := 0 to I - 1 do
      begin
        if (J > 0) and APath[J].IsSelfIssued() then
          Continue;
        Why := NameConstraintViolation(C, APath[J]);
        if Why <> '' then
        begin
          Self.Note(vrNameConstraints, Describe(APath[J]) + ': ' + Why + ' of ' + Describe(C));
          Exit;
        end;
      end;
  end;
  Result := True;
end;

function TChainVerifier.Build(APath: TList<TCertificate>): Boolean;
var
  Current, Cand: TCertificate;
  Anchors, Inter, Sorted: TList<TCertificate>;
  I: Int;
begin
  Result := False;
  Current := APath[APath.Count - 1];
  Anchors := Self.Ordered(Current, FTrust.FindIssuers(Current));
  for I := 0 to Anchors.Count - 1 do
  begin
    if FAborted then
      Exit;
    Cand := Anchors[I];
    if Self.OnPath(APath, Cand) then
      Continue;
    if not Self.CheckEdge(Current, Cand) then
      Continue;
    APath.Add(Cand);
    if Self.CheckPath(APath) then
      Exit(True);
    APath.Delete(APath.Count - 1);
  end;
  if APath.Count - 1 >= MaxIntermediates then
  begin
    Self.Note(vrChainTooLong, Format('more than %d intermediates', [MaxIntermediates]));
    Exit;
  end;
  Inter := TList<TCertificate>.Create();
  for I := 0 to FIntermediates.Count - 1 do
    if FIntermediates[I].Subject.SameAs(Current.Issuer) then
      Inter.Add(FIntermediates[I]);
  Sorted := Self.Ordered(Current, Inter);
  for I := 0 to Sorted.Count - 1 do
  begin
    if FAborted then
      Exit;
    Cand := Sorted[I];
    if Self.OnPath(APath, Cand) or FTrust.Contains(Cand) then
      Continue;
    if not Self.CheckEdge(Current, Cand) then
      Continue;
    APath.Add(Cand);
    if Self.Build(APath) then
      Exit(True);
    APath.Delete(APath.Count - 1);
  end;
end;

function TChainVerifier.Verify(ALeaf: TCertificate; AIntermediates: TList<TCertificate>;
  const AHostName: string): TVerifyResult;
var
  Path: TList<TCertificate>;
  Found: Boolean;
  H: TVerifyResult;
  I: Int;
begin
  FChain := TList<TCertificate>.Create();
  FResult := vrUntrustedRoot;
  FErrorText := '';
  FChecks := 0;
  FAborted := False;
  if FFixedTime then
    FNow := FTime
  else
    FNow := InstantNow().ToUnixSeconds();
  FIntermediates := TList<TCertificate>.Create();
  if AIntermediates <> nil then
    for I := 0 to AIntermediates.Count - 1 do
      FIntermediates.Add(AIntermediates[I]);
  Path := TList<TCertificate>.Create();
  Path.Add(ALeaf);
  if FTrust.Contains(ALeaf) then
    Found := Self.CheckPath(Path)
  else
    Found := Self.Build(Path);
  if not Found then
  begin
    if FErrorText = '' then
      FErrorText := 'no issuer of ' + Describe(Path[Path.Count - 1]) +
        ' (issuer "' + Path[Path.Count - 1].Issuer.ToString() + '") leads to a trust anchor';
    Exit(FResult);
  end;
  if Self.VerifyHostname then
  begin
    H := CheckHostname(ALeaf, AHostName);
    if H <> vrOk then
    begin
      FResult := H;
      if H = vrInvalidHostname then
        FErrorText := '"' + AHostName + '" is not a valid ASCII host name or IP address'
      else
        FErrorText := '"' + AHostName + '" is not among the names of ' + Describe(ALeaf);
      Exit(H);
    end;
  end;
  FChain := Path;
  FResult := vrOk;
  Result := vrOk;
end;

function TChainVerifier.VerifyChain(APeerChain: TList<TCertificate>; const AHostName: string): TVerifyResult;
var
  Rest: TList<TCertificate>;
  I: Int;
begin
  if (APeerChain = nil) or (APeerChain.Count = 0) then
  begin
    FResult := vrMalformed;
    FErrorText := 'no certificates';
    Exit(vrMalformed);
  end;
  Rest := TList<TCertificate>.Create();
  for I := 1 to APeerChain.Count - 1 do
    Rest.Add(APeerChain[I]);
  Result := Self.Verify(APeerChain[0], Rest, AHostName);
end;

function ValidateChain(APeerChain: TList<TCertificate>; const AHostName: string;
  ATrust: TTrustStore; AVerifier: TSignatureVerifier; ANow: Int64): TVerifyResult;
var
  V: TChainVerifier;
begin
  V := TChainVerifier.Create(ATrust, AVerifier);
  V.SetTime(ANow);
  Result := V.VerifyChain(APeerChain, AHostName);
end;

end.
