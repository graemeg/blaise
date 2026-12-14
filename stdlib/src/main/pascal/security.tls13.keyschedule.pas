{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Security.Tls13.KeySchedule - the two functions TLS 1.3 builds its key
  schedule from (RFC 8446 section 7.1), over HKDF (Security.Kdf):

    HKDF-Expand-Label(Secret, Label, Context, Length) =
      HKDF-Expand(Secret, HkdfLabel, Length), where the HkdfLabel
      structure is, in order:
          uint16 length = Length;
          opaque label<7..255> = "tls13 " + Label;
          opaque context<0..255> = Context;

    Derive-Secret(Secret, Label, Messages) =
      HKDF-Expand-Label(Secret, Label, Transcript-Hash(Messages), Hash.length)

  With HkdfExtract these give every secret of the schedule:

    Early := HkdfExtract(TSha256Digest, Zeros, Zeros);
    Hs := HkdfExtract(TSha256Digest,
      Tls13DeriveSecret(TSha256Digest, Early, 'derived', Sha256('')), Ecdhe);
    Shs := Tls13DeriveSecret(TSha256Digest, Hs, 's hs traffic', TranscriptHash);
    Key := Tls13HkdfExpandLabel(TSha256Digest, Shs, 'key', '', 16);

  The hash is the cipher suite's: TSha256Digest for TLS_AES_128_GCM_SHA256
  and TLS_CHACHA20_POLY1305_SHA256, TSha384Digest for
  TLS_AES_256_GCM_SHA384.  Labels are given without the "tls13 " prefix,
  which these routines add.  Secrets and outputs are strings of raw bytes;
  the HkdfLabel built here holds no secret, and the returned keys are the
  caller's to wipe.

  These live apart from Security.Kdf because they are TLS 1.3's, not
  general-purpose: the "tls13 " prefix and the HkdfLabel layout are fixed by
  RFC 8446, while Security.Kdf holds only the protocol-neutral RFC 5869 and
  RFC 8018 constructions. }

unit Security.Tls13.KeySchedule;

interface

uses
  Security.Crypto;

{ HKDF-Expand-Label (RFC 8446 section 7.1): ALength bytes expanded from
  ASecret with the label "tls13 " + ALabel and the context AContext (raw
  bytes, may be empty).  Raises ECryptoError when "tls13 " + ALabel is
  longer than 255 bytes, AContext longer than 255 bytes, or ALength outside
  0..65535 (or above 255 * HashLen, HKDF's own limit). }
function Tls13HkdfExpandLabel(AHash: THashDigestClass;
  const ASecret, ALabel, AContext: string; ALength: Int): string;

{ Derive-Secret (RFC 8446 section 7.1), given the transcript hash
  Transcript-Hash(Messages) rather than the messages, so a caller can keep
  one running digest of the handshake: HKDF-Expand-Label(ASecret, ALabel,
  ATranscriptHash, HashLen). }
function Tls13DeriveSecret(AHash: THashDigestClass;
  const ASecret, ALabel, ATranscriptHash: string): string;

implementation

uses
  SysUtils, Security.Kdf;

const
  { "tls13 ": six bytes, the trailing space included }
  TLS13_PREFIX = 'tls13 ';

function Tls13HkdfExpandLabel(AHash: THashDigestClass;
  const ASecret, ALabel, AContext: string; ALength: Int): string;
var
  Info: string;
  LabelLen, P, I: Int;
begin
  LabelLen := Length(TLS13_PREFIX) + Length(ALabel);
  if LabelLen > 255 then
    raise ECryptoError.Create(Format(
      'Tls13HkdfExpandLabel: "tls13 " + the label is %d bytes, more than 255',
      [LabelLen]));
  if Length(AContext) > 255 then
    raise ECryptoError.Create(Format(
      'Tls13HkdfExpandLabel: the context is %d bytes, more than 255',
      [Length(AContext)]));
  if (ALength < 0) or (ALength > 65535) then
    raise ECryptoError.Create(Format(
      'Tls13HkdfExpandLabel: the length must be in 0..65535, not %d', [ALength]));
  SetLength(Info, 2 + 1 + LabelLen + 1 + Length(AContext));
  Info[0] := Byte((ALength shr 8) and $FF);
  Info[1] := Byte(ALength and $FF);
  Info[2] := Byte(LabelLen);
  P := 3;
  for I := 0 to Length(TLS13_PREFIX) - 1 do
  begin
    Info[P] := Byte(TLS13_PREFIX[I]);
    P := P + 1;
  end;
  for I := 0 to Length(ALabel) - 1 do
  begin
    Info[P] := Byte(ALabel[I]);
    P := P + 1;
  end;
  Info[P] := Byte(Length(AContext));
  P := P + 1;
  for I := 0 to Length(AContext) - 1 do
  begin
    Info[P] := Byte(AContext[I]);
    P := P + 1;
  end;
  Result := HkdfExpand(AHash, ASecret, Info, ALength);
end;

function Tls13DeriveSecret(AHash: THashDigestClass;
  const ASecret, ALabel, ATranscriptHash: string): string;
var
  D: THashDigest;
  HLen: Int;
begin
  D := AHash.Create();
  HLen := D.DigestSize();
  D.Free();
  Result := Tls13HkdfExpandLabel(AHash, ASecret, ALabel, ATranscriptHash, HLen);
end;

end.
