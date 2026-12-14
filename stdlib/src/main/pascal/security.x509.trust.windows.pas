{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Security.X509.Trust.Windows - the system trust anchors of Windows: the
  certificates of the ROOT system store (the current user's view, which
  includes the local machine's roots), read through crypt32.dll:
  CertOpenSystemStoreW, CertEnumCertificatesInStore, CertCloseStore.
  crypt32 is loaded on first use (LoadLibraryA and GetProcAddress), as the
  RTL loads bcrypt, so a program that never asks does not import it.

  Windows can fetch a root it does not yet hold from Windows Update while
  it builds a chain itself; a store read this way holds only the roots
  already present.  A server whose root has never been used on the machine
  can therefore fail here and pass in a browser.

  On any other target LoadWindowsTrustStore raises ETrustStoreError. }

unit Security.X509.Trust.Windows;

interface

uses
  SysUtils, Security.X509.Trust;

{ The certificates of the system store AStoreName ('ROOT' for the trusted
  roots; 'CA' holds intermediates).  Raises ETrustStoreError when crypt32
  or the store cannot be opened, or on a target other than Windows. }
function LoadWindowsTrustStore(const AStoreName: string = 'ROOT'): TTrustStore;

implementation

uses
  Security.X509;

{$IFDEF WINDOWS}
function W32LoadLibraryA(AName: PChar): Pointer;
  external 'kernel32' name 'LoadLibraryA';
function W32GetProcAddress(AModule: Pointer; AName: PChar): Pointer;
  external 'kernel32' name 'GetProcAddress';

type
  { HCERTSTORE CertOpenSystemStoreW(HCRYPTPROV_LEGACY, LPCWSTR) }
  TFnCertOpenSystemStoreW = function(AProv: Pointer; ASubsystem: Pointer): Pointer; cdecl;
  { PCCERT_CONTEXT CertEnumCertificatesInStore(HCERTSTORE, PCCERT_CONTEXT) }
  TFnCertEnumCertificatesInStore = function(AStore, APrevious: Pointer): Pointer; cdecl;
  { BOOL CertCloseStore(HCERTSTORE, DWORD); a BOOL is bound as Int64 and
    narrowed (see Net.Tls.Provider) }
  TFnCertCloseStore = function(AStore: Pointer; AFlags: UInt32): Int64; cdecl;

const
  X509_ASN_ENCODING = 1;
  { CERT_CONTEXT (wincrypt.h) on x64: dwCertEncodingType at 0,
    pbCertEncoded at 8, cbCertEncoded at 16 }
  CERT_CONTEXT_ENCODED = 8;
  CERT_CONTEXT_ENCODED_LEN = 16;

var
  GCertOpenSystemStoreW: TFnCertOpenSystemStoreW;
  GCertEnumCertificatesInStore: TFnCertEnumCertificatesInStore;
  GCertCloseStore: TFnCertCloseStore;

function BindCrypt32: Boolean;
var
  H: Pointer;
begin
  if Pointer(GCertCloseStore) <> nil then
    Exit(True);
  Result := False;
  H := W32LoadLibraryA(PChar('crypt32.dll'));
  if H = nil then
    Exit;
  GCertOpenSystemStoreW := TFnCertOpenSystemStoreW(W32GetProcAddress(H, PChar('CertOpenSystemStoreW')));
  GCertEnumCertificatesInStore := TFnCertEnumCertificatesInStore(
    W32GetProcAddress(H, PChar('CertEnumCertificatesInStore')));
  GCertCloseStore := TFnCertCloseStore(W32GetProcAddress(H, PChar('CertCloseStore')));
  Result := (Pointer(GCertOpenSystemStoreW) <> nil) and
    (Pointer(GCertEnumCertificatesInStore) <> nil) and (Pointer(GCertCloseStore) <> nil);
end;

{ AText (ASCII) as a NUL-terminated UTF-16LE string. }
function Utf16Z(const AText: string): string;
var
  I: Int;
begin
  Result := '';
  for I := 0 to Length(AText) - 1 do
    Result := Result + Chr(AText[I]) + Chr(0);
  Result := Result + Chr(0) + Chr(0);
end;

function LoadWindowsTrustStore(const AStoreName: string): TTrustStore;
var
  Store, Ctx: Pointer;
  Name, Der: string;
  EncPtr: ^Pointer;
  LenPtr: ^UInt32;
  TypePtr: ^UInt32;
  Len, I: Int;
  B: ^Byte;
begin
  if not BindCrypt32() then
    raise ETrustStoreError.Create('trust store: crypt32.dll cannot be loaded');
  Name := Utf16Z(AStoreName);
  Store := GCertOpenSystemStoreW(nil, Pointer(Name));
  if Store = nil then
    raise ETrustStoreError.Create('trust store: cannot open the system store ' + AStoreName);
  Result := TTrustStore.Create();
  Result.Source := 'Windows system store ' + AStoreName;
  try
    Ctx := GCertEnumCertificatesInStore(Store, nil);
    while Ctx <> nil do
    begin
      TypePtr := Ctx;
      EncPtr := Ctx + CERT_CONTEXT_ENCODED;
      LenPtr := Ctx + CERT_CONTEXT_ENCODED_LEN;
      Len := Int(LenPtr^);
      if ((TypePtr^ and X509_ASN_ENCODING) <> 0) and (Len > 0) and (EncPtr^ <> nil) then
      begin
        SetLength(Der, Len);
        for I := 0 to Len - 1 do
        begin
          B := EncPtr^ + I;
          Der[I] := Chr(B^);
        end;
        try
          Result.AddDer(Der);
        except
          on E: EX509Error do
            Result.NoteSkipped();
        end;
      end;
      { enumeration frees the previous context itself }
      Ctx := GCertEnumCertificatesInStore(Store, Ctx);
    end;
  finally
    GCertCloseStore(Store, 0);
  end;
end;
{$ELSE}
function LoadWindowsTrustStore(const AStoreName: string): TTrustStore;
begin
  raise ETrustStoreError.Create('trust store: the Windows system store exists only on Windows');
  Result := nil;
end;
{$ENDIF}

end.
