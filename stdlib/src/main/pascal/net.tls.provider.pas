{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit Net.Tls.Provider;

// L4 of the fiber runtime (docs/async-networking-design.adoc, "L4 - TLS"):
// a TLS layer behind a pluggable port (TTlsProvider) so a future pure-Pascal
// provider can replace OpenSSL without touching any L5 component.  The concrete
// provider here (TOpenSSLProvider) binds a MINIMAL FUNCTION-ONLY surface of
// libssl/libcrypto, loaded when the first TLS context is made, and uses the
// MEMORY-BIO model: OpenSSL never sees the socket fd.  Instead a TTlsConn holds
// two in-memory BIOs (rbio = ciphertext in, wbio = ciphertext out); when an SSL
// operation returns WANT_READ/WANT_WRITE the connection PUMPS ciphertext between
// those BIOs and the transport fd using the fiber-aware FiberRecv/FiberSend from
// L3 (async.io), then retries.  This maps WANT_READ/WANT_WRITE straight onto
// L3's park-on-readable/writable discipline, so TLS drops into the scheduler
// with no special cases.
//
// SECURITY DEFAULTS: client contexts verify the peer certificate against the OS
// trust store (SSL_VERIFY_PEER + SSL_CTX_set_default_verify_paths), send SNI
// (SSL_set_tlsext_host_name), and require the hostname to match the certificate
// (SSL_set1_host).  Opting out of verification is explicit (AVerify = False) and
// deliberately loud in the API.
//
// LOADING: OpenSSL is NOT a load-time dependency.  libssl and libcrypto are
// opened (dlopen/dlsym; LoadLibraryA/GetProcAddress on Windows) when the first
// TLS context is made, so a program that uses this unit starts, and does
// everything but TLS, on a machine without OpenSSL.  Making a context then
// raises ETlsUnavailable, naming the libraries tried.  The names tried, in
// pairs so both libraries come from one OpenSSL, are OpenSSL 3's: libssl.so.3
// on Linux; the base system's libssl.so.30 (then ports') on FreeBSD; Homebrew's
// and MacPorts' libssl.3.dylib on macOS, then Homebrew's OpenSSL 4 (never the
// system's private /usr/lib/libssl.dylib, which aborts a process that loads
// it); libssl-3-x64.dll on Windows, from the DLL search path.  Only libdl (in
// libc on FreeBSD and macOS) or kernel32 is linked, so TLS is unavailable in
// the static/libc-free build, until a pure-Pascal provider exists.
//
// NATIVE BACKEND ONLY (the pump uses async.io -> async.fibers, an inline-asm
// context leaf the QBE backend rejects).  OpenSSL 3.x.
//
// THE PORT: TTlsProvider, TTlsContext and TTlsConn are abstract; the OpenSSL
// classes (TOpenSSLProvider, TOpenSSLTlsContext, TOpenSSLTlsConn) are one
// implementation of them, the pure-Blaise TLS 1.3 client in Net.Tls.Blaise
// (TBlaiseTlsProvider, InstallBlaiseTlsProvider) another.

interface

uses
  SysUtils;

type
  { A TLS connection over a transport fd: the port every provider
    implements and every L5 component holds.  Read/Write move PLAINTEXT; the
    ciphertext pump is internal and fiber-aware.  Handshake completes the TLS
    negotiation.  Close sends close_notify and releases the session.  The
    transport fd is NOT owned (the caller/TTcpConn owns it), so Close leaves
    it open for the owner to close.

    End of stream.  Read returns '' once the stream has ended, and Closed is
    then True.  The peer's close_notify is the clean end; a transport EOF
    without one is a truncation, which Read also ends with '' but records in
    Truncated and LastError, so a caller that frames data by the end of the
    stream can tell an attacker's early FIN from the real end.  LastError
    also names why a handshake, read or write failed. }
  TTlsConn = class
  protected
    FFd: Int;              { transport socket fd, unretained }
    FClosed: Boolean;
    FServer: Boolean;
    FIoTimeoutMs: Int64;
    FTruncated: Boolean;
    FLastError: string;
  public
    constructor Create(AFd: Int; AIsServer: Boolean);

    { Complete the TLS handshake (parking the fiber while the network round-trip
      is in flight).  Returns True on success, False on failure (verification
      failure, protocol error, or transport EOF). }
    function Handshake: Boolean; virtual; abstract;

    { Read up to AMaxBytes of PLAINTEXT.  Returns the bytes read; '' on clean
      close-notify / EOF / error (see Closed, Truncated and LastError). }
    function Read(AMaxBytes: Int): string; virtual; abstract;

    { Write all of ADATA as plaintext (encrypted on the wire).  Returns True
      when every byte was accepted, False on error / peer close. }
    function Write(const AData: string): Boolean; virtual; abstract;

    { Send TLS close-notify (best effort) and release the session.
      Idempotent.  Does NOT close the transport fd. }
    procedure Close; virtual; abstract;

    property Fd: Int read FFd;
    property Closed: Boolean read FClosed;
    property IsServer: Boolean read FServer;

    { The stream ended with a transport EOF and no close_notify. }
    property Truncated: Boolean read FTruncated;

    { Why the connection failed (the first failure), '' while none has. }
    property LastError: string read FLastError;

    { The longest one wait on the transport may take, in milliseconds, during
      Handshake, Read and Write; 0 (the default) waits indefinitely.  When it
      passes, the operation fails as if the peer had closed. }
    property IoTimeoutMs: Int64 read FIoTimeoutMs write FIoTimeoutMs;
  end;

  { A TLS context: the configuration connections are made from.  A client
    context verifies and sends SNI by default; a server context holds a
    certificate and private key.  NewConn wraps a transport fd in a fresh
    TTlsConn ready to Handshake. }
  TTlsContext = class
  protected
    FIsServer: Boolean;
  public
    constructor Create(AIsServer: Boolean);

    { Create a TTlsConn over AFd.  For a client, AHostName drives SNI and the
      hostname-verification check (pass '' to skip SNI/host-match — only sensible
      when the context was created with verification off).  For a server,
      AHostName is ignored.  nil when no connection can be made. }
    function NewConn(AFd: Int; const AHostName: string): TTlsConn; virtual; abstract;

    { Trust the CA certificate(s) in APemPath for peer verification (client
      contexts), in addition to the OS trust store.  Use to pin a
      private/self-signed CA.  Returns True on success. }
    function TrustCertFile(const APemPath: string): Boolean; virtual; abstract;

    property IsServer: Boolean read FIsServer;
  end;

  { The OpenSSL connection: an SSL object + two memory BIOs. }
  TOpenSSLTlsConn = class(TTlsConn)
  private
    FSsl: Pointer;         { SSL* }
    FRbio: Pointer;        { BIO* memory bio, ciphertext IN  (peer -> us) }
    FWbio: Pointer;        { BIO* memory bio, ciphertext OUT (us   -> peer) }
    FEof: Boolean;         { the transport reached EOF }
    { Drain wbio to the socket (FiberSend all pending ciphertext). }
    function FlushOut: Boolean;
    { Read one chunk of ciphertext from the socket into rbio.  Returns >0 on
      progress, 0 on EOF, <0 on error/timeout. }
    function PumpIn: Int64;
    { Retry loop shared by Handshake/Read/Write: given the SSL_get_error code
      after an SSL op, pump the BIOs and return True to retry, False to stop
      (fatal / EOF). }
    function DriveIo(AErr: Int): Boolean;
  public
    { Wrap an SSL object (already created + configured by the context) around
      the transport fd.  Creates the two memory BIOs and attaches them. }
    constructor Create(ASsl: Pointer; AFd: Int; AIsServer: Boolean);
    destructor Destroy; override;
    function Handshake: Boolean; override;
    function Read(AMaxBytes: Int): string; override;
    function Write(const AData: string): Boolean; override;
    procedure Close; override;
  end;

  { The OpenSSL context (wraps an SSL_CTX). }
  TOpenSSLTlsContext = class(TTlsContext)
  private
    FCtx: Pointer;         { SSL_CTX* }
  public
    constructor Create(ACtx: Pointer; AIsServer: Boolean);
    destructor Destroy; override;
    function NewConn(AFd: Int; const AHostName: string): TTlsConn; override;
    function TrustCertFile(const APemPath: string): Boolean; override;
    property Ctx: Pointer read FCtx;
  end;

  { The pluggable TLS port.  A component asks GTlsProvider for a context; it
    never references OpenSSL symbols directly, so a pure-Pascal provider can be
    substituted by swapping GTlsProvider with zero change to any component. }
  TTlsProvider = class
  public
    { A client context.  AVerify = True (the default posture) turns on peer
      certificate verification against the OS trust store; AVerify = False
      disables it (explicit, loud opt-out for self-signed / dev use). }
    function CreateClientContext(const AVerify: Boolean): TTlsContext; virtual; abstract;

    { A server context loaded with a certificate chain + private key.
      ACertPemPath / AKeyPemPath are PEM file paths. }
    function CreateServerContext(const ACertPemPath, AKeyPemPath: string): TTlsContext; virtual; abstract;
  end;

  { The OpenSSL-backed provider (libssl.so.3 / libcrypto.so.3 on Linux). }
  TOpenSSLProvider = class(TTlsProvider)
  public
    constructor Create;
    function CreateClientContext(const AVerify: Boolean): TTlsContext; override;
    function CreateServerContext(const ACertPemPath, AKeyPemPath: string): TTlsContext; override;
  end;

  { Raised when a TLS context is made and OpenSSL cannot be loaded. }
  ETlsUnavailable = class(Exception)
  end;

const
  { How to install OpenSSL 3 on this platform; ends the reason a load
    failed with. }
{$IFDEF WINDOWS}
  OpenSSLInstallHint = 'Install the x64 OpenSSL 3 DLLs (libssl-3-x64.dll and ' +
    'libcrypto-3-x64.dll), for example "Win64 OpenSSL Light" from ' +
    'https://slproweb.com/products/Win32OpenSSL.html, or copy both DLLs ' +
    'next to the program.';
{$ELSE}
{$IFDEF DARWIN}
  OpenSSLInstallHint = 'Install OpenSSL 3 with Homebrew (brew install ' +
    'openssl@3) or MacPorts (sudo port install openssl3).';
{$ELSE}
{$IFDEF FREEBSD}
  OpenSSLInstallHint = 'OpenSSL 3 is part of the FreeBSD base system ' +
    '(libssl.so.30); or install the openssl package with pkg.';
{$ELSE}
  OpenSSLInstallHint = 'Install OpenSSL 3 with the package manager ' +
    '(libssl3 on Debian and Ubuntu, openssl-libs on Fedora and RHEL, ' +
    'openssl on Arch).';
{$ENDIF}
{$ENDIF}
{$ENDIF}

var
  { The active provider.  nil until installed (InstallOpenSSLProvider,
    Net.Tls.Blaise's InstallBlaiseTlsProvider, or an application-supplied
    provider).  L5 components raise a clear runtime error
    when TLS is requested and this is nil, rather than failing to link. }
  GTlsProvider: TTlsProvider;

{ Install a TOpenSSLProvider as GTlsProvider (idempotent).  It loads nothing:
  OpenSSL is loaded when the first context is made.  Call once at startup in
  a TLS-using program. }
procedure InstallOpenSSLProvider;

{ Load OpenSSL now, if it is not loaded yet, from the platform's usual
  library names.  False when it cannot be, with AReason naming the libraries
  tried and why each failed. }
function TryLoadOpenSSL(out AReason: string): Boolean;

{ As TryLoadOpenSSL, from the given libssl and libcrypto names, tried in
  pairs (ASslNames[I] with ACryptoNames[I]).  Leaves a loaded OpenSSL in
  place on failure. }
function TryLoadOpenSSLFrom(const ASslNames, ACryptoNames: array of string;
  out AReason: string): Boolean;

{ Whether OpenSSL has been loaded. }
function OpenSSLLoaded(): Boolean;

implementation

uses
  async.io, Net.Sockets;

{ ---------------------------------------------------------------------------
  libssl / libcrypto bindings  (FUNCTIONS ONLY - opaque structs survive skew)
  --------------------------------------------------------------------------- }

const
  { SSL_get_error return codes (openssl/ssl.h). }
  SSL_ERROR_NONE        = 0;
  SSL_ERROR_WANT_READ   = 2;
  SSL_ERROR_WANT_WRITE  = 3;
  SSL_ERROR_ZERO_RETURN = 6;

  { Verify modes (openssl/ssl.h). }
  SSL_VERIFY_NONE = 0;
  SSL_VERIFY_PEER = 1;

  { SSL_FILETYPE_PEM = X509_FILETYPE_PEM (openssl/x509.h). }
  SSL_FILETYPE_PEM = 1;

  { X509_V_OK (openssl/x509_vfy.h). }
  X509_V_OK = 0;

  { SSL_ctrl command + SNI name type: SSL_set_tlsext_host_name is a macro over
    SSL_ctrl(s, SSL_CTRL_SET_TLSEXT_HOSTNAME, TLSEXT_NAMETYPE_host_name, name).
    (openssl/ssl.h, openssl/tls1.h) }
  SSL_CTRL_SET_TLSEXT_HOSTNAME = 55;
  TLSEXT_NAMETYPE_host_name    = 0;

  { OPENSSL_init_ssl option: load the SSL error strings + ciphers.  Passing 0 is
    also fine for our uses; we pass 0. }
  OPENSSL_INIT_DEFAULT = 0;

{ --- libssl and libcrypto, bound when OpenSSL is loaded ---
  A routine returning a C int is bound through a type returning the whole
  register (Int64), and called through a c_ function that keeps the low 32
  bits: a call through a procedural variable does not widen a narrow result
  on arm64 (BUG-20261128-arm64-indirect-int32-result-not-extended), and a C
  callee leaves the upper half undefined.  Pointer and long results are
  whole registers already. }
type
  TFnOpensslInitSsl = function(AOpts: UInt64; ASettings: Pointer): Int64; cdecl;
  TFnMethod = function(): Pointer; cdecl;
  TFnCtxNew = function(AMethod: Pointer): Pointer; cdecl;
  TProcPtr = procedure(APtr: Pointer); cdecl;
  TProcCtxSetVerify = procedure(ACtx: Pointer; AMode: Int32; ACb: Pointer); cdecl;
  TFnPtrInt = function(APtr: Pointer): Int64; cdecl;
  TFnLoadVerifyLocations = function(ACtx: Pointer; ACAFile, ACAPath: PChar): Int64; cdecl;
  TFnUseFile = function(ACtx: Pointer; AFile: PChar; AType: Int32): Int64; cdecl;
  TFnUseChainFile = function(ACtx: Pointer; AFile: PChar): Int64; cdecl;
  TFnPtrPtr = function(APtr: Pointer): Pointer; cdecl;
  TProcSetBio = procedure(ASsl: Pointer; ARbio, AWbio: Pointer); cdecl;
  TFnCtrl = function(ASsl: Pointer; ACmd: Int32; ALarg: Int64; AParg: Pointer): Int64; cdecl;
  TFnSet1Host = function(ASsl: Pointer; AHostName: PChar): Int64; cdecl;
  TFnReadWrite = function(ASsl: Pointer; ABuf: Pointer; ANum: Int32): Int64; cdecl;
  TFnGetError = function(ASsl: Pointer; ARet: Int32): Int64; cdecl;
  TFnPtrInt64 = function(APtr: Pointer): Int64; cdecl;
  TFnD2iX509 = function(AOut: Pointer; AInput: Pointer; ALength: Int32): Pointer; cdecl;
  TFnStoreAddCert = function(AStore, ACert: Pointer): Int64; cdecl;

var
  r_OPENSSL_init_ssl: TFnOpensslInitSsl;
  c_TLS_client_method: TFnMethod;
  c_TLS_server_method: TFnMethod;
  c_SSL_CTX_new: TFnCtxNew;
  c_SSL_CTX_free: TProcPtr;
  c_SSL_CTX_set_verify: TProcCtxSetVerify;
  r_SSL_CTX_set_default_verify_paths: TFnPtrInt;
  r_SSL_CTX_load_verify_locations: TFnLoadVerifyLocations;
  r_SSL_CTX_use_certificate_file: TFnUseFile;
  r_SSL_CTX_use_certificate_chain_file: TFnUseChainFile;
  r_SSL_CTX_use_PrivateKey_file: TFnUseFile;
  c_SSL_new: TFnPtrPtr;
  c_SSL_free: TProcPtr;
  c_SSL_set_bio: TProcSetBio;
  c_SSL_ctrl: TFnCtrl;
  r_SSL_set1_host: TFnSet1Host;
  c_SSL_set_connect_state: TProcPtr;
  c_SSL_set_accept_state: TProcPtr;
  r_SSL_do_handshake: TFnPtrInt;
  r_SSL_read: TFnReadWrite;
  r_SSL_write: TFnReadWrite;
  r_SSL_get_error: TFnGetError;
  r_SSL_shutdown: TFnPtrInt;
  c_SSL_get_verify_result: TFnPtrInt64;
  c_BIO_new: TFnPtrPtr;
  c_BIO_s_mem: TFnMethod;
  r_BIO_read: TFnReadWrite;
  r_BIO_write: TFnReadWrite;
  { Used for the Windows trust store }
  c_d2i_X509: TFnD2iX509;
  c_X509_free: TProcPtr;
  r_X509_STORE_add_cert: TFnStoreAddCert;
  c_SSL_CTX_get_cert_store: TFnPtrPtr;

{ The C int results, narrowed (see above) }
function c_OPENSSL_init_ssl(AOpts: UInt64; ASettings: Pointer): Int32;
begin
  Result := Int32(r_OPENSSL_init_ssl(AOpts, ASettings));
end;

function c_SSL_CTX_set_default_verify_paths(ACtx: Pointer): Int32;
begin
  Result := Int32(r_SSL_CTX_set_default_verify_paths(ACtx));
end;

function c_SSL_CTX_load_verify_locations(ACtx: Pointer; ACAFile, ACAPath: PChar): Int32;
begin
  Result := Int32(r_SSL_CTX_load_verify_locations(ACtx, ACAFile, ACAPath));
end;

function c_SSL_CTX_use_certificate_file(ACtx: Pointer; AFile: PChar; AType: Int32): Int32;
begin
  Result := Int32(r_SSL_CTX_use_certificate_file(ACtx, AFile, AType));
end;

function c_SSL_CTX_use_certificate_chain_file(ACtx: Pointer; AFile: PChar): Int32;
begin
  Result := Int32(r_SSL_CTX_use_certificate_chain_file(ACtx, AFile));
end;

function c_SSL_CTX_use_PrivateKey_file(ACtx: Pointer; AFile: PChar; AType: Int32): Int32;
begin
  Result := Int32(r_SSL_CTX_use_PrivateKey_file(ACtx, AFile, AType));
end;

function c_SSL_set1_host(ASsl: Pointer; AHostName: PChar): Int32;
begin
  Result := Int32(r_SSL_set1_host(ASsl, AHostName));
end;

function c_SSL_do_handshake(ASsl: Pointer): Int32;
begin
  Result := Int32(r_SSL_do_handshake(ASsl));
end;

function c_SSL_read(ASsl: Pointer; ABuf: Pointer; ANum: Int32): Int32;
begin
  Result := Int32(r_SSL_read(ASsl, ABuf, ANum));
end;

function c_SSL_write(ASsl: Pointer; ABuf: Pointer; ANum: Int32): Int32;
begin
  Result := Int32(r_SSL_write(ASsl, ABuf, ANum));
end;

function c_SSL_get_error(ASsl: Pointer; ARet: Int32): Int32;
begin
  Result := Int32(r_SSL_get_error(ASsl, ARet));
end;

function c_SSL_shutdown(ASsl: Pointer): Int32;
begin
  Result := Int32(r_SSL_shutdown(ASsl));
end;

function c_BIO_read(ABio: Pointer; ABuf: Pointer; ALen: Int32): Int32;
begin
  Result := Int32(r_BIO_read(ABio, ABuf, ALen));
end;

function c_BIO_write(ABio: Pointer; ABuf: Pointer; ALen: Int32): Int32;
begin
  Result := Int32(r_BIO_write(ABio, ABuf, ALen));
end;

function c_X509_STORE_add_cert(AStore, ACert: Pointer): Int32;
begin
  Result := Int32(r_X509_STORE_add_cert(AStore, ACert));
end;

{ --- the platform's library loader --- }
{$IFDEF WINDOWS}
function c_LoadLibraryA(AName: PChar): Pointer;
  external 'kernel32' name 'LoadLibraryA';
function c_GetProcAddress(AModule: Pointer; AName: PChar): Pointer;
  external 'kernel32' name 'GetProcAddress';
{$ELSE}
function c_dlopen(APath: PChar; AMode: Int32): Pointer;
  external 'dl' name 'dlopen';
function c_dlsym(AHandle: Pointer; AName: PChar): Pointer;
  external 'dl' name 'dlsym';
{$ENDIF}

const
  { RTLD_NOW on Linux, FreeBSD and macOS alike }
  RTLD_NOW = 2;

  { The libraries tried, in pairs: SslNames[I] with CryptoNames[I]. }
{$IFDEF WINDOWS}
  SslNames: array[0..0] of string = ('libssl-3-x64.dll');
  CryptoNames: array[0..0] of string = ('libcrypto-3-x64.dll');
{$ELSE}
{$IFDEF DARWIN}
  SslNames: array[0..6] of string = (
    '/opt/homebrew/opt/openssl@3/lib/libssl.3.dylib',
    '/usr/local/opt/openssl@3/lib/libssl.3.dylib',
    '/opt/local/lib/libssl.3.dylib',
    '/opt/homebrew/lib/libssl.3.dylib',
    '/usr/local/lib/libssl.3.dylib',
    '/opt/homebrew/opt/openssl@4/lib/libssl.4.dylib',
    '/usr/local/opt/openssl@4/lib/libssl.4.dylib');
  CryptoNames: array[0..6] of string = (
    '/opt/homebrew/opt/openssl@3/lib/libcrypto.3.dylib',
    '/usr/local/opt/openssl@3/lib/libcrypto.3.dylib',
    '/opt/local/lib/libcrypto.3.dylib',
    '/opt/homebrew/lib/libcrypto.3.dylib',
    '/usr/local/lib/libcrypto.3.dylib',
    '/opt/homebrew/opt/openssl@4/lib/libcrypto.4.dylib',
    '/usr/local/opt/openssl@4/lib/libcrypto.4.dylib');
{$ELSE}
{$IFDEF FREEBSD}
  SslNames: array[0..2] of string = ('libssl.so.30', '/usr/local/lib/libssl.so.3', 'libssl.so');
  CryptoNames: array[0..2] of string = ('libcrypto.so.30', '/usr/local/lib/libcrypto.so.3', 'libcrypto.so');
{$ELSE}
  SslNames: array[0..1] of string = ('libssl.so.3', 'libssl.so');
  CryptoNames: array[0..1] of string = ('libcrypto.so.3', 'libcrypto.so');
{$ENDIF}
{$ENDIF}
{$ENDIF}

var
  GLoaded: Boolean;

function OpenLibrary(const AName: string): Pointer;
begin
  {$IFDEF WINDOWS}
  Result := c_LoadLibraryA(PChar(AName));
  {$ELSE}
  Result := c_dlopen(PChar(AName), RTLD_NOW);
  {$ENDIF}
end;

function LibrarySymbol(AHandle: Pointer; const AName: string): Pointer;
begin
  {$IFDEF WINDOWS}
  Result := c_GetProcAddress(AHandle, PChar(AName));
  {$ELSE}
  Result := c_dlsym(AHandle, PChar(AName));
  {$ENDIF}
end;

{ The symbols each library must export, in the order BindSymbols stores
  them.  SSL_CTX_get_cert_store, d2i_X509, X509_free and X509_STORE_add_cert
  are used only on Windows, but every OpenSSL 3 has them. }
const
  SslSymbols: array[0..24] of string = (
    'OPENSSL_init_ssl', 'TLS_client_method', 'TLS_server_method',
    'SSL_CTX_new', 'SSL_CTX_free', 'SSL_CTX_set_verify',
    'SSL_CTX_set_default_verify_paths', 'SSL_CTX_load_verify_locations',
    'SSL_CTX_use_certificate_file', 'SSL_CTX_use_certificate_chain_file',
    'SSL_CTX_use_PrivateKey_file', 'SSL_new', 'SSL_free', 'SSL_set_bio',
    'SSL_ctrl', 'SSL_set1_host', 'SSL_set_connect_state',
    'SSL_set_accept_state', 'SSL_do_handshake', 'SSL_read', 'SSL_write',
    'SSL_get_error', 'SSL_shutdown', 'SSL_CTX_get_cert_store',
    'SSL_get_verify_result');
  CryptoSymbols: array[0..6] of string = (
    'BIO_new', 'BIO_s_mem', 'BIO_read', 'BIO_write', 'd2i_X509',
    'X509_free', 'X509_STORE_add_cert');

{ Look every symbol up in ASsl and ACrypto.  On success store them all and
  return True; otherwise leave the bindings alone and name the first missing
  symbol in AMissing. }
function BindSymbols(ASsl, ACrypto: Pointer; out AMissing: string): Boolean;
var
  S: array[0..24] of Pointer;
  C: array[0..6] of Pointer;
  I: Int;
begin
  Result := False;
  AMissing := '';
  for I := 0 to High(SslSymbols) do
  begin
    S[I] := LibrarySymbol(ASsl, SslSymbols[I]);
    if S[I] = nil then
    begin
      AMissing := SslSymbols[I];
      Exit;
    end;
  end;
  for I := 0 to High(CryptoSymbols) do
  begin
    C[I] := LibrarySymbol(ACrypto, CryptoSymbols[I]);
    if C[I] = nil then
    begin
      AMissing := CryptoSymbols[I];
      Exit;
    end;
  end;
  r_OPENSSL_init_ssl := TFnOpensslInitSsl(S[0]);
  c_TLS_client_method := TFnMethod(S[1]);
  c_TLS_server_method := TFnMethod(S[2]);
  c_SSL_CTX_new := TFnCtxNew(S[3]);
  c_SSL_CTX_free := TProcPtr(S[4]);
  c_SSL_CTX_set_verify := TProcCtxSetVerify(S[5]);
  r_SSL_CTX_set_default_verify_paths := TFnPtrInt(S[6]);
  r_SSL_CTX_load_verify_locations := TFnLoadVerifyLocations(S[7]);
  r_SSL_CTX_use_certificate_file := TFnUseFile(S[8]);
  r_SSL_CTX_use_certificate_chain_file := TFnUseChainFile(S[9]);
  r_SSL_CTX_use_PrivateKey_file := TFnUseFile(S[10]);
  c_SSL_new := TFnPtrPtr(S[11]);
  c_SSL_free := TProcPtr(S[12]);
  c_SSL_set_bio := TProcSetBio(S[13]);
  c_SSL_ctrl := TFnCtrl(S[14]);
  r_SSL_set1_host := TFnSet1Host(S[15]);
  c_SSL_set_connect_state := TProcPtr(S[16]);
  c_SSL_set_accept_state := TProcPtr(S[17]);
  r_SSL_do_handshake := TFnPtrInt(S[18]);
  r_SSL_read := TFnReadWrite(S[19]);
  r_SSL_write := TFnReadWrite(S[20]);
  r_SSL_get_error := TFnGetError(S[21]);
  r_SSL_shutdown := TFnPtrInt(S[22]);
  c_SSL_CTX_get_cert_store := TFnPtrPtr(S[23]);
  c_SSL_get_verify_result := TFnPtrInt64(S[24]);
  c_BIO_new := TFnPtrPtr(C[0]);
  c_BIO_s_mem := TFnMethod(C[1]);
  r_BIO_read := TFnReadWrite(C[2]);
  r_BIO_write := TFnReadWrite(C[3]);
  c_d2i_X509 := TFnD2iX509(C[4]);
  c_X509_free := TProcPtr(C[5]);
  r_X509_STORE_add_cert := TFnStoreAddCert(C[6]);
  Result := True;
end;

function TryLoadOpenSSLFrom(const ASslNames, ACryptoNames: array of string;
  out AReason: string): Boolean;
var
  I: Int;
  Ssl, Crypto: Pointer;
  Missing: string;
begin
  Result := False;
  AReason := '';
  if Length(ASslNames) <> Length(ACryptoNames) then
  begin
    AReason := 'libssl and libcrypto names must come in pairs';
    Exit;
  end;
  for I := 0 to High(ASslNames) do
  begin
    { libcrypto first: libssl needs it }
    Crypto := OpenLibrary(ACryptoNames[I]);
    if Crypto = nil then
    begin
      AReason := AReason + LineEnding + '  ' + ACryptoNames[I] + ': not found';
      Continue;
    end;
    Ssl := OpenLibrary(ASslNames[I]);
    if Ssl = nil then
    begin
      AReason := AReason + LineEnding + '  ' + ASslNames[I] + ': not found';
      Continue;
    end;
    if BindSymbols(Ssl, Crypto, Missing) then
    begin
      GLoaded := True;
      AReason := '';
      Exit(True);
    end;
    AReason := AReason + LineEnding + '  ' + ASslNames[I] + ': no ' + Missing +
      ' (not OpenSSL 3?)';
  end;
  AReason := 'OpenSSL 3 could not be loaded; tried:' + AReason + LineEnding +
    OpenSSLInstallHint;
end;

function TryLoadOpenSSL(out AReason: string): Boolean;
begin
  AReason := '';
  if GLoaded then
    Exit(True);
  Result := TryLoadOpenSSLFrom(SslNames, CryptoNames, AReason);
end;

function OpenSSLLoaded(): Boolean;
begin
  Result := GLoaded;
end;

{ SSL_set_tlsext_host_name(s, name) macro, replicated over SSL_ctrl.  The name
  string must outlive the call (SSL_ctrl copies it internally). }
function SSL_set_tlsext_host_name(ASsl: Pointer; AName: PChar): Int64;
begin
  Result := c_SSL_ctrl(ASsl, SSL_CTRL_SET_TLSEXT_HOSTNAME,
    TLSEXT_NAMETYPE_host_name, Pointer(AName));
end;

var
  GInited: Boolean;

{$IFDEF WINDOWS}
{ --- The Windows trust store ---
  OpenSSL's default verify paths name a directory that a Windows OpenSSL
  build has no certificates in, so a client that verifies would refuse
  every server.  The system stores' certificates are added to the context's
  X509_STORE instead: ROOT (the trusted roots) and CA (intermediates, for a
  server that does not send its whole chain). }
function c_CertOpenSystemStoreA(AProv: Pointer; ASubsystem: PChar): Pointer;
  external 'crypt32' name 'CertOpenSystemStoreA';
function c_CertEnumCertificatesInStore(AStore, APrevious: Pointer): Pointer;
  external 'crypt32' name 'CertEnumCertificatesInStore';
function c_CertCloseStore(AStore: Pointer; AFlags: UInt32): Int32;
  external 'crypt32' name 'CertCloseStore';
{ d2i_X509's length is a C long: 32 bits on Windows (TFnD2iX509). }

const
  { CERT_CONTEXT (wincrypt.h) on x64: dwCertEncodingType at 0,
    pbCertEncoded at 8, cbCertEncoded at 16. }
  CERT_CONTEXT_ENCODED     = 8;
  CERT_CONTEXT_ENCODED_LEN = 16;

procedure AddSystemStore(AX509Store: Pointer; const AName: string);
var
  Store, Cert, X509, Input: Pointer;
  EncodedField: ^Pointer;
  LengthField: ^UInt32;
begin
  Store := c_CertOpenSystemStoreA(nil, PChar(AName));
  if Store = nil then
    Exit;
  Cert := c_CertEnumCertificatesInStore(Store, nil);
  while Cert <> nil do
  begin
    EncodedField := Cert + CERT_CONTEXT_ENCODED;
    LengthField := Cert + CERT_CONTEXT_ENCODED_LEN;
    { d2i_X509 advances the pointer it is given: pass a copy }
    Input := EncodedField^;
    X509 := c_d2i_X509(nil, @Input, Int32(LengthField^));
    if X509 <> nil then
    begin
      { A certificate already present is refused; that is fine }
      c_X509_STORE_add_cert(AX509Store, X509);
      c_X509_free(X509);
    end;
    { Enumeration frees the previous context itself }
    Cert := c_CertEnumCertificatesInStore(Store, Cert);
  end;
  c_CertCloseStore(Store, 0);
end;

procedure AddWindowsTrustStore(ACtx: Pointer);
var
  X509Store: Pointer;
begin
  X509Store := c_SSL_CTX_get_cert_store(ACtx);
  if X509Store = nil then
    Exit;
  AddSystemStore(X509Store, 'ROOT');
  AddSystemStore(X509Store, 'CA');
end;
{$ENDIF}

{ Load and initialise OpenSSL once; raise ETlsUnavailable when it cannot be
  loaded. }
procedure EnsureOpenSSLInit;
var
  Reason: string;
begin
  if GInited then
    Exit;
  if not TryLoadOpenSSL(Reason) then
    raise ETlsUnavailable.Create(Reason);
  c_OPENSSL_init_ssl(OPENSSL_INIT_DEFAULT, nil);
  GInited := True;
end;

{ ---------------------------------------------------------------------------
  TTlsConn and TTlsContext - the port
  --------------------------------------------------------------------------- }

constructor TTlsConn.Create(AFd: Int; AIsServer: Boolean);
begin
  FFd := AFd;
  FServer := AIsServer;
  FClosed := False;
  FTruncated := False;
  FLastError := '';
end;

constructor TTlsContext.Create(AIsServer: Boolean);
begin
  FIsServer := AIsServer;
end;

{ ---------------------------------------------------------------------------
  TOpenSSLTlsConn - the memory-BIO pump
  --------------------------------------------------------------------------- }

const
  { Ciphertext pump chunk (bytes drained from/into a memory BIO per iteration). }
  PUMP_CHUNK = 16384;

constructor TOpenSSLTlsConn.Create(ASsl: Pointer; AFd: Int; AIsServer: Boolean);
begin
  inherited Create(AFd, AIsServer);
  FSsl := ASsl;
  FEof := False;
  FRbio := c_BIO_new(c_BIO_s_mem());
  FWbio := c_BIO_new(c_BIO_s_mem());
  { SSL_set_bio takes ownership of both BIOs; SSL_free frees them. }
  c_SSL_set_bio(FSsl, FRbio, FWbio);
end;

destructor TOpenSSLTlsConn.Destroy;
begin
  Self.Close();
  inherited Destroy();
end;

function TOpenSSLTlsConn.FlushOut: Boolean;
var
  Buf: Pointer;
  N: Int;
  Off, Total: Int;
  P: PChar;
  Sent: Int64;
begin
  Result := True;
  Buf := GetMem(PUMP_CHUNK);
  try
    while True do
    begin
      N := c_BIO_read(FWbio, Buf, PUMP_CHUNK);
      if N <= 0 then
        Break;                    { nothing more buffered in wbio }
      { Write the whole chunk to the socket (looping over short writes). }
      P := PChar(Buf);
      Off := 0;
      Total := N;
      while Off < Total do
      begin
        Sent := FiberSendT(FFd, P + Off, Total - Off, FIoTimeoutMs);
        if Sent <= 0 then
        begin
          Result := False;
          Exit;
        end;
        Off := Off + Int32(Sent);
      end;
    end;
  finally
    FreeMem(Buf);
  end;
end;

function TOpenSSLTlsConn.PumpIn: Int64;
var
  Buf: Pointer;
  N: Int64;
  W: Int;
begin
  Buf := GetMem(PUMP_CHUNK);
  try
    N := FiberRecvT(FFd, Buf, PUMP_CHUNK, FIoTimeoutMs);
    if N = 0 then
      FEof := True;
    if N > 0 then
    begin
      { Feed the ciphertext into rbio for OpenSSL to consume. }
      W := c_BIO_write(FRbio, Buf, Int32(N));
      if W <> Int32(N) then
        Exit(-1);                 { rbio should never short-write a mem bio }
    end;
    Result := N;                  { >0 progress, 0 EOF, <0 error/timeout }
  finally
    FreeMem(Buf);
  end;
end;

function TOpenSSLTlsConn.DriveIo(AErr: Int): Boolean;
var
  N: Int64;
begin
  { On WANT_WRITE OpenSSL has produced ciphertext to send; on WANT_READ it needs
    more ciphertext from the peer.  In both cases we FIRST flush any pending
    outbound ciphertext (a handshake flight often needs sending before the peer
    can answer), then, for WANT_READ, pull a chunk of inbound ciphertext. }
  Result := False;
  case AErr of
    SSL_ERROR_WANT_WRITE:
      begin
        if not Self.FlushOut() then
          Exit;
        Result := True;           { retry the SSL op }
      end;
    SSL_ERROR_WANT_READ:
      begin
        if not Self.FlushOut() then
          Exit;                   { push our flight out before waiting to read }
        N := Self.PumpIn();
        if N <= 0 then
          Exit;                   { EOF or error: cannot make progress }
        Result := True;           { retry the SSL op }
      end;
  end;
end;

function TOpenSSLTlsConn.Handshake: Boolean;
var
  Rc, Err: Int;
begin
  if FServer then
    c_SSL_set_accept_state(FSsl)
  else
    c_SSL_set_connect_state(FSsl);
  while True do
  begin
    Rc := c_SSL_do_handshake(FSsl);
    if Rc = 1 then
    begin
      { Handshake complete; push any final ciphertext (e.g. the client's
        Finished) so the peer sees it. }
      Result := Self.FlushOut();
      Exit;
    end;
    Err := c_SSL_get_error(FSsl, Rc);
    if not Self.DriveIo(Err) then
    begin
      FLastError := 'TLS: the handshake failed';
      Result := False;
      Exit;
    end;
  end;
end;

function TOpenSSLTlsConn.Read(AMaxBytes: Int): string;
var
  Buf: Pointer;
  Rc, Err: Int;
begin
  Result := '';
  if (AMaxBytes <= 0) or FClosed then
    Exit;
  Buf := GetMem(AMaxBytes);
  try
    while True do
    begin
      Rc := c_SSL_read(FSsl, Buf, AMaxBytes);
      if Rc > 0 then
      begin
        Result := BytesToString(Buf, Rc);
        Exit;
      end;
      Err := c_SSL_get_error(FSsl, Rc);
      if Err = SSL_ERROR_ZERO_RETURN then
      begin
        { Clean TLS close-notify from the peer. }
        FClosed := True;
        Exit;
      end;
      if not Self.DriveIo(Err) then
      begin
        FClosed := True;
        if FEof then
        begin
          { the transport ended with no close_notify before it }
          FTruncated := True;
          FLastError := 'TLS: the peer closed the connection without close_notify';
        end
        else
          FLastError := 'TLS: the read failed (protocol error or timeout)';
        Exit;
      end;
    end;
  finally
    FreeMem(Buf);
  end;
end;

function TOpenSSLTlsConn.Write(const AData: string): Boolean;
var
  Total, Off: Int;
  Rc, Err: Int;
  P: PChar;
begin
  Total := Length(AData);
  if Total = 0 then
    Exit(True);
  if FClosed then
    Exit(False);
  P := PChar(AData);
  Off := 0;
  while Off < Total do
  begin
    Rc := c_SSL_write(FSsl, P + Off, Total - Off);
    if Rc > 0 then
    begin
      Off := Off + Rc;
      { SSL_write produced ciphertext in wbio; flush it to the socket. }
      if not Self.FlushOut() then
      begin
        FClosed := True;
        Exit(False);
      end;
      Continue;
    end;
    Err := c_SSL_get_error(FSsl, Rc);
    if not Self.DriveIo(Err) then
    begin
      FClosed := True;
      Exit(False);
    end;
  end;
  Result := True;
end;

procedure TOpenSSLTlsConn.Close;
begin
  if FClosed and (FSsl = nil) then
    Exit;
  FClosed := True;
  if FSsl <> nil then
  begin
    { Best-effort close-notify: one SSL_shutdown pass + flush.  We do not wait
      for the peer's close-notify (a half-close is fine for our uses). }
    c_SSL_shutdown(FSsl);
    Self.FlushOut();
    c_SSL_free(FSsl);             { frees the attached rbio + wbio too }
    FSsl := nil;
    FRbio := nil;
    FWbio := nil;
  end;
end;

{ ---------------------------------------------------------------------------
  TOpenSSLTlsContext
  --------------------------------------------------------------------------- }

constructor TOpenSSLTlsContext.Create(ACtx: Pointer; AIsServer: Boolean);
begin
  inherited Create(AIsServer);
  FCtx := ACtx;
end;

destructor TOpenSSLTlsContext.Destroy;
begin
  if FCtx <> nil then
  begin
    c_SSL_CTX_free(FCtx);
    FCtx := nil;
  end;
  inherited Destroy();
end;

function TOpenSSLTlsContext.NewConn(AFd: Int; const AHostName: string): TTlsConn;
var
  Ssl: Pointer;
begin
  Ssl := c_SSL_new(FCtx);
  if Ssl = nil then
    Exit(nil);
  if (not FIsServer) and (AHostName <> '') then
  begin
    { SNI + hostname verification.  SSL_set1_host binds the expected name so a
      certificate whose SAN/CN does not match will fail verification loudly. }
    SSL_set_tlsext_host_name(Ssl, PChar(AHostName));
    c_SSL_set1_host(Ssl, PChar(AHostName));
  end;
  Result := TOpenSSLTlsConn.Create(Ssl, AFd, FIsServer);
end;

function TOpenSSLTlsContext.TrustCertFile(const APemPath: string): Boolean;
begin
  Result := c_SSL_CTX_load_verify_locations(FCtx, PChar(APemPath), nil) = 1;
end;

{ ---------------------------------------------------------------------------
  TOpenSSLProvider
  --------------------------------------------------------------------------- }

constructor TOpenSSLProvider.Create;
begin
  { OpenSSL is loaded when the first context is made }
end;

function TOpenSSLProvider.CreateClientContext(const AVerify: Boolean): TTlsContext;
var
  Ctx: Pointer;
begin
  EnsureOpenSSLInit();
  Ctx := c_SSL_CTX_new(c_TLS_client_method());
  if Ctx = nil then
    Exit(nil);
  if AVerify then
  begin
    c_SSL_CTX_set_verify(Ctx, SSL_VERIFY_PEER, nil);
    c_SSL_CTX_set_default_verify_paths(Ctx);
    {$IFDEF WINDOWS}
    AddWindowsTrustStore(Ctx);
    {$ENDIF}
  end
  else
    c_SSL_CTX_set_verify(Ctx, SSL_VERIFY_NONE, nil);
  Result := TOpenSSLTlsContext.Create(Ctx, False);
end;

function TOpenSSLProvider.CreateServerContext(const ACertPemPath, AKeyPemPath: string): TTlsContext;
var
  Ctx: Pointer;
begin
  EnsureOpenSSLInit();
  Ctx := c_SSL_CTX_new(c_TLS_server_method());
  if Ctx = nil then
    Exit(nil);
  if c_SSL_CTX_use_certificate_chain_file(Ctx, PChar(ACertPemPath)) <> 1 then
  begin
    c_SSL_CTX_free(Ctx);
    Exit(nil);
  end;
  if c_SSL_CTX_use_PrivateKey_file(Ctx, PChar(AKeyPemPath), SSL_FILETYPE_PEM) <> 1 then
  begin
    c_SSL_CTX_free(Ctx);
    Exit(nil);
  end;
  Result := TOpenSSLTlsContext.Create(Ctx, True);
end;

procedure InstallOpenSSLProvider;
begin
  if GTlsProvider = nil then
    GTlsProvider := TOpenSSLProvider.Create();
end;

initialization
  GTlsProvider := nil;
  GInited := False;
  GLoaded := False;

end.
