{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Blaise stdlib - POSIX TCP sockets (IPv4).

  A thin layer over the libc sockets API (cf. java.net / System.Net.Sockets).
  Sockets are plain file descriptors (an Integer); a negative value means error.

  Two layers:

    * raw bindings — Socket / Bind / Listen / Accept / Connect / Recv / Send /
      CloseSocket / Shutdown / SetSockOpt / Htons.  These map 1:1 onto libc.

    * helpers — TcpListen / TcpListenLocal (server), TcpConnect (client),
      SendAll / RecvString (whole-buffer I/O as Blaise strings),
      MakeNonBlocking, and IgnoreSigPipe.

  The listen/connect helpers are IPv4 only (ResolveHost also returns IPv6
  addresses, which Net.Tcp's TTcpClient dials); no TLS here.
  Strings are treated as raw bytes for I/O.

  --- Why this binds libc (and why that is the normal choice) ---

  Opening a socket is not a computation; it is a request to the OS kernel.  A
  userspace process cannot touch the network card, allocate a port, or run TCP
  state itself — only the kernel can.  The single doorway from a process into
  the kernel is the CPU's `syscall` instruction, and libc (glibc on Linux) is
  the canonical wrapper around those syscalls: it knows the syscall numbers and
  the register ABI per architecture, handles errno and EINTR restarts, and
  gives each call a stable C name (socket/bind/recv/...).  `external name
  'socket'` simply links to that libc symbol.  This is why nearly everything on
  Linux — the FPC RTL, Python, Node, even the JVM — goes through libc.

  Every networking stack is the same three layers; only the middle "shim"
  differs by who wrote it:

    protocol logic (HTTP/WS/crypto)  - pure Pascal here, pure Java in the JDK,
                                       pure Pascal in Indy/Synapse
    socket abstraction               - this unit; Indy's TIdStack; the JDK's
                                       sun.nio.ch native methods
    OS doorway                       - libc bindings (us, Indy, FPC, Synapse)
                                       OR hand-written C in a VM (Java JNI ->
                                       still libc/Winsock underneath)
    kernel                           - syscalls (fixed; nobody reimplements it)

  Java is NOT libc-free: java.net.Socket calls `native` methods implemented in
  C inside the JVM, which call socket()/bind()/recv() in libc exactly as we do.
  Its portability comes from writing that C glue once per OS, not from avoiding
  libc.  A truly "pure Pascal" version would replace libc's job with our own
  per-arch `syscall` assembly stubs (the route Go takes) — that removes the
  libc dependency but not the kernel boundary, and trades a stable cross-OS C
  ABI for per-arch/per-OS assembly we would then maintain.  For a single Linux
  target it is a day or two of work; as a portability strategy it is MORE work
  than the per-platform binding layer noted at the PORTING BOUNDARY below. }

unit Net.Sockets;

interface

{ PORTING BOUNDARY (resolved for Linux, FreeBSD, macOS and Windows) — the
  OS-divergent socket constants and the sockaddr_in fill are supplied by the
  per-target rtl.platform.layout.<os> unit (the `_So*`/`_SockAddrIn4Fill`
  seam), chosen at link time by the resolved --target, so this unit stays
  IFDEF-free.  On Windows the BSD names bound below (socket, recv, fcntl,
  poll, getaddrinfo, close, ...) are Blaise leaves in runtime.net.windows
  with POSIX behaviour over Winsock: a socket is an ordinary Int32
  descriptor there too.
  The helper API (TcpListen*/TcpConnect*/AcceptConn/RecvString/SendAll/Close/
  MakeNonBlocking/FillSockAddr/IgnoreSigPipe) is the stable surface — callers
  never touch raw constants — so further ports change only the seam, not
  consumers. }

const
  { address families / socket types (identical on Linux and the BSDs) }
  AF_INET     = 2;
  SOCK_STREAM = 1;

  { shutdown(2) how }
  SHUT_RD   = 0;
  SHUT_WR   = 1;
  SHUT_RDWR = 2;

  { special IPv4 addresses, in network byte order }
  INADDR_ANY      = 0;          { 0.0.0.0  — all interfaces }
  INADDR_LOOPBACK = 16777343;   { 127.0.0.1 = htonl($7F000001) }

{ OS-divergent socket constants, resolved by the linked
  rtl.platform.layout.<os> seam (e.g. SOL_SOCKET is 1 on Linux but $FFFF on
  FreeBSD).  Functions rather than consts so ONE compiled unit serves every
  target. }
function SOL_SOCKET: Int32;   external name '_SolSocket';
function SO_REUSEADDR: Int32; external name '_SoReuseAddr';
{ SO_REUSEPORT lets several sockets bind the SAME address:port; the kernel
  load-balances incoming connections across them.  This is how NGINX/Envoy —
  and the fiber server's per-worker-listener path (design [#listener-scaling])
  — eliminate the single-acceptor bottleneck. }
function SO_REUSEPORT: Int32; external name '_SoReusePort';
{ send(2) flag: a write to a peer-closed socket returns EPIPE instead of
  raising SIGPIPE (whose default action terminates the process). }
function MSG_NOSIGNAL: Int32; external name '_MsgNoSignal';
{ Socket option with the same purpose, for the OS that has no MSG_NOSIGNAL:
  SO_NOSIGPIPE on macOS, 0 where MSG_NOSIGNAL already does the job. }
function SO_NOSIGPIPE: Int32; external name '_SoNoSigPipe';

type
  { struct sockaddr_in — exactly 16 bytes on Linux and FreeBSD.  The first two
    bytes differ per OS (Linux: u16 sin_family; BSD: u8 sin_len + u8
    sin_family), so build it with FillSockAddr below rather than assigning
    sin_family directly.  sin_port and sin_addr are in network byte order. }
  TSockAddrIn = record
    sin_family: UInt16;
    sin_port:   UInt16;
    sin_addr:   UInt32;
    sin_zero:   array[0..7] of Byte;
  end;

{ --- raw libc bindings --- }

function Socket(ADomain, AType, AProtocol: Int32): Int32;
  external name 'socket';
function Bind(AFd: Int32; AAddr: Pointer; AAddrLen: Int32): Int32;
  external name 'bind';
function Listen(AFd, ABacklog: Int32): Int32;
  external name 'listen';
function Accept(AFd: Int32; AAddr: Pointer; AAddrLen: Pointer): Int32;
  external name 'accept';
function Connect(AFd: Int32; AAddr: Pointer; AAddrLen: Int32): Int32;
  external name 'connect';
function SetSockOpt(AFd, ALevel, AOptName: Int32; AOptVal: Pointer; AOptLen: Int32): Int32;
  external name 'setsockopt';
function Recv(AFd: Int32; ABuf: Pointer; ALen: Int64; AFlags: Int32): Int64;
  external name 'recv';
function Send(AFd: Int32; ABuf: Pointer; ALen: Int64; AFlags: Int32): Int64;
  external name 'send';
function CloseSocket(AFd: Int32): Int32;
  external name 'close';
function Shutdown(AFd, AHow: Int32): Int32;
  external name 'shutdown';
function Htons(AHostShort: UInt16): UInt16;
  external name 'htons';
function Ntohs(ANetShort: UInt16): UInt16;
  external name 'ntohs';
function GetSockName(AFd: Int32; AAddr: Pointer; AAddrLen: Pointer): Int32;
  external name 'getsockname';

{ --- address helpers --- }

{ Build a network-order IPv4 address from its four octets, e.g.
  IPv4(192,168,0,1).  Suitable for the AAddr argument below. }
function IPv4(A, B, C, D: Byte): UInt32;

{ Parse a dotted-quad string ("127.0.0.1") into a network-order IPv4 address.
  Returns True on success.  Does not resolve host names; ResolveHost below
  does, for IPv4 and IPv6. }
function ParseIPv4(const AText: string; out AAddr: UInt32): Boolean;

{ Fill AAddr for AF_INET with AIp (network order) and APort (HOST order) via
  the per-OS layout seam — the only correct way to build a TSockAddrIn (see
  the type's note on the OS-divergent first two bytes). }
procedure FillSockAddr(var AAddr: TSockAddrIn; AIp: UInt32; APort: UInt16);

{ --- server / client helpers --- }

{ Open a listening TCP server socket on AAddr (network-order IPv4, e.g.
  INADDR_LOOPBACK, INADDR_ANY, or IPv4(...)) and APort.  Sets SO_REUSEADDR.
  Returns the listening fd, or -1 on failure. }
function TcpListen(AAddr: UInt32; APort: UInt16; ABacklog: Int): Int;

{ Convenience: TcpListen bound to 127.0.0.1 only (no external exposure). }
function TcpListenLocal(APort: UInt16; ABacklog: Int): Int;

{ Like TcpListen but ALSO sets SO_REUSEPORT, so several workers may each open
  their own listening socket on the same AAddr:APort and let the kernel
  load-balance accepts across them (design [#listener-scaling]).  Returns the
  listening fd, or -1 on failure. }
function TcpListenReusePort(AAddr: UInt32; APort: UInt16; ABacklog: Int): Int;

{ Open a listening socket on AAddr with an OS-chosen ephemeral port (bind to
  port 0), then report the actual port the kernel assigned in APort (host byte
  order).  Used by the FTP server's PASV path: the server needs a fresh data
  port per transfer and must tell the client which one.  Returns the listening
  fd, or -1 on failure (APort then 0). }
function TcpListenEphemeral(AAddr: UInt32; ABacklog: Int; out APort: UInt16): Int;

{ Connect to AAddr:APort (AAddr is a network-order IPv4).  Returns the
  connected fd, or -1 on failure. }
function TcpConnect(AAddr: UInt32; APort: UInt16): Int;

{ Convenience: connect to 127.0.0.1:APort. }
function TcpConnectLocal(APort: UInt16): Int;

{ Accept the next pending connection on a listening socket.  Returns the
  connected fd, or -1 (e.g. on a non-blocking socket with nothing waiting).
  The connection is always BLOCKING, whatever the listener's mode: macOS and
  the BSDs copy O_NONBLOCK from the listener to the accepted socket and Linux
  does not, so without this a server that polls a non-blocking listener would
  get blocking connections on one OS and non-blocking ones on another.  Call
  MakeNonBlocking on the result if that is what you want. }
function AcceptConn(AListenFd: Int): Int;

{ Receive up to AMaxBytes from AFd and return them as a string (raw bytes).
  Returns '' on EOF or error.  A short read is normal for a stream socket;
  callers needing a fixed amount must loop. }
function RecvString(AFd: Int; AMaxBytes: Int): string;

{ Close a socket fd. }
procedure Close(AFd: Int);

{ Make AFd non-blocking (accept/recv return immediately when nothing waits). }
procedure MakeNonBlocking(AFd: Int);

{ Make AFd blocking again (the inverse of MakeNonBlocking). }
procedure MakeBlocking(AFd: Int);

{ True if AFd is in non-blocking mode. }
function IsNonBlocking(AFd: Int): Boolean;

{ Send the whole string, looping until every byte is written.  Uses
  MSG_NOSIGNAL so a dead peer yields a False result rather than SIGPIPE.
  Works on a non-blocking socket too: when the send buffer is full it waits
  for room rather than failing, and leaves the socket's mode as it found it.
  Returns True on success. }
function SendAll(AFd: Int; const S: string): Boolean;

{ Convert ACount bytes at ABuf into a Blaise string (raw bytes). }
function BytesToString(ABuf: Pointer; ACount: Int): string;

{ Make a write to AFd after the peer has gone fail with EPIPE rather than raise
  SIGPIPE.  Every socket this unit creates or accepts already has it; call it
  on a socket made with the raw Socket binding.  A no-op where MSG_NOSIGNAL
  covers each send (Linux, FreeBSD); sets SO_NOSIGPIPE on macOS, which has no
  MSG_NOSIGNAL. }
procedure SuppressSigPipe(AFd: Int);

{ Ignore SIGPIPE process-wide so a write to a closed socket cannot terminate
  the process.  Call once at startup. }
procedure IgnoreSigPipe;

{ --- name resolution --- }

type
  { One address a host name resolved to, ready for socket(2) + connect(2):
    Family/SockType/Protocol are the socket() arguments and Addr holds the raw
    struct sockaddr bytes (sockaddr_in or sockaddr_in6) with the port set. }
  TResolvedAddr = record
    Family: Int32;
    SockType: Int32;
    Protocol: Int32;
    Addr: string;
  end;
  TResolvedAddrs = array of TResolvedAddr;

{ Resolve AHost (a DNS name, 'localhost', or a numeric IPv4/IPv6 literal; an
  IPv6 literal may keep its URL brackets, '[::1]') to the TCP addresses to try
  for APort, in the system's preferred order (RFC 6724: getaddrinfo sorts
  them).  IPv6 addresses are returned only when the host has IPv6 configured
  (AI_ADDRCONFIG).  Returns an empty array when the name does not resolve.

  Uses the C library's getaddrinfo, so /etc/hosts, the system resolver and
  (on macOS) per-domain resolver settings such as a VPN's all apply.  It is a
  BLOCKING call: run directly under a fiber scheduler it would hold the worker
  thread for the duration of the lookup, stalling the other fibers on it (the
  DNS pinning hazard of docs/async-networking-design.adoc).  Fiber code should
  call async.io.ResolveHostFiber, which does the lookup on a helper thread;
  TTcpClient.Connect already does.  Lookups are normally served from a cache
  in milliseconds; a cold lookup against a slow resolver can take seconds. }
function ResolveHost(const AHost: string; APort: UInt16): TResolvedAddrs;

{ Wait until AFd is readable (AForWrite = False) or writable (True), for at
  most ATimeoutMs milliseconds (<= 0 waits indefinitely).  Uses poll(2) and
  blocks the calling thread -- the scheduler-free counterpart of parking a
  fiber.  Returns 1 when ready (a hang-up or error condition also counts:
  the next call on AFd then reports it), 0 on timeout, negative on error. }
function WaitFd(AFd: Int; AForWrite: Boolean; ATimeoutMs: Int64): Int;

implementation

uses
  StrUtils;

const
  F_GETFL    = 3;
  F_SETFL    = 4;
  SIGPIPE    = 13;
  SIG_IGN    = 1;      { (void*)1 }

{ fcntl is C-VARIADIC: on Apple arm64 the third argument must travel the
  variadic way (on the stack), or F_SETFL never sees O_NONBLOCK. }
function c_fcntl(AFd, ACmd: Int32): Int32; cdecl; varargs; external name 'fcntl';
function c_signal(ASignum: Int32; AHandler: Pointer): Pointer; external name 'signal';

{ Per-OS layout seam: O_NONBLOCK (Linux $800, FreeBSD 4) and the sockaddr_in
  fill (the OS-divergent first two bytes). }
function _ONonBlock: Int32; external name '_ONonBlock';
procedure _SockAddrIn4Fill(P: Pointer; APortN: UInt16; AAddrN: UInt32);
  external name '_SockAddrIn4Fill';

{ errno classification (runtime.errno.<profile>), chosen at link time. }
function WouldBlock(N: Int64): Boolean; external name '_WouldBlock';
function Interrupted(N: Int64): Boolean; external name '_Interrupted';

{ getaddrinfo(3) / freeaddrinfo(3) and the struct addrinfo layout seam. }
function c_getaddrinfo(ANode, AService: PChar; AHints: Pointer;
  ARes: Pointer): Int32; external name 'getaddrinfo';
procedure c_freeaddrinfo(AInfo: Pointer); external name 'freeaddrinfo';
function _AddrInfoAddrOffset: Int32; external name '_AddrInfoAddrOffset';
function _AiAddrConfig: Int32; external name '_AiAddrConfig';

{ poll(2) over an array of struct pollfd (fd: Int32; events, revents: Int16). }
function c_poll(AFds: Pointer; ANFds: Int64; ATimeout: Int32): Int32;
  external name 'poll';

const
  AF_UNSPEC = 0;
  POLLIN    = $0001;
  POLLOUT   = $0004;

  { struct addrinfo offsets shared by every target (see the layout seam for
    the one that differs, ai_addr). }
  AI_FAMILY_OFS   = 4;
  AI_SOCKTYPE_OFS = 8;
  AI_PROTOCOL_OFS = 12;
  AI_ADDRLEN_OFS  = 16;
  AI_NEXT_OFS     = 40;

type
  PInt32Val = ^Int32;
  PPointerVal = ^Pointer;
  { The getaddrinfo hints: a struct addrinfo whose first four Int32 fields are
    the only ones set; the rest (to the struct's 48 bytes) must be zero. }
  TAddrInfoHints = record
    Flags: Int32;
    Family: Int32;
    SockType: Int32;
    Protocol: Int32;
    Rest: array[0..31] of Byte;
  end;
  TPollFd = record
    Fd: Int32;
    Events: Int16;
    REvents: Int16;
  end;

function IPv4(A, B, C, D: Byte): UInt32;
begin
  { network byte order: a.b.c.d on the wire == a | b<<8 | c<<16 | d<<24 as a
    little-endian UInt32 (verified: IPv4(127,0,0,1) = INADDR_LOOPBACK). }
  Result := UInt32(A) or (UInt32(B) shl 8) or (UInt32(C) shl 16) or (UInt32(D) shl 24);
end;

function ParseIPv4(const AText: string; out AAddr: UInt32): Boolean;
var
  Octets: array[0..3] of Int32;
  OctIdx, Val, Digits, I, N: Int;
  Ch: Byte;
begin
  Result := False;
  AAddr := 0;
  OctIdx := 0;
  Val := 0;
  Digits := 0;
  N := Length(AText);
  for I := 0 to N - 1 do
  begin
    Ch := Byte(AText[I]);
    if (Ch >= 48) and (Ch <= 57) then          { 0-9 }
    begin
      Val := Val * 10 + (Ch - 48);
      Digits := Digits + 1;
      if Val > 255 then Exit;
    end
    else if Ch = 46 then                        { '.' }
    begin
      if (Digits = 0) or (OctIdx >= 3) then Exit;
      Octets[OctIdx] := Val;
      OctIdx := OctIdx + 1;
      Val := 0;
      Digits := 0;
    end
    else
      Exit;                                      { invalid character }
  end;
  if (Digits = 0) or (OctIdx <> 3) then Exit;    { need exactly four octets }
  Octets[3] := Val;
  AAddr := IPv4(Octets[0], Octets[1], Octets[2], Octets[3]);
  Result := True;
end;

procedure FillSockAddr(var AAddr: TSockAddrIn; AIp: UInt32; APort: UInt16);
begin
  _SockAddrIn4Fill(@AAddr, Htons(APort), AIp);
end;

function TcpListen(AAddr: UInt32; APort: UInt16; ABacklog: Int): Int;
var
  Fd, One: Int;
  SA: TSockAddrIn;
begin
  Fd := Socket(AF_INET, SOCK_STREAM, 0);
  if Fd < 0 then
  begin
    Result := -1;
    Exit;
  end;
  SuppressSigPipe(Fd);

  One := 1;
  SetSockOpt(Fd, SOL_SOCKET(), SO_REUSEADDR(), @One, 4);

  FillSockAddr(SA, AAddr, APort);
  if Bind(Fd, @SA, 16) <> 0 then
  begin
    CloseSocket(Fd);
    Result := -1;
    Exit;
  end;
  if Listen(Fd, ABacklog) <> 0 then
  begin
    CloseSocket(Fd);
    Result := -1;
    Exit;
  end;
  Result := Fd;
end;

function TcpListenLocal(APort: UInt16; ABacklog: Int): Int;
begin
  Result := TcpListen(INADDR_LOOPBACK, APort, ABacklog);
end;

function TcpListenReusePort(AAddr: UInt32; APort: UInt16; ABacklog: Int): Int;
var
  Fd, One: Int;
  SA: TSockAddrIn;
begin
  Fd := Socket(AF_INET, SOCK_STREAM, 0);
  if Fd < 0 then
  begin
    Result := -1;
    Exit;
  end;
  SuppressSigPipe(Fd);

  One := 1;
  SetSockOpt(Fd, SOL_SOCKET(), SO_REUSEADDR(), @One, 4);
  SetSockOpt(Fd, SOL_SOCKET(), SO_REUSEPORT(), @One, 4);

  FillSockAddr(SA, AAddr, APort);
  if Bind(Fd, @SA, 16) <> 0 then
  begin
    CloseSocket(Fd);
    Result := -1;
    Exit;
  end;
  if Listen(Fd, ABacklog) <> 0 then
  begin
    CloseSocket(Fd);
    Result := -1;
    Exit;
  end;
  Result := Fd;
end;

function TcpListenEphemeral(AAddr: UInt32; ABacklog: Int; out APort: UInt16): Int;
var
  Fd, One: Int;
  SA: TSockAddrIn;
  Bound: TSockAddrIn;
  Len: Int;
begin
  APort := 0;
  Fd := Socket(AF_INET, SOCK_STREAM, 0);
  if Fd < 0 then
  begin
    Result := -1;
    Exit;
  end;
  SuppressSigPipe(Fd);

  One := 1;
  SetSockOpt(Fd, SOL_SOCKET(), SO_REUSEADDR(), @One, 4);

  FillSockAddr(SA, AAddr, 0);            { port 0 => OS picks an ephemeral port }
  if Bind(Fd, @SA, 16) <> 0 then
  begin
    CloseSocket(Fd);
    Result := -1;
    Exit;
  end;
  if Listen(Fd, ABacklog) <> 0 then
  begin
    CloseSocket(Fd);
    Result := -1;
    Exit;
  end;
  { read back the actual port the kernel assigned }
  Len := 16;
  if GetSockName(Fd, @Bound, @Len) <> 0 then
  begin
    CloseSocket(Fd);
    Result := -1;
    Exit;
  end;
  APort := Ntohs(Bound.sin_port);
  Result := Fd;
end;

function TcpConnect(AAddr: UInt32; APort: UInt16): Int;
var
  Fd: Int;
  SA: TSockAddrIn;
begin
  Fd := Socket(AF_INET, SOCK_STREAM, 0);
  if Fd < 0 then
  begin
    Result := -1;
    Exit;
  end;
  SuppressSigPipe(Fd);
  FillSockAddr(SA, AAddr, APort);
  if Connect(Fd, @SA, 16) <> 0 then
  begin
    CloseSocket(Fd);
    Result := -1;
    Exit;
  end;
  Result := Fd;
end;

function TcpConnectLocal(APort: UInt16): Int;
begin
  Result := TcpConnect(INADDR_LOOPBACK, APort);
end;

function AcceptConn(AListenFd: Int): Int;
begin
  Result := Accept(AListenFd, nil, nil);
  if Result >= 0 then
  begin
    MakeBlocking(Result);
    SuppressSigPipe(Result);
  end;
end;

function RecvString(AFd: Int; AMaxBytes: Int): string;
var
  Buf: Pointer;
  N: Int64;
begin
  if AMaxBytes <= 0 then
  begin
    Result := '';
    Exit;
  end;
  Buf := GetMem(AMaxBytes);
  N := Recv(AFd, Buf, AMaxBytes, 0);
  if N > 0 then
    Result := BytesToString(Buf, Int32(N))
  else
    Result := '';
  FreeMem(Buf);
end;

procedure Close(AFd: Int);
begin
  CloseSocket(AFd);
end;

procedure MakeNonBlocking(AFd: Int);
var
  Flags: Int;
begin
  if AFd < 0 then
    Exit;
  { Add the bit to the existing status flags rather than replacing them. }
  Flags := c_fcntl(AFd, F_GETFL);
  if Flags < 0 then
    Flags := 0;
  c_fcntl(AFd, F_SETFL, Flags or _ONonBlock());
end;

procedure MakeBlocking(AFd: Int);
var
  Flags: Int;
begin
  if AFd < 0 then
    Exit;
  Flags := c_fcntl(AFd, F_GETFL);
  if (Flags >= 0) and ((Flags and _ONonBlock()) <> 0) then
    c_fcntl(AFd, F_SETFL, Flags and (not _ONonBlock()));
end;

function IsNonBlocking(AFd: Int): Boolean;
var
  Flags: Int;
begin
  Flags := c_fcntl(AFd, F_GETFL);
  Result := (Flags >= 0) and ((Flags and _ONonBlock()) <> 0);
end;

function SendAll(AFd: Int; const S: string): Boolean;
var
  Total: Int;
  N: Int64;
  P: PChar;
  Restore: Boolean;
begin
  Total := Length(S);
  if Total = 0 then
  begin
    Result := True;
    Exit;
  end;
  P := PChar(S);
  Restore := False;
  Result := True;
  while Total > 0 do
  begin
    N := Send(AFd, P, Total, MSG_NOSIGNAL());
    if N > 0 then
    begin
      P := P + N;
      Total := Total - Int32(N);
    end
    else if Interrupted(N) then
      Continue
    else if WouldBlock(N) then
    begin
      { A full send buffer on a non-blocking socket means "not yet", not
        failure.  Wait for room by finishing the send in blocking mode -- the
        same fallback async.io's FiberSendT uses outside a fiber -- and put
        the caller's mode back afterwards. }
      MakeBlocking(AFd);
      Restore := True;
    end
    else
    begin
      Result := False;
      Break;
    end;
  end;
  if Restore then
    MakeNonBlocking(AFd);
end;

function BytesToString(ABuf: Pointer; ACount: Int): string;
var
  P: PChar;
  I: Int;
  SB: TStringBuilder;
begin
  if ACount <= 0 then
  begin
    Result := '';
    Exit;
  end;
  P := ABuf;
  SB := TStringBuilder.Create();
  for I := 0 to ACount - 1 do
    SB.AppendByte(Byte(P[I]));
  Result := SB.ToString();
  SB.Free();
end;

procedure SuppressSigPipe(AFd: Int);
var
  One: Int;
begin
  if (AFd >= 0) and (SO_NOSIGPIPE() <> 0) then
  begin
    One := 1;
    SetSockOpt(AFd, SOL_SOCKET(), SO_NOSIGPIPE(), @One, 4);
  end;
end;

procedure IgnoreSigPipe;
begin
  c_signal(SIGPIPE, Pointer(SIG_IGN));
end;


function ResolveHost(const AHost: string; APort: UInt16): TResolvedAddrs;
var
  Host, Svc: string;
  Hints: TAddrInfoHints;
  Res, Info, AddrPtr: Pointer;
  Rc, N, Len: Int;
  P: PChar;
begin
  SetLength(Result, 0);
  Host := AHost;
  if (Length(Host) >= 2) and (Host[0] = '[') and (Host[Length(Host) - 1] = ']') then
    Host := Copy(Host, 1, Length(Host) - 2);
  if Host = '' then
    Exit;
  Svc := IntToStr(APort);
  Hints.Flags := _AiAddrConfig();
  Hints.Family := AF_UNSPEC;
  Hints.SockType := SOCK_STREAM;
  Res := nil;
  Rc := c_getaddrinfo(PChar(Host), PChar(Svc), @Hints, @Res);
  if (Rc <> 0) or (Res = nil) then
    Exit;
  N := 0;
  Info := Res;
  while Info <> nil do
  begin
    P := PChar(Info);
    Len := PInt32Val(P + AI_ADDRLEN_OFS)^;
    AddrPtr := PPointerVal(P + _AddrInfoAddrOffset())^;
    if (AddrPtr <> nil) and (Len > 0) then
    begin
      SetLength(Result, N + 1);
      Result[N].Family := PInt32Val(P + AI_FAMILY_OFS)^;
      Result[N].SockType := PInt32Val(P + AI_SOCKTYPE_OFS)^;
      Result[N].Protocol := PInt32Val(P + AI_PROTOCOL_OFS)^;
      Result[N].Addr := BytesToString(AddrPtr, Len);
      N := N + 1;
    end;
    Info := PPointerVal(P + AI_NEXT_OFS)^;
  end;
  c_freeaddrinfo(Res);
end;

function WaitFd(AFd: Int; AForWrite: Boolean; ATimeoutMs: Int64): Int;
var
  Pfd: TPollFd;
  Tmo: Int32;
begin
  Pfd.Fd := AFd;
  if AForWrite then
    Pfd.Events := POLLOUT
  else
    Pfd.Events := POLLIN;
  if ATimeoutMs <= 0 then
    Tmo := -1
  else if ATimeoutMs > High(Int32) then
    Tmo := High(Int32)
  else
    Tmo := Int32(ATimeoutMs);
  while True do
  begin
    Pfd.REvents := 0;
    Result := c_poll(@Pfd, 1, Tmo);
    if (Result < 0) and Interrupted(Result) then
      Continue;                    { EINTR: wait again }
    if Result > 0 then
      Result := 1;
    Exit;
  end;
end;

end.
