{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for THttpFiberServer (docs/async-networking-design.adoc, [#components]):
  the rewritten fiber-per-connection HTTP server on the single-worker scheduler,
  reusing the baseline ParseRequest / IRequestHandler contract.

    * TestFiberHttpGet        — one client fiber GETs and reads the body back.
    * TestFiberHttpKeepAlive  — one connection serves two sequential requests
                                (HTTP/1.1 keep-alive on the connection fiber).
    * TestFiberHttpConcurrent — N client fibers each GET and get correct bodies.

  A tiny HTTP client is built inline on Net.Tcp (no Net.Http.Client yet).

  NATIVE BACKEND ONLY.  Self-registers via the initialization section. }

unit HttpFiber.Tests;

interface

uses
  blaise.testing, SysUtils, StrUtils, Net.Http.Server, Net.Tcp, async.fibers;

type
  THttpFiberTests = class(TTestCase)
  published
    procedure TestFiberHttpGet;
    procedure TestFiberHttpKeepAlive;
    procedure TestFiberHttpConcurrent;
    { CI-sized proxy for the C10k concurrency claim: N client fibers each open
      their own connection and GET concurrently; the fiber-per-connection server
      must serve ALL of them with zero errors on one worker.  The full numbers
      come from the standalone benchmark program (bench_async_http). }
    procedure TestFiberHttpHighConcurrency;
    { A body far larger than a socket send buffer: the connection is
      non-blocking by design, so every partial write and EAGAIN must be
      carried through to the last byte. }
    procedure TestFiberHttpLargeBody;
    { GH #280: head and body went out in two writes, and the second waited
      for the peer's delayed acknowledgement of the first, about 40 ms }
    procedure TestFiberHttpSequentialRequestsAreFast;
    { an HTTP/1.0 client reads until the server closes: it was kept waiting
      on a connection it had not asked to keep }
    procedure TestFiberHttp10_ClosesUnlessAsked;
    { the body was not read: it was lost, or taken for the next request }
    procedure TestFiberHttpBody_ContentLength;
    procedure TestFiberHttpBody_Chunked;
    procedure TestFiberHttpBody_LargeArrivesWhole;
    procedure TestFiberHttpBody_ExpectContinue;
    procedure TestFiberHttpBody_Refused;
    { requests sent together, without waiting for the answers }
    procedure TestFiberHttpPipelined;
  end;

  { Answers with the method, path, body length and body it was given. }
  TEchoBodyHandler = class(IRequestHandler)
    procedure Handle(ARequest: THttpRequest; AResponse: THttpResponse);
  end;

  { Serves a fixed body, whatever the request. }
  TBigBodyHandler = class(IRequestHandler)
  private
    FBody: string;
  public
    constructor Create(const ABody: string);
    procedure Handle(ARequest: THttpRequest; AResponse: THttpResponse);
  end;

  { Echoes the request path in the body, so a client can verify per-request
    routing under concurrency. }
  TPathHandler = class(IRequestHandler)
    procedure Handle(ARequest: THttpRequest; AResponse: THttpResponse);
  end;

implementation

{ ---- fd-limit (RLIMIT_NOFILE) probe + raise -------------------------------
  The high-concurrency test opens ~2 fds per client (a client socket + its
  server-accepted peer) plus the listener, so N concurrent clients need roughly
  2*N + slack file descriptors.  Under the common default soft limit of 1024
  that structurally cannot complete: the excess clients sit in SYN-SENT forever
  and the test deadlocks (GH #189).  Raise the soft limit toward the hard limit
  first; if it still can't cover the desired N, the caller scales N down so the
  test stays meaningful without depending on an unstated host limit. }
type
  TRLimit = record
    RlimCur: UInt64;
    RlimMax: UInt64;
  end;

function c_setrlimit(AResource: Int32; ARlim: Pointer): Int32;
  external name 'setrlimit';
function c_getrlimit(AResource: Int32; ARlim: Pointer): Int32;
  external name 'getrlimit';

const
  { The RESOURCE number differs per OS: Linux x86_64 = 7, FreeBSD = 8.  The
    getrlimit/setrlimit externals bind libc on the dynamic Linux path and the
    runtime.syscall leaves on freestanding builds (FreeBSD, --static). }
  {$IFDEF FREEBSD}
  RLIMIT_NOFILE = 8;
  {$ELSE}
  RLIMIT_NOFILE = 7;
  {$ENDIF}

{ Raise the soft NOFILE limit toward the hard limit (or ADesired, whichever is
  smaller) and return the resulting soft limit (0 on failure). }
function RaiseFdLimit(ADesired: UInt64): UInt64;
var
  Rl: TRLimit;
begin
  if c_getrlimit(RLIMIT_NOFILE, @Rl) <> 0 then
    Exit(0);
  if ADesired > Rl.RlimMax then
    Rl.RlimCur := Rl.RlimMax
  else
    Rl.RlimCur := ADesired;
  c_setrlimit(RLIMIT_NOFILE, @Rl);
  if c_getrlimit(RLIMIT_NOFILE, @Rl) <> 0 then
    Exit(0);
  Result := Rl.RlimCur;
end;

procedure TPathHandler.Handle(ARequest: THttpRequest; AResponse: THttpResponse);
begin
  AResponse.SetText(200, 'text/plain', 'path=' + ARequest.Path);
end;

constructor TBigBodyHandler.Create(const ABody: string);
begin
  FBody := ABody;
end;

procedure TBigBodyHandler.Handle(ARequest: THttpRequest; AResponse: THttpResponse);
begin
  AResponse.SetText(200, 'application/octet-stream', FBody);
end;

{ --- a tiny fiber HTTP client over Net.Tcp --------------------------------- }

{ Send one GET on an already-open connection and return the response body
  (everything after the CRLFCRLF head).  Reads the head, parses Content-Length,
  then reads exactly that many body bytes. }
function HttpGetOnConn(AConn: TTcpConn; const APath: string; AKeepAlive: Boolean): string;
var
  Req, Head, Acc, Chunk, Lower, Line: string;
  ConnHdr: string;
  Sep, ClPos, Eol, CLen, HeadLen, BodyHave: Int;
begin
  Result := '';
  if AKeepAlive then
    ConnHdr := 'keep-alive'
  else
    ConnHdr := 'close';
  Req := 'GET ' + APath + ' HTTP/1.1'#13#10 +
         'Host: localhost'#13#10 +
         'Connection: ' + ConnHdr + #13#10 +
         #13#10;
  if not AConn.Write(Req) then
    Exit;

  { Read until the head terminator. }
  Acc := '';
  Sep := -1;
  while True do
  begin
    Sep := PosEx(#13#10#13#10, Acc, 0);
    if Sep >= 0 then
      Break;
    Chunk := AConn.Read(4096);
    if Chunk = '' then
      Break;
    Acc := Acc + Chunk;
  end;
  if Sep < 0 then
    Exit;

  HeadLen := Sep + 4;
  Head := Copy(Acc, 0, Sep);

  { Find Content-Length. }
  CLen := 0;
  Lower := LowerCase(Head);
  ClPos := PosEx('content-length:', Lower, 0);
  if ClPos >= 0 then
  begin
    Eol := PosEx(#13#10, Head, ClPos);
    if Eol < 0 then
      Eol := Length(Head);
    Line := Trim(Copy(Head, ClPos + 15, Eol - (ClPos + 15)));
    if Line <> '' then
      CLen := StrToInt(Line);
  end;

  { Body bytes already read past the head. }
  BodyHave := Length(Acc) - HeadLen;
  Result := Copy(Acc, HeadLen, BodyHave);
  while Length(Result) < CLen do
  begin
    Chunk := AConn.Read(CLen - Length(Result));
    if Chunk = '' then
      Break;
    Result := Result + Chunk;
  end;
end;

{ --- fixture state (single-worker scheduler is serial) --------------------- }

var
  GHttpServer: THttpFiberServer;
  GHandler: IRequestHandler;
  GPort: UInt16;
  GResult: string;
  GDone: Int;
  GExpected: Int;

procedure HttpServerFiber(AArg: Pointer);
begin
  GHttpServer.Serve(GHandler);
end;

procedure OneGetClientFiber(AArg: Pointer);
var
  Cli: TTcpClient;
  Conn: TTcpConn;
  Id: Int;
  Body: string;
begin
  Id := Int32(AArg);
  FiberSleep(2);
  Cli := TTcpClient.Create();
  Conn := Cli.Connect('127.0.0.1', GPort);
  Cli.Free();
  if Conn = nil then
  begin
    GResult := GResult + 'connfail ';
    GDone := GDone + 1;
    if GDone >= GExpected then GHttpServer.Stop();
    Exit;
  end;
  Body := HttpGetOnConn(Conn, '/p' + IntToStr(Id), False);
  GResult := GResult + Body + ' ';
  Conn.Free();
  GDone := GDone + 1;
  if GDone >= GExpected then
    GHttpServer.Stop();
end;

{ Keep-alive client: two requests on ONE connection. }
procedure KeepAliveClientFiber(AArg: Pointer);
var
  Cli: TTcpClient;
  Conn: TTcpConn;
  B1, B2: string;
begin
  FiberSleep(2);
  Cli := TTcpClient.Create();
  Conn := Cli.Connect('127.0.0.1', GPort);
  Cli.Free();
  if Conn = nil then
  begin
    GResult := 'connfail';
    GHttpServer.Stop();
    Exit;
  end;
  B1 := HttpGetOnConn(Conn, '/first', True);
  B2 := HttpGetOnConn(Conn, '/second', False);
  GResult := B1 + '|' + B2;
  Conn.Free();
  GHttpServer.Stop();
end;

procedure BigBodyClientFiber(AArg: Pointer);
var
  Cli: TTcpClient;
  Conn: TTcpConn;
begin
  FiberSleep(2);
  Cli := TTcpClient.Create();
  Conn := Cli.Connect('127.0.0.1', GPort);
  Cli.Free();
  if Conn <> nil then
  begin
    GResult := HttpGetOnConn(Conn, '/big', False);
    Conn.Free();
  end;
  GHttpServer.Stop();
end;

procedure THttpFiberTests.TestFiberHttpGet;
const
  PORT = 29411;
begin
  GHttpServer := THttpFiberServer.Create(PORT);
  AssertTrue('http server start', GHttpServer.Start());
  GHandler := TPathHandler.Create();
  GPort := PORT;
  GResult := '';
  GDone := 0;
  GExpected := 1;

  SpawnFiber(@HttpServerFiber, nil);
  SpawnFiber(@OneGetClientFiber, Pointer(0));
  RunScheduler();

  AssertEquals('GET returns the routed body', 'path=/p0 ', GResult);
  ResetScheduler();
  GHttpServer.Free();
  GHandler := nil;
end;

procedure THttpFiberTests.TestFiberHttpKeepAlive;
const
  PORT = 29412;
begin
  GHttpServer := THttpFiberServer.Create(PORT);
  AssertTrue('http server start', GHttpServer.Start());
  GHandler := TPathHandler.Create();
  GPort := PORT;
  GResult := '';

  SpawnFiber(@HttpServerFiber, nil);
  SpawnFiber(@KeepAliveClientFiber, nil);
  RunScheduler();

  AssertEquals('two requests served on one keep-alive connection',
    'path=/first|path=/second', GResult);
  ResetScheduler();
  GHttpServer.Free();
  GHandler := nil;
end;

procedure THttpFiberTests.TestFiberHttpConcurrent;
const
  PORT = 29413;
  NCLIENTS = 12;
var
  I, Cnt: Int;
begin
  GHttpServer := THttpFiberServer.Create(PORT);
  AssertTrue('http server start', GHttpServer.Start());
  GHandler := TPathHandler.Create();
  GPort := PORT;
  GResult := '';
  GDone := 0;
  GExpected := NCLIENTS;

  SpawnFiber(@HttpServerFiber, nil);
  for I := 0 to NCLIENTS - 1 do
    SpawnFiber(@OneGetClientFiber, Pointer(I));
  RunScheduler();

  for I := 0 to NCLIENTS - 1 do
    AssertTrue('client ' + IntToStr(I) + ' got its body',
      Pos('path=/p' + IntToStr(I) + ' ', GResult) >= 0);
  Cnt := 0;
  for I := 0 to Length(GResult) - 1 do
    if Byte(GResult[I]) = 32 then
      Cnt := Cnt + 1;
  AssertEquals('exactly NCLIENTS bodies returned', NCLIENTS, Cnt);
  ResetScheduler();
  GHttpServer.Free();
  GHandler := nil;
end;

{ High-concurrency client: connect, GET, verify a 200 body, tally; stop the
  server when the last of GExpected finishes.  Uses a shared success counter so
  a single mismatch fails the test. }
const
  { Thousands of simultaneous connects overrun the listener's pending-connection
    queue.  Its depth is not ours to choose: listen(2)'s backlog is clamped to
    kern.ipc.soacceptqueue (FreeBSD) / net.core.somaxconn (Linux), 128 by
    default, and the server fiber cannot drain any of it until the scheduler
    resumes it — by which time the whole burst has already landed.

    What the kernel does with the overflow differs, and FreeBSD's variant does
    NOT show up as a failed connect:

      Linux   drops the SYN.  The client retransmits until a slot frees, so
              connect(2) merely takes longer and the retry is invisible.
      FreeBSD completes the handshake in the syncache FIRST and only then finds
              the queue full, so sonewconn drops an already-established socket.
              The client's connect(2) has already SUCCEEDED; its GET then goes
              to a destroyed PCB, comes back RST, and reads as an EMPTY reply.
              Confirmed in the kernel log during a failing run:
                sonewconn: ... 127.0.0.1:29414 ... Listen queue overflow:
                193 already in queue awaiting acceptance
              193 being the ceiling FreeBSD applies to a 128-deep backlog.

    So the retry has to span the whole exchange, not just the connect: on
    FreeBSD an overflowed connection is indistinguishable from a healthy one
    until the response comes back empty.  Retrying is the portable spelling of
    the retransmit Linux performs in-kernel, and is what any real load
    generator does against a saturated listener.

    It lives in this test client rather than in TTcpClient/HttpGetOnConn
    because a library must not silently paper over a refused or reset
    connection — for ordinary callers a closed port has to stay an error. }
  ATTEMPT_LIMIT    = 200;
  RETRY_BACKOFF_MS = 5;
  WANT_BODY        = 'path=/x';

var
  GHcOk: Int;

procedure HcClientFiber(AArg: Pointer);
var
  Cli: TTcpClient;
  Conn: TTcpConn;
  Body: string;
  Attempt: Int;
begin
  FiberSleep(2);
  Body := '';
  Attempt := 0;
  while (Body <> WANT_BODY) and (Attempt < ATTEMPT_LIMIT) do
  begin
    Cli := TTcpClient.Create();
    Conn := Cli.Connect('127.0.0.1', GPort);
    Cli.Free();
    if Conn <> nil then
    begin
      Body := HttpGetOnConn(Conn, '/x', False);
      Conn.Free();
    end;
    if Body <> WANT_BODY then
      FiberSleep(RETRY_BACKOFF_MS);
    Attempt := Attempt + 1;
  end;
  if Body = WANT_BODY then
    GHcOk := GHcOk + 1;
  GDone := GDone + 1;
  if GDone >= GExpected then
    GHttpServer.Stop();
end;

procedure THttpFiberTests.TestFiberHttpHighConcurrency;
const
  PORT = 29414;
  WANT = 2000;        { the C10k-proxy target when the fd budget allows it }
  FLOOR = 200;        { still a meaningful concurrency test below this }
  RESERVE = 40;       { listener + stdio + RTL fds held aside }
var
  I, NClients: Int;
  SoftLimit, Budget: UInt64;
begin
  { Each client holds ~2 fds concurrently (its own socket + the server-accepted
    peer).  Raise the soft NOFILE limit toward what WANT needs, then size the
    client count to whatever the resulting limit actually permits — never demand
    more fds than exist, which would deadlock (GH #189). }
  SoftLimit := RaiseFdLimit(2 * WANT + RESERVE + 100);
  if SoftLimit = 0 then
  begin
    Ignore('getrlimit unavailable — cannot size the fd budget');
    Exit;
  end;
  Budget := 0;
  if SoftLimit > RESERVE then
    Budget := (SoftLimit - RESERVE) div 2;   { fds per client ~= 2 }
  if Budget >= WANT then
    NClients := WANT
  else
    NClients := Int32(Budget);
  if NClients < FLOOR then
  begin
    Ignore('fd limit too low for a meaningful concurrency run (soft='
      + IntToStr(Int64(SoftLimit)) + ')');
    Exit;
  end;

  GHttpServer := THttpFiberServer.Create(PORT);
  AssertTrue('http server start', GHttpServer.Start());
  GHandler := TPathHandler.Create();
  GPort := PORT;
  GDone := 0;
  GHcOk := 0;
  GExpected := NClients;

  SpawnFiber(@HttpServerFiber, nil);
  for I := 0 to NClients - 1 do
    SpawnFiber(@HcClientFiber, Pointer(I));
  RunScheduler();

  AssertEquals('every one of the concurrent client fibers got a correct 200',
    NClients, GHcOk);
  ResetScheduler();
  GHttpServer.Free();
  GHandler := nil;
end;

procedure THttpFiberTests.TestFiberHttpLargeBody;
const
  PORT = 29415;
  SIZE = 1024 * 1024 + 4321;
var
  SB: TStringBuilder;
  Body: string;
  I: Int;
begin
  SB := TStringBuilder.Create();
  for I := 0 to SIZE - 1 do
    SB.AppendByte(Byte((I * 7 + I div 251) mod 256));
  Body := SB.ToString();
  SB.Free();

  GHttpServer := THttpFiberServer.Create(PORT);
  AssertTrue('http server start', GHttpServer.Start());
  GHandler := TBigBodyHandler.Create(Body);
  GPort := PORT;
  GResult := '';

  SpawnFiber(@HttpServerFiber, nil);
  SpawnFiber(@BigBodyClientFiber, nil);
  RunScheduler();

  AssertEquals('every body byte arrives', SIZE, Length(GResult));
  AssertTrue('body intact', GResult = Body);
  ResetScheduler();
  GHttpServer.Free();
  GHandler := nil;
end;

{ --- one connection, raw requests ------------------------------------------- }

var
  GRawRequest: string;
  GRawRounds: Int;
  GRawElapsedNs: Int64;

{ Sends GRawRequest GRawRounds times on one connection, reading one response
  after each; then collects whatever is left until the server closes. }
procedure SequentialClientFiber(AArg: Pointer);
var
  Cli: TTcpClient;
  Conn: TTcpConn;
  I: Int;
  Started: Int64;
begin
  FiberSleep(2);
  Cli := TTcpClient.Create();
  Conn := Cli.Connect('127.0.0.1', GPort);
  if Conn <> nil then
  begin
    Started := MonotonicNowNs();
    for I := 1 to GRawRounds do
      GResult := HttpGetOnConn(Conn, '/r' + IntToStr(I), I < GRawRounds);
    GRawElapsedNs := MonotonicNowNs() - Started;
    Conn.Free();
  end;
  GHttpServer.Stop();
end;

procedure THttpFiberTests.TestFiberHttpSequentialRequestsAreFast;
const
  PORT = 29417;
begin
  GHttpServer := THttpFiberServer.Create(PORT);
  AssertTrue('http server start', GHttpServer.Start());
  GHandler := TPathHandler.Create();
  GPort := PORT;
  GResult := '';
  GRawRounds := 50;
  SpawnFiber(@HttpServerFiber, nil);
  SpawnFiber(@SequentialClientFiber, nil);
  RunScheduler();
  ResetScheduler();
  GHttpServer.Free();
  GHandler := nil;
  AssertEquals('the last body', 'path=/r50', GResult);
  { 50 delayed acknowledgements take 2 s }
  AssertTrue('50 requests took ' + IntToStr(GRawElapsedNs div 1000000) + ' ms',
    GRawElapsedNs < Int64(1000000000));
end;

{ Sends GRawRequest as it stands, then collects what the server sends until
  it closes, or stays silent for half a second. }
procedure RawClientFiber(AArg: Pointer);
var
  Cli: TTcpClient;
  Conn: TTcpConn;
  Chunk: string;
  Started: Int64;
begin
  FiberSleep(2);
  Cli := TTcpClient.Create();
  Conn := Cli.Connect('127.0.0.1', GPort);
  if Conn <> nil then
  begin
    Conn.ReadTimeoutMs := 500;
    Started := MonotonicNowNs();
    Conn.Write(GRawRequest);
    repeat
      Chunk := Conn.Read(65536);
      GResult := GResult + Chunk;
    until Chunk = '';
    GRawElapsedNs := MonotonicNowNs() - Started;
    Conn.Free();
  end;
  GHttpServer.Stop();
end;

{ Serve AHandler on APort to one RawClientFiber; returns what it received. }
function RawExchange(APort: UInt16; AHandler: IRequestHandler;
  const ARequest: string): string;
begin
  GHttpServer := THttpFiberServer.Create(APort);
  if not GHttpServer.Start() then
    Exit('cannot listen');
  GHandler := AHandler;
  GPort := APort;
  GResult := '';
  GRawRequest := ARequest;
  SpawnFiber(@HttpServerFiber, nil);
  SpawnFiber(@RawClientFiber, nil);
  RunScheduler();
  ResetScheduler();
  GHttpServer.Free();
  GHandler := nil;
  Result := GResult;
end;

procedure THttpFiberTests.TestFiberHttp10_ClosesUnlessAsked;
var
  Resp: string;
begin
  Resp := RawExchange(29418, TPathHandler.Create(), 'GET /old HTTP/1.0'#13#10#13#10);
  AssertTrue('served: ' + Resp, ContainsStr(Resp, 'path=/old'));
  AssertTrue('told of the close: ' + Resp, ContainsStr(Resp, 'Connection: close'));
  AssertTrue('closed at once', GRawElapsedNs < Int64(400000000));
  Resp := RawExchange(29419, TPathHandler.Create(),
    'GET /old HTTP/1.0'#13#10'connection: Keep-Alive'#13#10#13#10);
  AssertTrue('kept when asked: ' + Resp,
    ContainsStr(Resp, 'Connection: keep-alive'));
end;

{ --- request bodies --------------------------------------------------------- }

procedure TEchoBodyHandler.Handle(ARequest: THttpRequest; AResponse: THttpResponse);
var
  Shown: string;
begin
  Shown := ARequest.Body;
  if Length(Shown) > 100 then
    Shown := Copy(Shown, Length(Shown) - 4, 4);
  AResponse.SetText(200, 'text/plain', '<' + ARequest.Method + ' ' +
    ARequest.Path + ' ' + IntToStr(Length(ARequest.Body)) + ' ' + Shown + '>');
end;

procedure THttpFiberTests.TestFiberHttpBody_ContentLength;
var
  Resp: string;
begin
  Resp := RawExchange(29420, TEchoBodyHandler.Create(),
    'POST /a HTTP/1.1'#13#10'Content-Length: 11'#13#10#13#10'hello world' +
    'GET /b HTTP/1.1'#13#10'Connection: close'#13#10#13#10);
  AssertTrue('the body: ' + Resp, ContainsStr(Resp, '<POST /a 11 hello world>'));
  AssertTrue('the request after it: ' + Resp, ContainsStr(Resp, '<GET /b 0 >'));
end;

procedure THttpFiberTests.TestFiberHttpBody_Chunked;
var
  Resp: string;
begin
  Resp := RawExchange(29421, TEchoBodyHandler.Create(),
    'POST /c HTTP/1.1'#13#10'Transfer-Encoding: chunked'#13#10#13#10 +
    '5'#13#10'hello'#13#10'C;x=1'#13#10' wide, world'#13#10 +
    '0'#13#10'X-Trailer: t'#13#10#13#10 +
    'GET /b HTTP/1.1'#13#10'Connection: close'#13#10#13#10);
  AssertTrue('the body: ' + Resp,
    ContainsStr(Resp, '<POST /c 17 hello wide, world>'));
  AssertTrue('the request after it: ' + Resp, ContainsStr(Resp, '<GET /b 0 >'));
end;

procedure THttpFiberTests.TestFiberHttpBody_LargeArrivesWhole;
const
  SIZE = 3000000;
var
  Resp, Data: string;
begin
  Data := 'x';
  while Length(Data) < SIZE do
    Data := Data + Data;
  Resp := RawExchange(29422, TEchoBodyHandler.Create(),
    'PUT /big HTTP/1.1'#13#10'Connection: close'#13#10 +
    'Content-Length: ' + IntToStr(SIZE) + #13#10#13#10 +
    Copy(Data, 0, SIZE - 4) + 'tail');
  AssertTrue('every byte: ' + Resp,
    ContainsStr(Resp, '<PUT /big ' + IntToStr(SIZE) + ' tail>'));
end;

procedure THttpFiberTests.TestFiberHttpBody_ExpectContinue;
var
  Resp: string;
begin
  { The client waits for the go-ahead; this one never sends the body. }
  Resp := RawExchange(29423, TEchoBodyHandler.Create(),
    'POST /e HTTP/1.1'#13#10'Expect: 100-continue'#13#10 +
    'Content-Length: 5'#13#10#13#10);
  AssertEquals('told to go on', 'HTTP/1.1 100 Continue'#13#10#13#10, Resp);
end;

procedure THttpFiberTests.TestFiberHttpBody_Refused;
var
  Resp: string;
begin
  Resp := RawExchange(29424, TEchoBodyHandler.Create(),
    'POST /h HTTP/1.1'#13#10'Content-Length: 99999999999999999999'#13#10#13#10);
  AssertTrue('too large: ' + Resp, StartsStr('HTTP/1.1 413 ', Resp));
  AssertTrue('closed: ' + Resp, ContainsStr(Resp, 'Connection: close'));
  Resp := RawExchange(29425, TEchoBodyHandler.Create(),
    'POST /h HTTP/1.1'#13#10'Content-Length: -5'#13#10#13#10);
  AssertTrue('not a number: ' + Resp, StartsStr('HTTP/1.1 400 ', Resp));
  Resp := RawExchange(29426, TEchoBodyHandler.Create(),
    'POST /h HTTP/1.1'#13#10'Content-Length: 3'#13#10 +
    'Transfer-Encoding: chunked'#13#10#13#10);
  AssertTrue('ambiguous: ' + Resp, StartsStr('HTTP/1.1 400 ', Resp));
end;

procedure THttpFiberTests.TestFiberHttpPipelined;
var
  Resp: string;
begin
  Resp := RawExchange(29427, TPathHandler.Create(),
    'GET /one HTTP/1.1'#13#10#13#10'GET /two HTTP/1.1'#13#10#13#10 +
    'GET /three HTTP/1.1'#13#10'Connection: close'#13#10#13#10);
  AssertTrue('first: ' + Resp, ContainsStr(Resp, 'path=/one'));
  AssertTrue('second: ' + Resp, ContainsStr(Resp, 'path=/two'));
  AssertTrue('third: ' + Resp, ContainsStr(Resp, 'path=/three'));
end;

initialization
  RegisterTest(THttpFiberTests);

end.
