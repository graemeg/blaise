{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Blaise stdlib - a minimal single-threaded HTTP/1.1 server (no TLS).

  Connections are accepted and serviced one at a time.  A request is parsed
  into a THttpRequest; the application supplies an IRequestHandler whose Handle
  fills a THttpResponse.  Suitable for a local tool, an internal service, or a
  test fixture — not a high-concurrency front end.

  WebSocket upgrades are recognised automatically (cf. Net.WebSockets): when a
  request carries a Sec-WebSocket-Key the server completes the handshake, keeps
  the socket open, and tracks it.  Broadcast then pushes a text frame to every
  such socket — e.g. a live-reload or notification channel.

  The handler is passed as an interface PARAMETER (not stored as a field), to
  suit backends where an interface field called via Self is problematic. }

unit Net.Http.Server;

interface

uses
  Generics.Collections,
  Net.Tcp;

const
  { The longest request body, in bytes, a server accepts unless its
    MaxBodySize says otherwise. }
  DEFAULT_MAX_BODY_SIZE = 16 * 1024 * 1024;

type
  { A parsed HTTP request.  Query parameters are decoded into a name->value
    map; the first value wins on a repeated key. }
  THttpRequest = class
  public
    Method: string;     { GET, POST, ... }
    Path:   string;     { decoded path, e.g. /fruit/apple.html }
    Version: string;    { HTTP/1.1, HTTP/1.0; '' if the request named none }
    Query:  TOrderedDictionary<string, string>;
    RawHeaders: TList<string>;
    Body:   string;     { the request body as sent, '' if there was none }
    WebSocketKey: string;  { Sec-WebSocket-Key, '' if not an upgrade }
    constructor Create;
    destructor Destroy; override;
    function QueryParam(const AName: string): string;
    function IsWebSocketUpgrade: Boolean;
    { The value of the header AName (in any case), '' when absent.  The values
      of a header sent more than once are joined with a comma, which means the
      same. }
    function Header(const AName: string): string;
  end;

  { A response to send.  Body may be binary (treated as raw bytes). }
  THttpResponse = class
  public
    Status:      Int;
    ContentType: string;
    Body:        string;
    { Extra response headers, one 'Name: value' CRLF-terminated line each, in
      the order added.  Written after the default headers (Content-Type,
      Content-Length, Connection); use AddHeader rather than editing this. }
    ExtraHeaders: string;
    constructor Create;
    procedure SetText(AStatus: Int; const AContentType, ABody: string);
    { Append a response header, e.g. AddHeader('Cache-Control', 'no-cache').
      Content-Type, Content-Length and Connection are managed by the server —
      set the first through ContentType.  A name or value containing CR or LF
      is dropped, so a caller cannot inject headers or split the response. }
    procedure AddHeader(const AName, AValue: string);
  end;

  { The application implements this; the server calls Handle per request. }
  IRequestHandler = interface
    procedure Handle(ARequest: THttpRequest; AResponse: THttpResponse);
  end;

  THttpServer = class
  private
    FListenFd: Int;
    FPort:     Int;
    FRunning:  Boolean;
    { Connected WebSocket fds (upgraded connections kept open). }
    FWsClients: TList<Int>;
    FMaxBodySize: Int;
    procedure SendResponse(AConnFd: Int; AResp: THttpResponse);
    procedure DoWebSocketHandshake(AConnFd: Int; const AKey: string);
    procedure ServeConn(AConnFd: Int; AHandler: IRequestHandler);
  public
    constructor Create(APort: Int);
    destructor Destroy; override;
    { Bind + listen on 127.0.0.1:Port.  Returns False on failure. }
    function Start: Boolean;
    { Bind + listen on all interfaces (INADDR_ANY):Port.

      Separately named rather than a default or an optional argument to Create:
      binding 0.0.0.0 makes the server reachable from other machines, so a
      caller has to ask for that exposure by name.  Start stays loopback-only. }
    function StartAny: Boolean;
    { Bind + listen on AAddr:Port — the shared path Start and StartAny use.
      Public so a caller that already has a specific interface address can bind
      it directly, as TTcpServer.StartOn allows. }
    function StartOn(AAddr: UInt32): Boolean;
    { Put the listen socket into non-blocking mode so PollOnce never blocks. }
    procedure SetNonBlocking;
    { Accept and service the next connection, dispatching to AHandler.
      Blocks until a connection arrives. }
    procedure ServeOnce(AHandler: IRequestHandler);
    { Non-blocking variant: if a connection is pending, service it and return
      True; otherwise return False immediately. }
    function PollOnce(AHandler: IRequestHandler): Boolean;
    { Push a WebSocket text frame to every connected upgrade socket.  Dead
      sockets are dropped.  Use this for live-reload / push channels. }
    procedure Broadcast(const APayload: string);
    property Port: Int read FPort;
    { The longest request body accepted, in bytes; a longer one is answered
      with 413 and not read. }
    property MaxBodySize: Int read FMaxBodySize write FMaxBodySize;
  end;

  { A fiber-per-connection HTTP/1.1 server (design [#components], the rewritten
    Net.Http.Server that supersedes the one-at-a-time THttpServer above).  The
    accept loop runs on the fiber scheduler (via Net.Tcp.TTcpServer) spawning ONE
    handler fiber per connection; each connection fiber loops reading requests
    and honours HTTP/1.1 keep-alive until the client closes or a request asks to
    close.  It REUSES ParseRequest / THttpRequest / THttpResponse /
    IRequestHandler, so the SAME application handler works on both this server
    and the baseline THttpServer.

    Drive it from inside a fiber under a scheduler: create it, then spawn a fiber
    that calls Serve(handler); stop it with Stop from another fiber.  For the
    multicore per-worker-listener path, pass AReusePort=True and run one server
    per worker on the same port.

    NATIVE BACKEND ONLY (pulls in Net.Tcp -> async.io -> async.fibers). }
  THttpFiberServer = class
  private
    FPort: Int;
    FReusePort: Boolean;
    FServer: TTcpServer;       { ARC-owned; freed in Destroy }
    FMaxKeepAlive: Int;    { max requests served per connection (0 = no cap) }
    FMaxBodySize: Int;
  public
    constructor Create(APort: Int; AReusePort: Boolean = False);
    destructor Destroy; override;
    { Bind + listen on 127.0.0.1:Port.  Returns False on failure. }
    function Start: Boolean;
    { Bind + listen on all interfaces (INADDR_ANY):Port. }
    function StartAny: Boolean;
    { Run the accept loop, spawning a keep-alive handler fiber per connection.
      Returns when Stop is called.  Drive from inside a fiber. }
    procedure Serve(AHandler: IRequestHandler);
    { Stop the accept loop and close the listen socket. }
    procedure Stop;
    property Port: Int read FPort;
    property MaxKeepAlive: Int read FMaxKeepAlive write FMaxKeepAlive;
    { As THttpServer.MaxBodySize; set it before Serve. }
    property MaxBodySize: Int read FMaxBodySize write FMaxBodySize;
  end;

{ Parse a raw request head into a THttpRequest (caller owns the result).  The
  body is not looked at. }
function ParseRequest(const ARaw: string): THttpRequest;

{ Percent-decode a URL component. }
function UrlDecode(const S: string): string;

implementation

uses
  SysUtils,
  StrUtils,
  Net.Sockets,
  Net.WebSockets,
  Net.Tcp,
  async.fibers;

const
  RECV_BUF = 8192;
  MAX_HEAD_SIZE = 65536;

{ ---- private string helpers ---- }

function StripTrailingCR(const S: string): string;
begin
  if (Length(S) > 0) and (Byte(S[Length(S) - 1]) = 13) then   { trailing CR }
    Result := Copy(S, 0, Length(S) - 1)
  else
    Result := S;
end;

{ Split S on LF, stripping a trailing CR from each line (so CRLF and LF both
  work).  Caller owns the returned list. }
function HttpSplitLines(const S: string): TList<string>;
var
  I, N, Start: Int;
begin
  Result := TList<string>.Create();
  N := Length(S);
  Start := 0;
  I := 0;
  while I < N do
  begin
    if Byte(S[I]) = 10 then   { LF }
    begin
      Result.Add(StripTrailingCR(Copy(S, Start, I - Start)));
      Start := I + 1;
    end;
    I := I + 1;
  end;
  Result.Add(StripTrailingCR(Copy(S, Start, N - Start)));
end;

{ Split S on a single delimiter byte.  Caller owns the returned list. }
function HttpSplitChar(const S: string; ADelim: Byte): TList<string>;
var
  I, N, Start: Int;
begin
  Result := TList<string>.Create();
  N := Length(S);
  Start := 0;
  I := 0;
  while I < N do
  begin
    if Byte(S[I]) = ADelim then
    begin
      Result.Add(Copy(S, Start, I - Start));
      Start := I + 1;
    end;
    I := I + 1;
  end;
  Result.Add(Copy(S, Start, N - Start));
end;

{ ---- THttpRequest ---- }

constructor THttpRequest.Create;
begin
  Method := '';
  Path := '';
  Query := TOrderedDictionary<string, string>.Create();
  RawHeaders := TList<string>.Create();
  WebSocketKey := '';
end;

destructor THttpRequest.Destroy;
begin
  Query.Free();
  RawHeaders.Free();
  inherited Destroy();
end;

function THttpRequest.QueryParam(const AName: string): string;
begin
  if not Query.TryGetValue(AName, Result) then
    Result := '';
end;

function THttpRequest.IsWebSocketUpgrade: Boolean;
begin
  Result := WebSocketKey <> '';
end;

function THttpRequest.Header(const AName: string): string;
var
  I, Colon: Int;
  Line, Wanted: string;
begin
  Result := '';
  Wanted := LowerCase(AName);
  for I := 0 to RawHeaders.Count - 1 do
  begin
    Line := RawHeaders.Get(I);
    Colon := Pos(':', Line);
    if (Colon < 0) or (LowerCase(Copy(Line, 0, Colon)) <> Wanted) then
      Continue;
    if Result <> '' then
      Result := Result + ', ';
    Result := Result + Trim(Copy(Line, Colon + 1, Length(Line) - Colon - 1));
  end;
end;

{ ---- THttpResponse ---- }

constructor THttpResponse.Create;
begin
  Status := 200;
  ContentType := 'text/html; charset=utf-8';
  Body := '';
  ExtraHeaders := '';
end;

procedure THttpResponse.AddHeader(const AName, AValue: string);
begin
  if (Pos(#13, AName) > 0) or (Pos(#10, AName) > 0) or
     (Pos(#13, AValue) > 0) or (Pos(#10, AValue) > 0) then
    Exit;
  ExtraHeaders := ExtraHeaders + AName + ': ' + AValue + #13#10;
end;

procedure THttpResponse.SetText(AStatus: Int; const AContentType, ABody: string);
begin
  Status := AStatus;
  ContentType := AContentType;
  Body := ABody;
end;

{ ---- parsing ---- }

function HexVal(AByte: Byte): Int;
begin
  if (AByte >= 48) and (AByte <= 57) then Result := AByte - 48
  else if (AByte >= 65) and (AByte <= 70) then Result := AByte - 55
  else if (AByte >= 97) and (AByte <= 102) then Result := AByte - 87
  else Result := 0;
end;

function UrlDecode(const S: string): string;
var
  SB: TStringBuilder;
  I, N: Int;
  B: Byte;
begin
  SB := TStringBuilder.Create();
  N := Length(S);
  I := 0;
  while I < N do
  begin
    B := Byte(S[I]);
    if (B = 37) and (I + 2 < N) then   { '%' }
    begin
      SB.AppendByte(HexVal(Byte(S[I+1])) * 16 + HexVal(Byte(S[I+2])));
      I := I + 3;
    end
    else if B = 43 then                { '+' -> space }
    begin
      SB.AppendByte(32);
      I := I + 1;
    end
    else
    begin
      SB.AppendByte(B);
      I := I + 1;
    end;
  end;
  Result := SB.ToString();
  SB.Free();
end;

procedure ParseQuery(const AQueryStr: string; ADest: TOrderedDictionary<string, string>);
var
  Pairs: TList<string>;
  I, Eq: Int;
  Pair, Key, Val: string;
begin
  Pairs := HttpSplitChar(AQueryStr, 38);   { '&' }
  for I := 0 to Pairs.Count - 1 do
  begin
    Pair := Pairs.Get(I);
    if Pair = '' then
      Continue;
    Eq := PosEx('=', Pair, 0);
    if Eq < 0 then
    begin
      Key := UrlDecode(Pair);
      Val := '';
    end
    else
    begin
      Key := UrlDecode(Copy(Pair, 0, Eq));
      Val := UrlDecode(Copy(Pair, Eq + 1, Length(Pair) - Eq - 1));
    end;
    if not ADest.ContainsKey(Key) then
      ADest.Add(Key, Val);
  end;
  Pairs.Free();
end;

function ParseRequest(const ARaw: string): THttpRequest;
var
  Lines: TList<string>;
  ReqLine, Target, PathPart, QueryPart, Hdr, HdrLower: string;
  Parts: TList<string>;
  I, Q, Colon: Int;
begin
  Result := THttpRequest.Create();
  Lines := HttpSplitLines(ARaw);
  if Lines.Count = 0 then
  begin
    Lines.Free();
    Exit;
  end;

  ReqLine := Lines.Get(0);
  Parts := HttpSplitChar(ReqLine, 32);   { space }
  if Parts.Count >= 2 then
  begin
    Result.Method := Parts.Get(0);
    Target := Parts.Get(1);
  end;
  if Parts.Count >= 3 then
    Result.Version := Parts.Get(2);
  Parts.Free();

  { Split target into path and query. }
  Q := PosEx('?', Target, 0);
  if Q < 0 then
  begin
    PathPart := Target;
    QueryPart := '';
  end
  else
  begin
    PathPart := Copy(Target, 0, Q);
    QueryPart := Copy(Target, Q + 1, Length(Target) - Q - 1);
  end;
  Result.Path := UrlDecode(PathPart);
  if QueryPart <> '' then
    ParseQuery(QueryPart, Result.Query);

  { Headers. }
  for I := 1 to Lines.Count - 1 do
  begin
    Hdr := Lines.Get(I);
    if Trim(Hdr) = '' then
      Break;
    Result.RawHeaders.Add(Hdr);
    HdrLower := LowerCase(Hdr);
    if StartsStr('sec-websocket-key:', HdrLower) then
    begin
      Colon := PosEx(':', Hdr, 0);
      Result.WebSocketKey := Trim(Copy(Hdr, Colon + 1, Length(Hdr) - Colon - 1));
    end;
  end;

  Lines.Free();
end;

{ ---- reading requests ---- }

type
  { The connection a request is read from. }
  THttpStream = class
  public
    { The next bytes, '' once the peer has closed or failed. }
    function ReadMore: string; virtual; abstract;
    procedure Write(const AData: string); virtual; abstract;
  end;

  TFdHttpStream = class(THttpStream)
  public
    Fd: Int;
    function ReadMore: string; override;
    procedure Write(const AData: string); override;
  end;

  TConnHttpStream = class(THttpStream)
  public
    Conn: TTcpConn;
    function ReadMore: string; override;
    procedure Write(const AData: string); override;
  end;

  { Reads the requests of one connection, head and body.  What arrives past
    the end of one request is kept: it is the start of the next. }
  THttpRequestReader = class
  private
    FStream: THttpStream;
    FMaxBodySize: Int;
    FBuf: string;                 { received, not yet used }
    function Fill: Boolean;
    function ReadLine(AMaxLen: Int; out ALine: string): Boolean;
    function ReadExact(ACount: Int; out AData: string): Boolean;
    function ReadHead(out AHead: string): Int;
    function ReadChunked(out ABody: string): Int;
    function ReadBody(AReq: THttpRequest): Int;
  public
    constructor Create(AStream: THttpStream; AMaxBodySize: Int);
    { The next request, or nil: then AStatus is the error to answer before
      closing, or 0 when the peer closed and there is nothing to answer. }
    function Next(out AStatus: Int): THttpRequest;
  end;

const
  { What the Read functions below return besides an HTTP error status. }
  READ_CLOSED = 0;
  READ_OK = 200;

function TFdHttpStream.ReadMore: string;
begin
  Result := RecvString(Fd, RECV_BUF);
end;

procedure TFdHttpStream.Write(const AData: string);
begin
  SendAll(Fd, AData);
end;

function TConnHttpStream.ReadMore: string;
begin
  Result := Conn.Read(RECV_BUF);
end;

procedure TConnHttpStream.Write(const AData: string);
begin
  Conn.Write(AData);
end;

constructor THttpRequestReader.Create(AStream: THttpStream; AMaxBodySize: Int);
begin
  FStream := AStream;
  FMaxBodySize := AMaxBodySize;
end;

{ Receive more into FBuf; False once the peer has closed. }
function THttpRequestReader.Fill: Boolean;
var
  Chunk: string;
begin
  Chunk := FStream.ReadMore();
  FBuf := FBuf + Chunk;
  Result := Chunk <> '';
end;

{ One line without its line break.  False when the peer closes first or the
  line is longer than AMaxLen. }
function THttpRequestReader.ReadLine(AMaxLen: Int; out ALine: string): Boolean;
var
  Eol: Int;
begin
  Eol := Pos(#10, FBuf);
  while Eol < 0 do
  begin
    if (Length(FBuf) > AMaxLen) or not Self.Fill() then
      Exit(False);
    Eol := Pos(#10, FBuf);
  end;
  ALine := StripTrailingCR(Copy(FBuf, 0, Eol));
  FBuf := Copy(FBuf, Eol + 1, Length(FBuf) - Eol - 1);
  Result := True;
end;

function THttpRequestReader.ReadExact(ACount: Int; out AData: string): Boolean;
var
  SB: TStringBuilder;
  Have: Int;
begin
  { Not through FBuf: appending a large body to it piece by piece would copy
    it over and over. }
  SB := TStringBuilder.Create();
  Have := 0;
  while (Have + Length(FBuf) < ACount) do
  begin
    SB.Append(FBuf);
    Have := Have + Length(FBuf);
    FBuf := '';
    if not Self.Fill() then
      Exit(False);
  end;
  SB.Append(Copy(FBuf, 0, ACount - Have));
  FBuf := Copy(FBuf, ACount - Have, Length(FBuf) - (ACount - Have));
  AData := SB.ToString();
  Result := True;
end;

{ The head of the next request, up to the empty line that ends it. }
function THttpRequestReader.ReadHead(out AHead: string): Int;
var
  Skip, Sep, SepLen, Bare: Int;
begin
  { An empty line or two may precede a request (RFC 9112, 2.2). }
  while True do
  begin
    Skip := 0;
    while (Skip < Length(FBuf)) and
          ((Byte(FBuf[Skip]) = 13) or (Byte(FBuf[Skip]) = 10)) do
      Skip := Skip + 1;
    FBuf := Copy(FBuf, Skip, Length(FBuf) - Skip);
    if FBuf <> '' then
      Break;
    if not Self.Fill() then
      Exit(READ_CLOSED);
  end;
  while True do
  begin
    Sep := Pos(#13#10#13#10, FBuf);
    SepLen := 4;
    Bare := Pos(#10#10, FBuf);
    if (Bare >= 0) and ((Sep < 0) or (Bare < Sep)) then
    begin
      Sep := Bare;
      SepLen := 2;
    end;
    if Sep >= 0 then
      Break;
    if Length(FBuf) > MAX_HEAD_SIZE then
      Exit(431);
    if not Self.Fill() then
      Exit(READ_CLOSED);
  end;
  AHead := Copy(FBuf, 0, Sep + SepLen);
  FBuf := Copy(FBuf, Sep + SepLen, Length(FBuf) - Sep - SepLen);
  Result := READ_OK;
end;

{ The number S holds, digits of ABase only.  -1 when it is not one; a number
  above ALimit stops counting there and comes back as ALimit + 1. }
function ParseSize(const S: string; ABase, ALimit: Int): Int;
var
  I, Digit: Int;
  B: Byte;
begin
  if S = '' then
    Exit(-1);
  Result := 0;
  for I := 0 to Length(S) - 1 do
  begin
    B := Byte(S[I]);
    if (B >= 48) and (B <= 57) then
      Digit := B - 48
    else if (ABase = 16) and
            (((B >= 65) and (B <= 70)) or ((B >= 97) and (B <= 102))) then
      Digit := HexVal(B)
    else
      Exit(-1);
    if Result <= ALimit then
      Result := Result * ABase + Digit;
  end;
  if Result > ALimit then
    Result := ALimit + 1;
end;

{ A body in chunks: each a hexadecimal size, a line break, the data and a
  line break; size 0 ends them, then trailer lines up to an empty one. }
function THttpRequestReader.ReadChunked(out ABody: string): Int;
var
  SB: TStringBuilder;
  Line, Data: string;
  Semi, Size, Total: Int;
begin
  SB := TStringBuilder.Create();
  Total := 0;
  while True do
  begin
    if not Self.ReadLine(MAX_HEAD_SIZE, Line) then
      Exit(400);
    Semi := Pos(';', Line);              { a chunk extension: ignored }
    if Semi >= 0 then
      Line := Copy(Line, 0, Semi);
    Size := ParseSize(Trim(Line), 16, FMaxBodySize - Total);
    if Size < 0 then
      Exit(400);
    if Size > FMaxBodySize - Total then
      Exit(413);
    if Size = 0 then
      Break;
    if not Self.ReadExact(Size, Data) then
      Exit(READ_CLOSED);
    SB.Append(Data);
    Total := Total + Size;
    if not Self.ReadLine(2, Line) or (Line <> '') then
      Exit(400);
  end;
  repeat
    if not Self.ReadLine(MAX_HEAD_SIZE, Line) then
      Exit(400);
  until Line = '';
  ABody := SB.ToString();
  Result := READ_OK;
end;

function THttpRequestReader.ReadBody(AReq: THttpRequest): Int;
var
  Coding, LengthText: string;
  Size: Int;
begin
  Coding := LowerCase(AReq.Header('Transfer-Encoding'));
  LengthText := AReq.Header('Content-Length');
  Size := 0;
  if Coding <> '' then
  begin
    { Both headers at once are how requests are smuggled past a proxy that
      believes the other one. }
    if LengthText <> '' then
      Exit(400);
    if Coding <> 'chunked' then
      Exit(501);
  end
  else if LengthText <> '' then
  begin
    Size := ParseSize(LengthText, 10, FMaxBodySize);
    if Size < 0 then
      Exit(400);
    if Size > FMaxBodySize then
      Exit(413);
  end;
  if (Coding = '') and (Size = 0) then
    Exit(READ_OK);
  { The client may wait for a word before it sends a large body. }
  if (FBuf = '') and (LowerCase(AReq.Header('Expect')) = '100-continue') then
    FStream.Write('HTTP/1.1 100 Continue'#13#10#13#10);
  if Coding <> '' then
    Result := Self.ReadChunked(AReq.Body)
  else if Self.ReadExact(Size, AReq.Body) then
    Result := READ_OK
  else
    Result := READ_CLOSED;
end;

function THttpRequestReader.Next(out AStatus: Int): THttpRequest;
var
  Head: string;
  Req: THttpRequest;
begin
  Result := nil;
  AStatus := Self.ReadHead(Head);
  if AStatus <> READ_OK then
    Exit;
  Req := ParseRequest(Head);
  if (Req.Method = '') or (Req.Path = '') then
    AStatus := 400
  else
    AStatus := Self.ReadBody(Req);
  if AStatus = READ_OK then
    Result := Req;
end;

{ ---- THttpServer ---- }

constructor THttpServer.Create(APort: Int);
begin
  FPort := APort;
  FListenFd := -1;
  FRunning := False;
  FWsClients := TList<Int>.Create();
  FMaxBodySize := DEFAULT_MAX_BODY_SIZE;
end;

destructor THttpServer.Destroy;
begin
  if FListenFd >= 0 then
    Close(FListenFd);
  FWsClients.Free();
  inherited Destroy();
end;

function THttpServer.StartOn(AAddr: UInt32): Boolean;
begin
  { The one bind path; Start and StartAny differ only in the address they pass,
    so neither can drift from the other (this mirrors how TTcpServer factors
    Start / StartOn in net.tcp.pas). }
  FListenFd := TcpListen(AAddr, FPort, 64);
  Result := FListenFd >= 0;
  FRunning := Result;
end;

function THttpServer.Start: Boolean;
begin
  Result := Self.StartOn(INADDR_LOOPBACK);
end;

function THttpServer.StartAny: Boolean;
begin
  Result := Self.StartOn(INADDR_ANY);
end;

function StatusText(AStatus: Int): string;
begin
  if AStatus = 200 then Result := 'OK'
  else if AStatus = 400 then Result := 'Bad Request'
  else if AStatus = 404 then Result := 'Not Found'
  else if AStatus = 413 then Result := 'Content Too Large'
  else if AStatus = 431 then Result := 'Request Header Fields Too Large'
  else if AStatus = 500 then Result := 'Internal Server Error'
  else if AStatus = 501 then Result := 'Not Implemented'
  else Result := 'OK';
end;

{ The answer to a request that could not be read. }
function ErrorResponse(AStatus: Int): THttpResponse;
begin
  Result := THttpResponse.Create();
  Result.SetText(AStatus, 'text/plain; charset=utf-8', StatusText(AStatus));
end;

procedure THttpServer.SendResponse(AConnFd: Int; AResp: THttpResponse);
var
  Head: string;
begin
  Head := 'HTTP/1.1 ' + IntToStr(AResp.Status) + ' ' + StatusText(AResp.Status) + #13#10 +
          'Content-Type: ' + AResp.ContentType + #13#10 +
          'Content-Length: ' + IntToStr(Length(AResp.Body)) + #13#10 +
          'Connection: close' + #13#10 +
          AResp.ExtraHeaders +
          #13#10;
  { Head and body in ONE write: the kernel holds a small second segment back
    until the peer acknowledges the first, which it puts off by 40 ms or more
    (Nagle's algorithm against delayed acknowledgements).  A failed write
    means the peer is gone, and there is no one left to report to: ServeConn
    closes the fd next. }
  SendAll(AConnFd, Head + AResp.Body);
end;

procedure THttpServer.DoWebSocketHandshake(AConnFd: Int; const AKey: string);
var
  Head: string;
begin
  Head := 'HTTP/1.1 101 Switching Protocols' + #13#10 +
          'Upgrade: websocket' + #13#10 +
          'Connection: Upgrade' + #13#10 +
          'Sec-WebSocket-Accept: ' + WebSocketAccept(AKey) + #13#10 +
          #13#10;
  SendAll(AConnFd, Head);
  { Keep the connection open and remember it for push frames.  The fd is left
    open deliberately (ServeConn does not close it in the websocket case). }
  FWsClients.Add(AConnFd);
end;

procedure THttpServer.SetNonBlocking;
begin
  if FListenFd >= 0 then
    MakeNonBlocking(FListenFd);
end;

procedure THttpServer.ServeConn(AConnFd: Int; AHandler: IRequestHandler);
var
  Stream: TFdHttpStream;
  Reader: THttpRequestReader;
  Req: THttpRequest;
  Resp: THttpResponse;
  Status: Int;
begin
  Stream := TFdHttpStream.Create();
  Stream.Fd := AConnFd;
  Reader := THttpRequestReader.Create(Stream, FMaxBodySize);
  Req := Reader.Next(Status);
  if Req = nil then
  begin
    if Status <> READ_CLOSED then
      SendResponse(AConnFd, ErrorResponse(Status));
    Close(AConnFd);
    Exit;
  end;

  if Req.IsWebSocketUpgrade() then
  begin
    DoWebSocketHandshake(AConnFd, Req.WebSocketKey);
    { do NOT close AConnFd: it is now a live websocket }
    Req.Free();
    Exit;
  end;

  Resp := THttpResponse.Create();
  AHandler.Handle(Req, Resp);
  SendResponse(AConnFd, Resp);
  Resp.Free();
  Req.Free();
  Close(AConnFd);
end;

procedure THttpServer.ServeOnce(AHandler: IRequestHandler);
var
  ConnFd: Int;
begin
  ConnFd := AcceptConn(FListenFd);
  if ConnFd < 0 then
    Exit;
  ServeConn(ConnFd, AHandler);
end;

function THttpServer.PollOnce(AHandler: IRequestHandler): Boolean;
var
  ConnFd: Int;
begin
  ConnFd := AcceptConn(FListenFd);
  if ConnFd < 0 then
  begin
    Result := False;
    Exit;
  end;
  ServeConn(ConnFd, AHandler);
  Result := True;
end;

procedure THttpServer.Broadcast(const APayload: string);
var
  I, Fd: Int;
  Dead: TList<Int>;
  Frame: string;
begin
  Frame := EncodeTextFrame(APayload);
  Dead := TList<Int>.Create();
  for I := 0 to FWsClients.Count - 1 do
  begin
    Fd := FWsClients.Get(I);
    if not SendAll(Fd, Frame) then
      Dead.Add(Fd);
  end;
  { drop sockets that failed to receive }
  for I := 0 to Dead.Count - 1 do
  begin
    Fd := Dead.Get(I);
    Close(Fd);
    FWsClients.Delete(FWsClients.IndexOf(Fd));
  end;
  Dead.Free();
end;

{ ---- THttpFiberServer (fiber-per-connection, keep-alive) ---- }

{ True if the connection stays open after this request.  HTTP/1.1 keeps it
  unless the client says "close"; an older client waits for the close that ends
  the response, unless it asked for "keep-alive". }
function WantsKeepAlive(AReq: THttpRequest): Boolean;
var
  Options: string;
begin
  Options := LowerCase(AReq.Header('Connection'));
  if ContainsStr(Options, 'close') then
    Result := False
  else if AReq.Version = 'HTTP/1.1' then
    Result := True
  else
    Result := ContainsStr(Options, 'keep-alive');
end;

{ Build the response head for a keep-alive connection.  AKeepAlive controls the
  Connection header. }
function FiberResponseHead(AResp: THttpResponse; AKeepAlive: Boolean): string;
var
  ConnHdr: string;
begin
  if AKeepAlive then
    ConnHdr := 'keep-alive'
  else
    ConnHdr := 'close';
  Result := 'HTTP/1.1 ' + IntToStr(AResp.Status) + ' ' +
              StatusText(AResp.Status) + #13#10 +
            'Content-Type: ' + AResp.ContentType + #13#10 +
            'Content-Length: ' + IntToStr(Length(AResp.Body)) + #13#10 +
            'Connection: ' + ConnHdr + #13#10 +
            AResp.ExtraHeaders +
            #13#10;
end;

type
  { The IConnHandler the fiber TCP server runs per connection.  Loops over the
    persistent connection: read a request, parse, dispatch to the app
    handler, write a keep-alive response, repeat until the client closes or a
    request opts out.  Reuses the exact THttpServer parse + response contract. }
  THttpKeepAliveHandler = class(IConnHandler)
  private
    FApp: IRequestHandler;
    FMaxKeepAlive: Int;
    FMaxBodySize: Int;
  public
    constructor Create(AApp: IRequestHandler; AMaxKeepAlive, AMaxBodySize: Int);
    procedure Handle(AConn: TTcpConn);
  end;

constructor THttpKeepAliveHandler.Create(AApp: IRequestHandler;
  AMaxKeepAlive, AMaxBodySize: Int);
begin
  FApp := AApp;
  FMaxKeepAlive := AMaxKeepAlive;
  FMaxBodySize := AMaxBodySize;
end;

procedure THttpKeepAliveHandler.Handle(AConn: TTcpConn);
var
  Stream: TConnHttpStream;
  Reader: THttpRequestReader;
  Req: THttpRequest;
  Resp: THttpResponse;
  KeepAlive: Boolean;
  Served, Status: Int;
begin
  Stream := TConnHttpStream.Create();
  Stream.Conn := AConn;
  Reader := THttpRequestReader.Create(Stream, FMaxBodySize);
  Served := 0;
  while True do
  begin
    Req := Reader.Next(Status);
    if Req = nil then
    begin
      if Status <> READ_CLOSED then
      begin
        Resp := ErrorResponse(Status);
        AConn.Write(FiberResponseHead(Resp, False) + Resp.Body);
      end;
      Break;
    end;
    KeepAlive := WantsKeepAlive(Req);
    if (FMaxKeepAlive > 0) and (Served + 1 >= FMaxKeepAlive) then
      KeepAlive := False;

    Resp := THttpResponse.Create();
    FApp.Handle(Req, Resp);
    { One write, as in THttpServer.SendResponse. }
    if not AConn.Write(FiberResponseHead(Resp, KeepAlive) + Resp.Body) then
      KeepAlive := False;
    Resp.Free();
    Req.Free();

    Served := Served + 1;
    if not KeepAlive then
      Break;
  end;
  { The TCP server's connection trampoline closes+frees AConn after we return. }
end;

constructor THttpFiberServer.Create(APort: Int; AReusePort: Boolean = False);
begin
  FPort := APort;
  FReusePort := AReusePort;
  FMaxKeepAlive := 0;
  FMaxBodySize := DEFAULT_MAX_BODY_SIZE;
  FServer := TTcpServer.Create(UInt16(APort), AReusePort);
end;

destructor THttpFiberServer.Destroy;
begin
  FServer.Free();
  inherited Destroy();
end;

function THttpFiberServer.Start: Boolean;
begin
  Result := FServer.Start();
end;

function THttpFiberServer.StartAny: Boolean;
begin
  Result := FServer.StartOn(INADDR_ANY);
end;

procedure THttpFiberServer.Serve(AHandler: IRequestHandler);
var
  Conn: IConnHandler;
begin
  Conn := THttpKeepAliveHandler.Create(AHandler, FMaxKeepAlive,
    FMaxBodySize);
  FServer.Serve(Conn);
end;

procedure THttpFiberServer.Stop;
begin
  FServer.Stop();
end;

end.
