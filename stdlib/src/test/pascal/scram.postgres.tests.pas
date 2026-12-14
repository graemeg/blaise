{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Interoperability of Security.Scram with a real PostgreSQL: its stored
  SCRAM secrets, its server (TScramClient logging in over the v3 wire
  protocol) and its client (psql, through libpq, logging in to a TScramServer
  harness).

  Each test that needs a server makes a throwaway cluster: initdb into a
  fresh directory under the temp dir, pg_ctl start on a free port bound to
  127.0.0.1 (and a Unix socket in that directory), and in TearDown pg_ctl
  stop -m immediate and the directory deleted.  Nothing else is touched.

  The binaries are looked for in $PG_BIN, then
  /opt/homebrew/opt/postgresql@17/bin, then the PATH; without them every
  test is ignored.

  The protocol code is the least the tests need, written from the
  PostgreSQL 17 documentation, chapter 53 "Frontend/Backend Protocol":
  53.2.3 "SASL Authentication" (the message flow), 53.3 "SASL
  Authentication" (the SCRAM-SHA-256 specifics: an empty n= user name,
  channel binding) and 53.7 "Message Formats".  Self-registers via the
  initialization section. }

unit Scram.Postgres.Tests;

interface

uses
  blaise.testing, SysUtils, StrUtils, Generics.Collections, IO.Files,
  IO.Process, Net.Sockets, Security.Crypto, Security.Scram;

type
  TScramPostgresInteropTests = class(TTestCase)
  private
    FBin: string;
    FRoot: string;
    FPort: UInt16;
    FStarted: Boolean;
    function FindBin: Boolean;
    function RunTool(const AName: string; const AArgs: array of string;
      out AOutput: string): Int;
    function StartCluster: Boolean;
    function AdminSql(const ASql: string): string;
    procedure CreateRoles;
    function SecretOf(const ARole: string): string;
  protected
    procedure TearDown; override;
  published
    procedure TestPostgresSecretsMatchOurs;
    procedure TestServerSideAcceptsPostgresSecrets;
    procedure TestClientLogsInToPostgres;
    procedure TestPsqlLogsInToTScramServer;
  end;

implementation

const
  SuperPassword = 'b3-super-pw';
  { ASCII; U+00A0 NO-BREAK SPACE, which SASLprep maps to U+0020; and
    U+FB01 LATIN SMALL LIGATURE FI, which NFKC turns into 'fi' }
  AsciiPassword = 'pencil';
  NbspPasswordTail = 'word';
  ProtocolVersion3 = 196608;    { 3.0: 53.7 StartupMessage }
  SslRequestCode = 80877103;    { 53.7 SSLRequest }
  WaitMs = 15000;

function NbspPassword: string;
begin
  Result := 'pass' + Chr($C2) + Chr($A0) + NbspPasswordTail;
end;

function LigaturePassword: string;
begin
  Result := Chr($EF) + Chr($AC) + Chr($81) + 're-brigade';
end;

{ ------------------------------------------------------------------ }
{ Wire helpers (53.7 Message Formats)                                 }
{ ------------------------------------------------------------------ }

type
  EWire = class(Exception);

function Int32BE(AValue: Int): string;
begin
  SetLength(Result, 4);
  Result[0] := Chr((AValue shr 24) and $FF);
  Result[1] := Chr((AValue shr 16) and $FF);
  Result[2] := Chr((AValue shr 8) and $FF);
  Result[3] := Chr(AValue and $FF);
end;

function Int16BE(AValue: Int): string;
begin
  SetLength(Result, 2);
  Result[0] := Chr((AValue shr 8) and $FF);
  Result[1] := Chr(AValue and $FF);
end;

function ReadInt32BE(const S: string; AAt: Int): Int;
begin
  Result := (Byte(S[AAt]) shl 24) or (Byte(S[AAt + 1]) shl 16) or
    (Byte(S[AAt + 2]) shl 8) or Byte(S[AAt + 3]);
  if Result >= $80000000 then
    Result := Result - $100000000;
end;

function Cstr(const S: string): string;
begin
  Result := S + Chr(0);
end;

{ A typed message: the type byte, Int32 length (counting itself), body. }
function Msg(const AType, ABody: string): string;
begin
  Result := AType + Int32BE(Length(ABody) + 4) + ABody;
end;

procedure SendOrFail(AFd: Int; const AData: string);
begin
  if not SendAll(AFd, AData) then
    raise EWire.Create('send failed');
end;

function RecvExact(AFd: Int; ACount: Int): string;
var
  Chunk: string;
begin
  Result := '';
  while Length(Result) < ACount do
  begin
    if WaitFd(AFd, False, WaitMs) <= 0 then
      raise EWire.Create('timed out waiting for the peer');
    Chunk := RecvString(AFd, ACount - Length(Result));
    if Chunk = '' then
      raise EWire.Create('the peer closed the connection');
    Result := Result + Chunk;
  end;
end;

{ Reads one typed message. }
procedure ReadMsg(AFd: Int; out AType, ABody: string);
var
  Header: string;
begin
  Header := RecvExact(AFd, 5);
  AType := Copy(Header, 0, 1);
  ABody := RecvExact(AFd, ReadInt32BE(Header, 1) - 4);
end;

{ The value of field AField ('C' the SQLSTATE, 'M' the message) of an
  ErrorResponse body. }
function ErrorField(const ABody: string; const AField: string): string;
var
  I, Start: Int;
  Code: string;
begin
  Result := '';
  I := 0;
  while (I < Length(ABody)) and (Byte(ABody[I]) <> 0) do
  begin
    Code := Copy(ABody, I, 1);
    Start := I + 1;
    I := Start;
    while (I < Length(ABody)) and (Byte(ABody[I]) <> 0) do
      I := I + 1;
    if Code = AField then
      Exit(Copy(ABody, Start, I - Start));
    I := I + 1;
  end;
end;

{ The null-terminated strings of AText from AAt on, up to an empty one. }
function CstrList(const AText: string; AAt: Int): TList<String>;
var
  I, Start: Int;
begin
  Result := TList<String>.Create();
  I := AAt;
  while (I < Length(AText)) and (Byte(AText[I]) <> 0) do
  begin
    Start := I;
    while (I < Length(AText)) and (Byte(AText[I]) <> 0) do
      I := I + 1;
    Result.Add(Copy(AText, Start, I - Start));
    I := I + 1;
  end;
end;

{ ------------------------------------------------------------------ }
{ The client side: TScramClient against PostgreSQL (53.2.3)           }
{ ------------------------------------------------------------------ }

{ Logs in to the PostgreSQL at 127.0.0.1:APort as AUser with APassword.
  'ok' when authentication finished with AuthenticationOk, the server's
  signature checked and ReadyForQuery received; else 'error:' and the
  SQLSTATE of the ErrorResponse, or a description. }
function PgLogin(APort: UInt16; const AUser, APassword: string): string;
var
  Fd, Code: Int;
  Kind, Body, Data, Mechanisms: string;
  Mechs: TList<String>;
  C: TScramClient;
begin
  C := nil;
  Fd := TcpConnectLocal(APort);
  if Fd < 0 then
    Exit('error:connect');
  try
    { StartupMessage: Int32 length, Int32 196608, then name/value pairs }
    Body := Int32BE(ProtocolVersion3) + Cstr('user') + Cstr(AUser) +
      Cstr('database') + Cstr('postgres') + Chr(0);
    SendOrFail(Fd, Int32BE(Length(Body) + 4) + Body);
    while True do
    begin
      ReadMsg(Fd, Kind, Body);
      if Kind = 'E' then
        Exit('error:' + ErrorField(Body, 'C'));
      if Kind = 'Z' then
      begin
        { ReadyForQuery: logged in; Terminate }
        SendOrFail(Fd, Msg('X', ''));
        if (C = nil) or not C.Authenticated then
          Exit('error:no server signature');
        Exit('ok');
      end;
      if Kind <> 'R' then
        Continue;                  { ParameterStatus, BackendKeyData, ... }
      Code := ReadInt32BE(Body, 0);
      Data := Copy(Body, 4, Length(Body) - 4);
      case Code of
        10:                        { AuthenticationSASL: the mechanisms }
          begin
            Mechs := CstrList(Body, 4);
            Mechanisms := JoinList(Mechs, ' ');
            { without TLS the server offers no -PLUS variant (53.3) }
            if Mechanisms <> 'SCRAM-SHA-256' then
              Exit('error:mechanisms ' + Mechanisms);
            { libpq sends an empty user name: the server takes the role
              from the StartupMessage (53.3) }
            C := TScramClient.Create(TSha256Digest, '', APassword);
            Data := C.ClientFirst();
            { SASLInitialResponse: mechanism, Int32 length, data }
            SendOrFail(Fd, Msg('p', Cstr('SCRAM-SHA-256') +
              Int32BE(Length(Data)) + Data));
          end;
        11:                        { AuthenticationSASLContinue }
          SendOrFail(Fd, Msg('p', C.ClientFinal(Data)));   { SASLResponse }
        12:                        { AuthenticationSASLFinal }
          C.VerifyServerFinal(Data);
        0: ;                       { AuthenticationOk }
      else
        Exit('error:authentication request ' + IntToStr(Code));
      end;
    end;
  finally
    Close(Fd);
    if C <> nil then
      C.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ The server side: a TScramServer harness for psql                    }
{ ------------------------------------------------------------------ }

{ Serves one connection on AListenFd as a PostgreSQL server would, with
  SCRAM-SHA-256 authentication against AVerifier for AUser, and answers
  one simple query with a one-row, one-column result '1'.  Returns how
  authentication went: 'ok', 'refused' (an ErrorResponse 28P01 was sent,
  as PostgreSQL sends it) or a description of a protocol error. }
function ServeOne(AListenFd: Int; const AUser: string;
  AVerifier: TScramVerifier): string;
var
  Fd, Len: Int;
  Body, Kind, Data, User, ServerFinal: string;
  Pairs: TList<String>;
  I, DataAt: Int;
  S: TScramServer;
begin
  if WaitFd(AListenFd, False, WaitMs) <= 0 then
    Exit('no connection');
  Fd := AcceptConn(AListenFd);
  if Fd < 0 then
    Exit('accept failed');
  S := TScramServer.Create();
  try
    { StartupMessage, after refusing an SSLRequest or GSSENCRequest }
    while True do
    begin
      Len := ReadInt32BE(RecvExact(Fd, 4), 0);
      Body := RecvExact(Fd, Len - 4);
      if ReadInt32BE(Body, 0) = ProtocolVersion3 then
        Break;
      if (ReadInt32BE(Body, 0) = SslRequestCode) or
        (ReadInt32BE(Body, 0) = SslRequestCode + 1) then
        SendOrFail(Fd, 'N')
      else
        Exit('unexpected start-up code ' + IntToStr(ReadInt32BE(Body, 0)));
    end;
    Pairs := CstrList(Body, 4);
    User := '';
    I := 0;
    while I + 1 < Pairs.Count do
    begin
      if Pairs[I] = 'user' then
        User := Pairs[I + 1];
      I := I + 2;
    end;
    if User <> AUser then
      Exit('unexpected user ' + User);

    { AuthenticationSASL with the one mechanism we offer }
    SendOrFail(Fd, Msg('R', Int32BE(10) + Cstr('SCRAM-SHA-256') + Chr(0)));
    ReadMsg(Fd, Kind, Body);
    if (Kind <> 'p') or (CstrList(Body, 0)[0] <> 'SCRAM-SHA-256') then
      Exit('expected SASLInitialResponse');
    DataAt := Length('SCRAM-SHA-256') + 1;
    Data := Copy(Body, DataAt + 4, ReadInt32BE(Body, DataAt));
    S.HandleClientFirst(Data);
    SendOrFail(Fd, Msg('R', Int32BE(11) + S.ServerFirst(AVerifier)));
    ReadMsg(Fd, Kind, Body);
    if Kind <> 'p' then
      Exit('expected SASLResponse');
    if not S.HandleClientFinal(Body, ServerFinal) then
    begin
      { PostgreSQL reports a failed proof with an ErrorResponse, not "e=" }
      SendOrFail(Fd, Msg('E', Cstr('SFATAL') + Cstr('VFATAL') + Cstr('C28P01') +
        Cstr('Mpassword authentication failed for user "' + User + '"') + Chr(0)));
      Exit('refused');
    end;
    SendOrFail(Fd, Msg('R', Int32BE(12) + ServerFinal));
    SendOrFail(Fd, Msg('R', Int32BE(0)));
    SendOrFail(Fd, Msg('S', Cstr('server_version') + Cstr('17.0')));
    SendOrFail(Fd, Msg('S', Cstr('server_encoding') + Cstr('UTF8')));
    SendOrFail(Fd, Msg('S', Cstr('client_encoding') + Cstr('UTF8')));
    SendOrFail(Fd, Msg('S', Cstr('standard_conforming_strings') + Cstr('on')));
    SendOrFail(Fd, Msg('S', Cstr('DateStyle') + Cstr('ISO, MDY')));
    SendOrFail(Fd, Msg('K', Int32BE(4242) + Int32BE(12345678)));
    SendOrFail(Fd, Msg('Z', 'I'));

    { answer simple queries until Terminate }
    while True do
    begin
      ReadMsg(Fd, Kind, Body);
      if Kind = 'X' then
        Break;
      if Kind <> 'Q' then
        Exit('unexpected message ' + Kind);
      { RowDescription: one int4 column "?column?" }
      SendOrFail(Fd, Msg('T', Int16BE(1) + Cstr('?column?') + Int32BE(0) +
        Int16BE(0) + Int32BE(23) + Int16BE(4) + Int32BE(-1) + Int16BE(0)));
      SendOrFail(Fd, Msg('D', Int16BE(1) + Int32BE(1) + '1'));
      SendOrFail(Fd, Msg('C', Cstr('SELECT 1')));
      SendOrFail(Fd, Msg('Z', 'I'));
    end;
    Result := 'ok';
  finally
    Close(Fd);
    S.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ The cluster                                                         }
{ ------------------------------------------------------------------ }

function TScramPostgresInteropTests.FindBin: Boolean;
var
  Dirs, PathDirs: TList<String>;
  I: Int;
  Dir: string;
begin
  Result := False;
  FBin := '';
  {$IFDEF WINDOWS}
  Exit;
  {$ENDIF}
  Dirs := TList<String>.Create();
  if GetEnvironmentVariable('PG_BIN') <> '' then
    Dirs.Add(GetEnvironmentVariable('PG_BIN'));
  Dirs.Add('/opt/homebrew/opt/postgresql@17/bin');
  PathDirs := SplitChar(GetEnvironmentVariable('PATH'), Ord(':'));
  for I := 0 to PathDirs.Count - 1 do
    Dirs.Add(PathDirs[I]);
  for I := 0 to Dirs.Count - 1 do
  begin
    Dir := ExcludeTrailingPathDelimiter(Dirs[I]);
    if (Dir <> '') and FileExists(Dir + '/initdb') and
      FileExists(Dir + '/pg_ctl') and FileExists(Dir + '/postgres') and
      FileExists(Dir + '/psql') then
    begin
      FBin := Dir;
      Exit(True);
    end;
  end;
end;

{ Runs FBin/AName with AArgs to completion and returns its exit code, with
  stdout and stderr together in AOutput.  LC_ALL=C: on macOS the postmaster
  refuses to start without a valid locale ("postmaster became multithreaded
  during startup"). }
function TScramPostgresInteropTests.RunTool(const AName: string;
  const AArgs: array of string; out AOutput: string): Int;
var
  P: TSubprocess;
  I: Int;
  Err: string;
begin
  P := TSubprocess.Create(FBin + '/' + AName);
  try
    for I := 0 to Length(AArgs) - 1 do
      P.Args.Add(AArgs[I]);
    P.Environment['LC_ALL'] := 'C';
    P.Environment['PGPASSWORD'] := SuperPassword;
    P.Environment['PGCLIENTENCODING'] := 'UTF8';
    P.Start();
    P.ReadToEnd(AOutput, Err);
    AOutput := AOutput + Err;
    Result := P.WaitForExit();
  finally
    P.Free();
  end;
end;

function TScramPostgresInteropTests.StartCluster: Boolean;
var
  Output: string;
  L: Int;
begin
  Result := False;
  if not FindBin() then
  begin
    Ignore('PostgreSQL binaries (initdb, pg_ctl, postgres, psql) not found ' +
      'in $PG_BIN, /opt/homebrew/opt/postgresql@17/bin or the PATH');
    Exit;
  end;
  FRoot := ExcludeTrailingPathDelimiter(GetTempDir()) + '/blaise-pg-' +
    IntToStr(GetProcessID());
  if DirectoryExists(FRoot) then
    DeleteTree(FRoot);
  ForceDirectories(FRoot);
  WriteFile(FRoot + '/pw', SuperPassword);
  AssertEquals('initdb', 0, RunTool('initdb', ['-D', FRoot + '/data',
    '-U', 'postgres', '--auth=scram-sha-256', '--pwfile=' + FRoot + '/pw',
    '-E', 'UTF8', '--locale=C'], Output));
  { a free port: the kernel's choice for a listener we then close }
  L := TcpListenEphemeral(INADDR_LOOPBACK, 1, FPort);
  Close(L);
  FStarted := True;
  AssertEquals('pg_ctl start: ' + Output, 0, RunTool('pg_ctl', ['start', '-w',
    '-t', '30', '-D', FRoot + '/data', '-l', FRoot + '/log', '-o',
    '-k ' + FRoot + ' -p ' + IntToStr(FPort) +
    ' -c listen_addresses=127.0.0.1 -c password_encryption=scram-sha-256'],
    Output));
  Result := True;
end;

procedure TScramPostgresInteropTests.TearDown;
var
  Output: string;
begin
  if FStarted then
    RunTool('pg_ctl', ['stop', '-m', 'immediate', '-w', '-D', FRoot + '/data'],
      Output);
  FStarted := False;
  if (FRoot <> '') and DirectoryExists(FRoot) then
    DeleteTree(FRoot);
  FRoot := '';
end;

{ Runs ASql as the superuser over the cluster's Unix socket; returns the
  unaligned, tuples-only output without the final newline. }
function TScramPostgresInteropTests.AdminSql(const ASql: string): string;
var
  Output: string;
begin
  AssertEquals('psql ' + ASql, 0, RunTool('psql', ['-X', '-w', '-v',
    'ON_ERROR_STOP=1', '-h', FRoot, '-p', IntToStr(FPort), '-U', 'postgres',
    '-d', 'postgres', '-At', '-c', ASql], Output));
  Result := TrimRight(Output);
end;

procedure TScramPostgresInteropTests.CreateRoles;
begin
  AdminSql('CREATE ROLE b3_ascii LOGIN PASSWORD ''' + AsciiPassword + '''');
  AdminSql('CREATE ROLE b3_nbsp LOGIN PASSWORD ''' + NbspPassword() + '''');
  AdminSql('CREATE ROLE b3_ligature LOGIN PASSWORD ''' + LigaturePassword() + '''');
end;

function TScramPostgresInteropTests.SecretOf(const ARole: string): string;
begin
  Result := AdminSql('SELECT rolpassword FROM pg_authid WHERE rolname = ''' +
    ARole + '''');
end;

{ ------------------------------------------------------------------ }
{ Tests                                                               }
{ ------------------------------------------------------------------ }

procedure TScramPostgresInteropTests.TestPostgresSecretsMatchOurs;

  procedure Check(const ARole, APassword: string);
  var
    Secret: string;
    V, Ours: TScramVerifier;
  begin
    Secret := SecretOf(ARole);
    V := ScramParsePostgresSecret(Secret);
    AssertNotNull(ARole + ': parses ' + Secret, V);
    Ours := ScramDeriveVerifier(TSha256Digest, APassword, V.Salt, V.Iterations);
    AssertEquals(ARole + ': same secret from the same salt and count', Secret,
      ScramFormatPostgresSecret(Ours));
    Ours.Free();
    V.Free();
  end;

begin
  if not StartCluster() then
    Exit;
  CreateRoles();
  Check('b3_ascii', AsciiPassword);
  Check('b3_nbsp', NbspPassword());
  Check('b3_ligature', LigaturePassword());
  { the secrets of the SASLprep-equivalent spellings agree too }
  Check('b3_nbsp', 'pass word');
  Check('b3_ligature', 'fire-brigade');
end;

procedure TScramPostgresInteropTests.TestServerSideAcceptsPostgresSecrets;

  function Login(const ARole, APassword: string): string;
  var
    V: TScramVerifier;
    C: TScramClient;
    S: TScramServer;
    Reply: string;
  begin
    V := ScramParsePostgresSecret(SecretOf(ARole));
    AssertNotNull(ARole + ' secret', V);
    C := TScramClient.Create(TSha256Digest, '', APassword);
    S := TScramServer.Create();
    try
      S.HandleClientFirst(C.ClientFirst());
      if S.HandleClientFinal(C.ClientFinal(S.ServerFirst(V)), Reply) then
      begin
        C.VerifyServerFinal(Reply);
        if C.Authenticated then
          Result := 'ok'
        else
          Result := 'no server signature';
      end
      else
        Result := Reply;
    finally
      C.Free();
      S.Free();
      V.Free();
    end;
  end;

begin
  if not StartCluster() then
    Exit;
  CreateRoles();
  AssertEquals('ascii', 'ok', Login('b3_ascii', AsciiPassword));
  AssertEquals('ascii, wrong password', 'e=invalid-proof', Login('b3_ascii', 'pencil2'));
  AssertEquals('nbsp', 'ok', Login('b3_nbsp', NbspPassword()));
  AssertEquals('nbsp as a plain space', 'ok', Login('b3_nbsp', 'pass word'));
  AssertEquals('nbsp, wrong password', 'e=invalid-proof', Login('b3_nbsp', 'password'));
  AssertEquals('ligature', 'ok', Login('b3_ligature', LigaturePassword()));
  AssertEquals('ligature, wrong password', 'e=invalid-proof',
    Login('b3_ligature', 'fire brigade'));
end;

procedure TScramPostgresInteropTests.TestClientLogsInToPostgres;
begin
  if not StartCluster() then
    Exit;
  CreateRoles();
  AssertEquals('ascii', 'ok', PgLogin(FPort, 'b3_ascii', AsciiPassword));
  AssertEquals('ascii, wrong password: invalid_password', 'error:28P01',
    PgLogin(FPort, 'b3_ascii', 'Pencil'));
  AssertEquals('nbsp', 'ok', PgLogin(FPort, 'b3_nbsp', NbspPassword()));
  AssertEquals('nbsp as a plain space', 'ok', PgLogin(FPort, 'b3_nbsp', 'pass word'));
  AssertEquals('ligature', 'ok', PgLogin(FPort, 'b3_ligature', LigaturePassword()));
  AssertEquals('ligature spelled out', 'ok', PgLogin(FPort, 'b3_ligature', 'fire-brigade'));
  AssertEquals('ligature, wrong password', 'error:28P01',
    PgLogin(FPort, 'b3_ligature', 'fire'));
  AssertEquals('superuser', 'ok', PgLogin(FPort, 'postgres', SuperPassword));
end;

procedure TScramPostgresInteropTests.TestPsqlLogsInToTScramServer;

  { Runs psql against the harness and returns its exit code, output and
    the harness's verdict. }
  function RunPsql(const AUser, APassword: string; AVerifier: TScramVerifier;
    out AOutput, AVerdict: string): Int;
  var
    L: Int;
    Port: UInt16;
    P: TSubprocess;
    Err: string;
  begin
    L := TcpListenEphemeral(INADDR_LOOPBACK, 1, Port);
    AssertTrue('listen', L >= 0);
    P := TSubprocess.Create(FBin + '/psql');
    try
      P.Args.Add('-X');
      P.Args.Add('-w');
      P.Args.Add('-At');
      P.Args.Add('-c');
      P.Args.Add('select 1');
      P.Args.Add('host=127.0.0.1 port=' + IntToStr(Port) + ' user=' + AUser +
        ' dbname=postgres sslmode=disable gssencmode=disable connect_timeout=10');
      P.Environment['LC_ALL'] := 'C';
      P.Environment['PGPASSWORD'] := APassword;
      P.Environment['PGCLIENTENCODING'] := 'UTF8';
      P.Start();
      try
        AVerdict := ServeOne(L, AUser, AVerifier);
      except
        on E: Exception do
          AVerdict := 'harness: ' + E.Message;
      end;
      P.ReadToEnd(AOutput, Err);
      AOutput := AOutput + Err;
      Result := P.WaitForExit();
    finally
      if P.Running() then
        P.Kill();
      P.Free();
      Close(L);
    end;
  end;

var
  V: TScramVerifier;
  Output, Verdict: string;
  Code: Int;
begin
  if not FindBin() then
  begin
    Ignore('psql not found in $PG_BIN, /opt/homebrew/opt/postgresql@17/bin ' +
      'or the PATH');
    Exit;
  end;
  { a verifier as PostgreSQL would store it, made by us }
  V := ScramParsePostgresSecret(ScramPostgresSecret(NbspPassword()));
  try
    Code := RunPsql('b3_user', NbspPassword(), V, Output, Verdict);
    AssertEquals('right password: harness', 'ok', Verdict);
    AssertEquals('right password: psql exit code (' + Output + ')', 0, Code);
    AssertEquals('right password: the query result', '1', TrimRight(Output));

    Code := RunPsql('b3_user', 'pass word', V, Output, Verdict);
    AssertEquals('SASLprep-equivalent password: harness', 'ok', Verdict);
    AssertEquals('SASLprep-equivalent password: psql exit code (' + Output + ')',
      0, Code);

    Code := RunPsql('b3_user', 'pass-word', V, Output, Verdict);
    AssertEquals('wrong password: harness', 'refused', Verdict);
    AssertEquals('wrong password: psql exit code (' + Output + ')', 2, Code);
    AssertTrue('wrong password: psql reports it (' + Output + ')',
      Pos('password authentication failed for user "b3_user"', Output) >= 0);
  finally
    V.Free();
  end;
end;

initialization
  RegisterTest(TScramPostgresInteropTests);

end.
