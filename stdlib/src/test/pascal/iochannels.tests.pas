{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for IO.Channels: TFileChannel's positioned reads and writes, size
  changes, durable flushes and whole-file advisory locks.  Each test works
  in its own directory under the temp directory, made in SetUp and removed
  in TearDown.

  Self-registers via the initialization section. }

unit IOChannels.Tests;

interface

uses
  blaise.testing, SysUtils, StrUtils, IO.Files, IO.Channels;

type
  TIOChannelsTests = class(TTestCase)
  private
    FRoot: string;
    function PathOf(const AName: string): string;
    { The ACount bytes of ACh at AOffset, as a string. }
    function ReadStr(ACh: TFileChannel; AOffset: Int64; ACount: Int): string;
    procedure WriteStr(ACh: TFileChannel; AOffset: Int64; const AText: string);
  protected
    procedure SetUp; override;
    procedure TearDown; override;
  published
    procedure TestCreateNewMakesAnEmptyFile;
    procedure TestCreateNewFailsOnExistingFile;
    procedure TestOpenExistingFailsOnMissingFileNamingIt;
    procedure TestOpenOrCreateCreatesThenKeepsContent;
    procedure TestScatteredWritesReadBackExactly;
    procedure TestWritePastEndLeavesAZeroHole;
    procedure TestReadAtEndOfFileIsShort;
    procedure TestReadPastEndOfFileReadsNothing;
    procedure TestReadFullyAtRaisesNamingFile;
    procedure TestReadFullyAtReadsWholeRange;
    procedure TestSetSizeGrowsAndShrinks;
    procedure TestTruncateOnlyShrinks;
    procedure TestWriteOnReadOnlyChannelRaisesNamingFile;
    procedure TestSyncSucceeds;
    procedure TestSyncDirectorySucceeds;
    procedure TestSyncDirectoryOnMissingDirectoryRaises;
    procedure TestExclusiveLockConflictsWithinOneProcess;
    procedure TestLockIsFreeAgainAfterUnlock;
    procedure TestLockIsFreeAgainAfterClose;
    procedure TestSharedLocksCoexist;
    procedure TestSharedLockBlocksExclusive;
    procedure TestCloseIsIdempotent;
    procedure TestUseAfterCloseRaisesNamingFile;
  end;

implementation

{ Remove APath and everything below it, if it is there. }
procedure RemoveTree(const APath: string);
begin
  if GetFileKind(APath, False) <> fkNone then
    DeleteTree(APath);
end;

function TIOChannelsTests.PathOf(const AName: string): string;
begin
  Result := FRoot + DirectorySeparator + AName;
end;

function TIOChannelsTests.ReadStr(ACh: TFileChannel; AOffset: Int64;
  ACount: Int): string;
var
  N: Int;
begin
  Result := DupeString('?', ACount);
  N := ACh.ReadAt(AOffset, PChar(Result), ACount);
  SetLength(Result, N);
end;

procedure TIOChannelsTests.WriteStr(ACh: TFileChannel; AOffset: Int64;
  const AText: string);
begin
  ACh.WriteAt(AOffset, PChar(AText), Length(AText));
end;

procedure TIOChannelsTests.SetUp;
begin
  FRoot := ExcludeTrailingPathDelimiter(GetTempDir()) + DirectorySeparator +
    'blaise-iochannels-' + IntToStr(GetProcessID());
  RemoveTree(FRoot);
  ForceDirectories(FRoot);
end;

procedure TIOChannelsTests.TearDown;
begin
  RemoveTree(FRoot);
end;

procedure TIOChannelsTests.TestCreateNewMakesAnEmptyFile;
var
  Ch: TFileChannel;
begin
  Ch := TFileChannel.Create(PathOf('new.db'), caReadWrite, cdCreateNew);
  AssertTrue('open', Ch.IsOpen);
  AssertEquals('size', Int64(0), Ch.Size());
  AssertEquals('path', PathOf('new.db'), Ch.Path);
  Ch.Close();
  AssertEquals('kind', Ord(fkFile), Ord(GetFileKind(PathOf('new.db'))));
end;

procedure TIOChannelsTests.TestCreateNewFailsOnExistingFile;
var
  P, Msg: string;
begin
  P := PathOf('exists.db');
  WriteFile(P, 'keep me');
  Msg := '';
  try
    TFileChannel.Create(P, caReadWrite, cdCreateNew);
  except
    on E: EFileSystemError do
    begin
      Msg := E.Message;
      AssertEquals('errno EEXIST', 17, Int32(E.OsError));
      AssertEquals('path', P, E.Path);
    end;
  end;
  AssertContains('message names the file', P, Msg);
  { the existing file is left alone }
  AssertEquals('content', 'keep me', ReadFile(P));
end;

procedure TIOChannelsTests.TestOpenExistingFailsOnMissingFileNamingIt;
var
  P, Msg: string;
begin
  P := PathOf('missing.db');
  Msg := '';
  try
    TFileChannel.Create(P, caRead, cdOpenExisting);
  except
    on E: EFileSystemError do
    begin
      Msg := E.Message;
      AssertEquals('errno ENOENT', 2, Int32(E.OsError));
    end;
  end;
  AssertContains('message names the file', P, Msg);
  AssertEquals('not created', Ord(fkNone), Ord(GetFileKind(P)));
end;

procedure TIOChannelsTests.TestOpenOrCreateCreatesThenKeepsContent;
var
  Ch: TFileChannel;
begin
  Ch := TFileChannel.Create(PathOf('oc.db'), caReadWrite, cdOpenOrCreate);
  WriteStr(Ch, 0, 'hello');
  Ch.Close();
  Ch := TFileChannel.Create(PathOf('oc.db'), caReadWrite, cdOpenOrCreate);
  AssertEquals('size kept', Int64(5), Ch.Size());
  AssertEquals('content kept', 'hello', ReadStr(Ch, 0, 5));
  Ch.Close();
end;

procedure TIOChannelsTests.TestScatteredWritesReadBackExactly;
const
  PAGE_SIZE = 4096;
var
  Ch: TFileChannel;
  Page, Back: array of Byte;
  I, P: Int;
  Order: array[0..3] of Int;
begin
  { Pages written out of order land where they were put, whatever was
    written before or after them: there is no shared file position. }
  Order[0] := 3;
  Order[1] := 0;
  Order[2] := 2;
  Order[3] := 1;
  SetLength(Page, PAGE_SIZE);
  SetLength(Back, PAGE_SIZE);
  Ch := TFileChannel.Create(PathOf('pages.db'), caReadWrite, cdCreateNew);
  for P := 0 to 3 do
  begin
    for I := 0 to PAGE_SIZE - 1 do
      Page[I] := Byte((I * 7 + Order[P] * 31) and $FF);
    Ch.WriteAt(Int64(Order[P]) * PAGE_SIZE, @Page[0], PAGE_SIZE);
  end;
  AssertEquals('size', Int64(4 * PAGE_SIZE), Ch.Size());
  for P := 3 downto 0 do
  begin
    AssertEquals('read count', PAGE_SIZE, Ch.ReadAt(Int64(P) * PAGE_SIZE, @Back[0], PAGE_SIZE));
    for I := 0 to PAGE_SIZE - 1 do
      if Back[I] <> Byte((I * 7 + P * 31) and $FF) then
        Fail('page ' + IntToStr(P) + ' byte ' + IntToStr(I) + ' differs');
  end;
  { a range straddling two pages }
  AssertEquals('straddle', 10, Ch.ReadAt(PAGE_SIZE - 5, @Back[0], 10));
  AssertEquals('last of page 0', Int32((PAGE_SIZE - 1) * 7 and $FF), Int32(Back[4]));
  AssertEquals('first of page 1', 31, Int32(Back[5]));
  Ch.Close();
end;

procedure TIOChannelsTests.TestWritePastEndLeavesAZeroHole;
var
  Ch: TFileChannel;
  Buf: array of Byte;
  I: Int;
begin
  Ch := TFileChannel.Create(PathOf('hole.db'), caReadWrite, cdCreateNew);
  WriteStr(Ch, 0, 'AB');
  WriteStr(Ch, 10000, 'XY');
  AssertEquals('extended', Int64(10002), Ch.Size());
  SetLength(Buf, 10002);
  for I := 0 to Length(Buf) - 1 do
    Buf[I] := $EE;
  AssertEquals('whole file', 10002, Ch.ReadAt(0, @Buf[0], 10002));
  AssertEquals('A', Ord('A'), Int32(Buf[0]));
  AssertEquals('B', Ord('B'), Int32(Buf[1]));
  for I := 2 to 9999 do
    if Buf[I] <> 0 then
      Fail('hole byte ' + IntToStr(I) + ' is not zero');
  AssertEquals('X', Ord('X'), Int32(Buf[10000]));
  AssertEquals('Y', Ord('Y'), Int32(Buf[10001]));
  Ch.Close();
end;

procedure TIOChannelsTests.TestReadAtEndOfFileIsShort;
var
  Ch: TFileChannel;
begin
  Ch := TFileChannel.Create(PathOf('short.db'), caReadWrite, cdCreateNew);
  WriteStr(Ch, 0, '0123456789');
  AssertEquals('tail', '789', ReadStr(Ch, 7, 100));
  Ch.Close();
end;

procedure TIOChannelsTests.TestReadPastEndOfFileReadsNothing;
var
  Ch: TFileChannel;
begin
  Ch := TFileChannel.Create(PathOf('past.db'), caReadWrite, cdCreateNew);
  WriteStr(Ch, 0, 'abc');
  AssertEquals('at end', '', ReadStr(Ch, 3, 4));
  AssertEquals('beyond end', '', ReadStr(Ch, 1000, 4));
  Ch.Close();
end;

procedure TIOChannelsTests.TestReadFullyAtRaisesNamingFile;
var
  Ch: TFileChannel;
  Buf: array[0..15] of Byte;
  Msg: string;
begin
  Ch := TFileChannel.Create(PathOf('full.db'), caReadWrite, cdCreateNew);
  WriteStr(Ch, 0, '0123456789');
  Msg := '';
  try
    Ch.ReadFullyAt(4, @Buf[0], 16);
  except
    on E: EEndOfFileError do
    begin
      Msg := E.Message;
      AssertEquals('path', PathOf('full.db'), E.Path);
      AssertEquals('offset', Int64(4), E.Offset);
      AssertEquals('wanted', 16, Int32(E.Wanted));
      AssertEquals('got', 6, Int32(E.Got));
    end;
  end;
  AssertContains('message names the file', PathOf('full.db'), Msg);
  Ch.Close();
end;

procedure TIOChannelsTests.TestReadFullyAtReadsWholeRange;
var
  Ch: TFileChannel;
  S: string;
begin
  Ch := TFileChannel.Create(PathOf('full2.db'), caReadWrite, cdCreateNew);
  WriteStr(Ch, 0, '0123456789');
  S := DupeString('?', 4);
  Ch.ReadFullyAt(6, PChar(S), 4);
  AssertEquals('range', '6789', S);
  Ch.Close();
end;

procedure TIOChannelsTests.TestSetSizeGrowsAndShrinks;
var
  Ch: TFileChannel;
begin
  Ch := TFileChannel.Create(PathOf('size.db'), caReadWrite, cdCreateNew);
  WriteStr(Ch, 0, '0123456789');
  Ch.SetSize(4);
  AssertEquals('shrunk', Int64(4), Ch.Size());
  AssertEquals('kept', '0123', ReadStr(Ch, 0, 10));
  Ch.SetSize(8192);
  AssertEquals('grown', Int64(8192), Ch.Size());
  AssertEquals('zero-filled', #0#0, ReadStr(Ch, 8190, 2));
  Ch.Close();
  AssertEquals('on disk', Int64(8192), FileSize(PathOf('size.db')));
end;

procedure TIOChannelsTests.TestTruncateOnlyShrinks;
var
  Ch: TFileChannel;
begin
  Ch := TFileChannel.Create(PathOf('trunc.db'), caReadWrite, cdCreateNew);
  WriteStr(Ch, 0, '0123456789');
  Ch.Truncate(100);
  AssertEquals('not grown', Int64(10), Ch.Size());
  Ch.Truncate(3);
  AssertEquals('shrunk', Int64(3), Ch.Size());
  AssertEquals('kept', '012', ReadStr(Ch, 0, 10));
  Ch.Close();
end;

procedure TIOChannelsTests.TestWriteOnReadOnlyChannelRaisesNamingFile;
var
  Ch: TFileChannel;
  P, Msg: string;
begin
  P := PathOf('ro.db');
  WriteFile(P, 'data');
  Ch := TFileChannel.Create(P, caRead, cdOpenExisting);
  Msg := '';
  try
    WriteStr(Ch, 0, 'XX');
  except
    on E: EFileSystemError do
      Msg := E.Message;
  end;
  AssertContains('message names the file', P, Msg);
  Ch.Close();
  AssertEquals('unchanged', 'data', ReadFile(P));
end;

procedure TIOChannelsTests.TestSyncSucceeds;
var
  Ch: TFileChannel;
begin
  Ch := TFileChannel.Create(PathOf('sync.db'), caReadWrite, cdCreateNew);
  WriteStr(Ch, 0, 'durable');
  Ch.Sync();
  WriteStr(Ch, 7, '!');
  Ch.Sync(True);
  AssertEquals('content', 'durable!', ReadStr(Ch, 0, 8));
  Ch.Close();
end;

procedure TIOChannelsTests.TestSyncDirectorySucceeds;
begin
  WriteFile(PathOf('entry.db'), 'x');
  TFileChannel.SyncDirectory(FRoot);
  AssertTrue('file still there', GetFileKind(PathOf('entry.db')) = fkFile);
end;

procedure TIOChannelsTests.TestSyncDirectoryOnMissingDirectoryRaises;
var
  P, Msg: string;
begin
  P := PathOf('no-such-dir');
  Msg := '';
  try
    TFileChannel.SyncDirectory(P);
  except
    on E: EFileSystemError do
      Msg := E.Message;
  end;
  { Windows has no directory flush, so there is nothing to fail. }
  if DirectorySeparator = '/' then
    AssertContains('message names the directory', P, Msg);
end;

procedure TIOChannelsTests.TestExclusiveLockConflictsWithinOneProcess;
var
  A, B: TFileChannel;
begin
  A := TFileChannel.Create(PathOf('lock.db'), caReadWrite, cdCreateNew);
  B := TFileChannel.Create(PathOf('lock.db'), caReadWrite, cdOpenExisting);
  AssertTrue('A locks', A.TryLock());
  AssertFalse('B is refused', B.TryLock());
  AssertFalse('B is refused a shared lock too', B.TryLock(False));
  { the holder can still read and write through its own channel }
  WriteStr(A, 0, 'mine');
  AssertEquals('holder reads', 'mine', ReadStr(A, 0, 4));
  B.Close();
  A.Close();
end;

procedure TIOChannelsTests.TestLockIsFreeAgainAfterUnlock;
var
  A, B: TFileChannel;
begin
  A := TFileChannel.Create(PathOf('lock2.db'), caReadWrite, cdCreateNew);
  B := TFileChannel.Create(PathOf('lock2.db'), caReadWrite, cdOpenExisting);
  AssertTrue('A locks', A.TryLock());
  AssertFalse('B is refused', B.TryLock());
  A.Unlock();
  AssertTrue('B locks after Unlock', B.TryLock());
  AssertFalse('A is refused now', A.TryLock());
  B.Unlock();
  B.Close();
  A.Close();
end;

procedure TIOChannelsTests.TestLockIsFreeAgainAfterClose;
var
  A, B: TFileChannel;
begin
  A := TFileChannel.Create(PathOf('lock3.db'), caReadWrite, cdCreateNew);
  B := TFileChannel.Create(PathOf('lock3.db'), caReadWrite, cdOpenExisting);
  AssertTrue('A locks', A.TryLock());
  A.Close();
  AssertTrue('B locks after A closed', B.TryLock());
  B.Close();
end;

procedure TIOChannelsTests.TestSharedLocksCoexist;
var
  A, B: TFileChannel;
begin
  A := TFileChannel.Create(PathOf('shared.db'), caReadWrite, cdCreateNew);
  B := TFileChannel.Create(PathOf('shared.db'), caRead, cdOpenExisting);
  AssertTrue('A shared', A.TryLock(False));
  AssertTrue('B shared too', B.TryLock(False));
  { a shared holder still writes through its own channel }
  WriteStr(A, 0, 'ok');
  AssertEquals('B reads it', 'ok', ReadStr(B, 0, 2));
  B.Close();
  A.Close();
end;

procedure TIOChannelsTests.TestSharedLockBlocksExclusive;
var
  A, B: TFileChannel;
begin
  A := TFileChannel.Create(PathOf('shared2.db'), caReadWrite, cdCreateNew);
  B := TFileChannel.Create(PathOf('shared2.db'), caReadWrite, cdOpenExisting);
  AssertTrue('A shared', A.TryLock(False));
  AssertFalse('B exclusive refused', B.TryLock(True));
  A.Unlock();
  AssertTrue('B exclusive after unlock', B.TryLock(True));
  B.Close();
  A.Close();
end;

procedure TIOChannelsTests.TestCloseIsIdempotent;
var
  Ch: TFileChannel;
begin
  Ch := TFileChannel.Create(PathOf('close.db'), caReadWrite, cdCreateNew);
  Ch.Close();
  AssertFalse('closed', Ch.IsOpen);
  Ch.Close();
  AssertFalse('still closed', Ch.IsOpen);
end;

procedure TIOChannelsTests.TestUseAfterCloseRaisesNamingFile;
var
  Ch: TFileChannel;
  Msg: string;
begin
  Ch := TFileChannel.Create(PathOf('closed.db'), caReadWrite, cdCreateNew);
  Ch.Close();
  Msg := '';
  try
    Ch.Size();
  except
    on E: EFileSystemError do
      Msg := E.Message;
  end;
  AssertContains('message names the file', PathOf('closed.db'), Msg);
end;

initialization
  RegisterTest(TIOChannelsTests);
end.
