{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit Migration.Rules;

{ Migration-analyser rules: report FPC / Delphi source constructs that Blaise
  rejects or treats differently, with the Blaise replacement, and for a
  'fix' finding the edits that make it (ADR-0146,
  docs/migration-analyser-design.adoc).

  The rules read tokens (Migration.Tokens), not a parse tree: the compiler's
  parser rejects the very constructs the rules look for, and the tokeniser
  evaluates no conditional directive, so code in every conditional branch
  is checked.

  Most rules are names: a table maps a name, in a context (a bare name, a
  call, a type position, a member after a dot), to a rule, a kind, a
  message and, for a fix, its replacement.  The rest have their own
  procedure below. }

interface

uses
  SysUtils, StrUtils, Generics.Collections, uPasTokeniser, Migration.Findings,
  Migration.Tokens;

const
  { D5: cdecl is the only calling-convention directive. }
  RuleCallingConvention = 'MIG-CALLCONV';

{ Run every rule over one source text. }
procedure AnalyseSource(const ASource, AFileName: string;
  AReport: TMigrationReport);

implementation

type
  TNameContext = (
    ncName,          { a bare name: not after '.', not declared by the file }
    ncCall,          { a bare name followed by '(' }
    ncType,          { a bare name after ':' or 'of' }
    ncMember,        { after '.' }
    ncMemberIndex,   { after '.', followed by '[' }
    ncMemberCall     { after '.', followed by '(' }
  );

  TNextCond = (nxAny, nxAngle, nxNotAngle);

  TNameRule = class
  public
    RuleId: string;
    Kind: TFindingKind;
    Context: TNameContext;
    Next: TNextCond;
    HasEdit: Boolean;
    Replacement: string;
    NeedUnit: string;
    { %s is the name as written }
    Message: string;
  end;

  TUnitMapKind = (umRename, umDrop, umRedesign);

  TUnitMap = class
  public
    Kind: TUnitMapKind;
    Target: string;
    Message: string;
  end;

  { One analysis: the tokens, and where findings go. }
  TRuleContext = class
  public
    T: TSourceTokens;
    FileName: string;
    Report: TMigrationReport;
    NL: string;
    function AddAt(ATok: TSrcToken; const ARule: string; AKind: TFindingKind;
      const AMsg: string): TMigrationFinding;
    function Add(I: Int; const ARule: string; AKind: TFindingKind;
      const AMsg: string): TMigrationFinding;
  end;

var
  GNames: TDictionary<string, TNameRule>;
  GUnits: TDictionary<string, TUnitMap>;

function TRuleContext.AddAt(ATok: TSrcToken; const ARule: string;
  AKind: TFindingKind; const AMsg: string): TMigrationFinding;
begin
  Result := Report.Add(FileName, ATok.Line, ATok.Col, ARule, AKind, AMsg);
end;

function TRuleContext.Add(I: Int; const ARule: string; AKind: TFindingKind;
  const AMsg: string): TMigrationFinding;
begin
  Result := Self.AddAt(T[I], ARule, AKind, AMsg);
end;

{ ---- tables ---- }

procedure Name(const AUpper, ARule: string; AKind: TFindingKind;
  AContext: TNameContext; const AMessage: string);
var
  R: TNameRule;
begin
  R := TNameRule.Create();
  R.RuleId := ARule;
  R.Kind := AKind;
  R.Context := AContext;
  R.Next := nxAny;
  R.HasEdit := False;
  R.Message := AMessage;
  GNames[AUpper] := R;
end;

{ A 'fix' name: replaced by AReplacement, which may need AUnit. }
procedure Rename(const AUpper, ARule: string; AContext: TNameContext;
  const AReplacement, AUnit, AMessage: string);
var
  R: TNameRule;
begin
  Name(AUpper, ARule, fkFix, AContext, AMessage);
  R := GNames[AUpper];
  R.HasEdit := True;
  R.Replacement := AReplacement;
  R.NeedUnit := AUnit;
end;

procedure TypeName(const AUpper, AReplacement: string);
begin
  Rename(AUpper, 'MIG-TYPENAME', ncName, AReplacement, '',
    '''%s'' is ''' + AReplacement + ''' in Blaise, the name of the same ' +
    'width (or add uses ClassicPascalTypes)');
end;

procedure RoutineRename(const AUpper, AReplacement, AUnit: string);
begin
  Rename(AUpper, 'MIG-RENAME', ncCall, AReplacement, AUnit,
    '''%s'' is ''' + AReplacement + '''' + ' in Blaise');
end;

procedure MapUnit(const AUpper: string; AKind: TUnitMapKind;
  const ATarget, AMessage: string);
var
  U: TUnitMap;
begin
  U := TUnitMap.Create();
  U.Kind := AKind;
  U.Target := ATarget;
  U.Message := AMessage;
  GUnits[AUpper] := U;
end;

procedure UnitRename(const AUpper, ATarget: string);
begin
  MapUnit(AUpper, umRename, ATarget, 'unit ''%s'' is ''' + ATarget +
    ''' in Blaise');
end;

procedure UnitDrop(const AUpper, AWhy: string);
begin
  MapUnit(AUpper, umDrop, '', 'unit ''%s'' is not needed in Blaise: ' + AWhy);
end;

procedure UnitRedesign(const AUpper, AMessage: string);
begin
  MapUnit(AUpper, umRedesign, '', AMessage);
end;

procedure BuildNames;
var
  R: TNameRule;
begin
  GNames := TDictionary<string, TNameRule>.Create();

  { MIG-TYPENAME: classic names, renamed to the same width (M-017, M-105) }
  TypeName('INTEGER', 'Int32');
  TypeName('LONGINT', 'Int32');
  TypeName('CARDINAL', 'UInt32');
  TypeName('LONGWORD', 'UInt32');
  TypeName('DWORD', 'UInt32');
  TypeName('WORD', 'UInt16');
  TypeName('SMALLINT', 'Int16');
  TypeName('SHORTINT', 'Int8');
  TypeName('QWORD', 'UInt64');
  TypeName('NATIVEINT', 'Int');
  TypeName('NATIVEUINT', 'UInt');
  TypeName('PTRINT', 'Int');
  TypeName('PTRUINT', 'UInt');
  TypeName('SINGLE', 'Float32');
  TypeName('DOUBLE', 'Float64');
  TypeName('REAL', 'Float64');
  TypeName('EXTENDED', 'Float64');
  TypeName('COMP', 'Int64');
  Name('CURRENCY', 'MIG-TYPENAME', fkReview, ncName,
    'Blaise has no ''%s'' type: use TDecimal (unit Numerics.Decimal), or ' +
    'TMoney (unit Numerics.Money) for an amount in a currency');

  { MIG-STRINGTYPE }
  Rename('ANSISTRING', 'MIG-STRINGTYPE', ncName, 'string', '',
    '''%s'' is ''string'' in Blaise, which has one string type, holding ' +
    'UTF-8');
  Rename('UTF8STRING', 'MIG-STRINGTYPE', ncName, 'string', '',
    '''%s'' is ''string'' in Blaise, which has one string type, holding ' +
    'UTF-8');
  Rename('RAWBYTESTRING', 'MIG-STRINGTYPE', ncName, 'string', '',
    '''%s'' is ''string'' in Blaise, which has one string type');
  Rename('PANSICHAR', 'MIG-STRINGTYPE', ncName, 'PChar', '',
    '''%s'' is ''PChar'' in Blaise');
  Name('UNICODESTRING', 'MIG-STRINGTYPE', fkReview, ncName,
    '''%s'' holds UTF-16; a Blaise string holds UTF-8: check index ' +
    'arithmetic and calls that expect UTF-16, then write ''string''');
  Name('WIDESTRING', 'MIG-STRINGTYPE', fkReview, ncName,
    '''%s'' holds UTF-16; a Blaise string holds UTF-8: check index ' +
    'arithmetic and calls that expect UTF-16, then write ''string''');
  Name('PWIDECHAR', 'MIG-STRINGTYPE', fkReview, ncName,
    '''%s'' points at UTF-16: for a Windows API taking UTF-16, convert ' +
    'with Encoding.UTF16');
  Name('SHORTSTRING', 'MIG-STRINGTYPE', fkReview, ncName,
    'Blaise has no ''%s'': write ''string''; code relying on the length ' +
    'byte or the 255-byte limit needs review');

  { MIG-CHAR (M-108) }
  Name('CHAR', 'MIG-CHAR', fkReview, ncName,
    'Blaise has no ''%s'' type: a byte of a string, S[N], is a Byte, and a ' +
    'character is a string');
  Name('ANSICHAR', 'MIG-CHAR', fkReview, ncName,
    'Blaise has no ''%s'' type: a byte of a string, S[N], is a Byte, and a ' +
    'character is a string');
  Name('WIDECHAR', 'MIG-CHAR', fkReview, ncName,
    'Blaise has no ''%s'' type: a byte of a string, S[N], is a Byte, and a ' +
    'character is a string');

  { MIG-RENAME (M-014, M-015, M-019, M-022, M-023, M-024, M-027) }
  RoutineRename('ANSILOWERCASE', 'LowerCase', '');
  RoutineRename('ANSIUPPERCASE', 'UpperCase', '');
  RoutineRename('ANSICOMPARETEXT', 'CompareText', '');
  RoutineRename('ANSICOMPARESTR', 'CompareStr', '');
  RoutineRename('ANSISAMETEXT', 'SameText', '');
  RoutineRename('ANSISTARTSSTR', 'StartsStr', 'StrUtils');
  RoutineRename('ANSIENDSSTR', 'EndsStr', 'StrUtils');
  RoutineRename('ANSISTARTSTEXT', 'StartsText', 'StrUtils');
  RoutineRename('ANSIENDSTEXT', 'EndsText', 'StrUtils');
  RoutineRename('ANSICONTAINSSTR', 'ContainsStr', 'StrUtils');
  RoutineRename('ANSICONTAINSTEXT', 'ContainsText', 'StrUtils');
  RoutineRename('STRINGOFCHAR', 'DupeString', 'StrUtils');
  RoutineRename('REPLACESTR', 'ReplaceAll', 'StrUtils');
  RoutineRename('CHDIR', 'SetCurrentDir', '');
  RoutineRename('FILEISREADONLY', 'not IsWritable', 'IO.Files');
  GNames['FILEISREADONLY'].Message := '''%s(P)'' is ''not IsWritable(P)'' ' +
    '(unit IO.Files) in Blaise';
  Rename('PATHDELIM', 'MIG-RENAME', ncName, 'DirectorySeparator', '',
    '''%s'' is ''DirectorySeparator'' in Blaise');
  Rename('SLINEBREAK', 'MIG-RENAME', ncName, 'LineEnding', '',
    '''%s'' is ''LineEnding'' in Blaise');
  Rename('TSTRINGS', 'MIG-RENAME', ncName, 'TStringList', '',
    'Blaise has no ''%s'': TStringList is the string list');
  Rename('TFPGLIST', 'MIG-RENAME', ncName, 'TList', 'Generics.Collections',
    '''%s'' is ''TList'' (unit Generics.Collections) in Blaise');
  GNames['TFPGLIST'].Next := nxAngle;
  Rename('TFPGOBJECTLIST', 'MIG-RENAME', ncName, 'TList',
    'Generics.Collections', '''%s'' is ''TList'' (unit ' +
    'Generics.Collections) in Blaise: a list keeps its objects alive under ARC');
  GNames['TFPGOBJECTLIST'].Next := nxAngle;

  { MIG-ROUTINE: conversions that are the identity, and routines with no
    one-for-one replacement }
  Rename('UTF8ENCODE', 'MIG-ROUTINE', ncCall, '', '',
    'strings hold UTF-8 already: ''%s'' is not needed');
  Rename('UTF8DECODE', 'MIG-ROUTINE', ncCall, '', '',
    'strings hold UTF-8 already: ''%s'' is not needed');
  Rename('ANSITOUTF8', 'MIG-ROUTINE', ncCall, '', '',
    'strings hold UTF-8 already: ''%s'' is not needed');
  Rename('UTF8TOANSI', 'MIG-ROUTINE', ncCall, '', '',
    'strings hold UTF-8 already: ''%s'' is not needed');
  Rename('UTF8TOSTRING', 'MIG-ROUTINE', ncCall, '', '',
    'strings hold UTF-8 already: ''%s'' is not needed');
  Name('SAMESTR', 'MIG-ROUTINE', fkReview, ncCall,
    'Blaise has no ''%s'': compare the strings with =');
  Name('ANSISAMESTR', 'MIG-ROUTINE', fkReview, ncCall,
    'Blaise has no ''%s'': compare the strings with =');
  Name('QUOTEDSTR', 'MIG-ROUTINE', fkReview, ncCall,
    'Blaise has no ''%s'': write '''''''' + ReplaceAll(S, '''''''', ' +
    ''''''''''') + '''''''' (StrUtils)');
  Name('FORMATFLOAT', 'MIG-ROUTINE', fkReview, ncCall,
    'Blaise has no ''%s'': use Format(''%%.2f'', [X]) or FloatToStrF');
  Name('STRPAS', 'MIG-ROUTINE', fkReview, ncCall,
    'Blaise has no ''%s'': string(P) converts a PChar');
  Name('GETTICKCOUNT', 'MIG-ROUTINE', fkReview, ncName,
    'Blaise has no ''%s'': measure time with InstantNow() and a TDuration ' +
    '(DateUtils)');
  Name('GETTICKCOUNT64', 'MIG-ROUTINE', fkReview, ncName,
    'Blaise has no ''%s'': measure time with InstantNow() and a TDuration ' +
    '(DateUtils)');
  Name('WORDCOUNT', 'MIG-ROUTINE', fkReview, ncCall,
    'Blaise has no ''%s'': split the string with SplitChar (StrUtils)');
  Name('EXTRACTWORD', 'MIG-ROUTINE', fkReview, ncCall,
    'Blaise has no ''%s'': split the string with SplitChar (StrUtils)');
  Name('REPLACETEXT', 'MIG-ROUTINE', fkReview, ncCall,
    'Blaise has no case-insensitive replace: ''%s'' needs a loop over ' +
    'Pos on upper-cased copies, or Text.Regex');
  Name('GETCURRENTDIR', 'MIG-ROUTINE', fkReview, ncName,
    '''%s'' ends with a directory separator in Blaise: check code that ' +
    'appends one or compares the result (M-025)');

  { MIG-INTFBASE }
  Rename('TINTERFACEDOBJECT', 'MIG-INTFBASE', ncName, 'TObject', '',
    'Blaise has no ''%s'': every class is reference-counted, so derive ' +
    'from TObject and list the interfaces');
  Name('TINTERFACEDPERSISTENT', 'MIG-INTFBASE', fkReview, ncName,
    'Blaise has no ''%s'': derive from TObject; Assign and AssignTo become ' +
    'ordinary methods');
  Name('TPERSISTENT', 'MIG-INTFBASE', fkReview, ncName,
    'Blaise has no ''%s'': derive from TObject; Assign and AssignTo become ' +
    'ordinary methods');

  { MIG-VARIANT, MIG-FILLCHAR, MIG-LIST }
  Name('VARIANT', 'MIG-VARIANT', fkReview, ncName,
    'Blaise has no ''%s'': use overloads or generics, array of const for a ' +
    'parameter that takes values of several types, or a record with a kind ' +
    'field and a field for each kind');
  Name('OLEVARIANT', 'MIG-VARIANT', fkReview, ncName,
    'Blaise has no ''%s'': use overloads or generics, array of const for a ' +
    'parameter that takes values of several types, or a record with a kind ' +
    'field and a field for each kind');
  Name('FILLCHAR', 'MIG-FILLCHAR', fkReview, ncCall,
    'Blaise has no ''%s'': use FillByte(Dest, Count, Value), with Value a ' +
    'Byte; after New(P) nothing is needed, as New zero-fills (M-109)');
  Name('TLIST', 'MIG-LIST', fkReview, ncName,
    'an untyped ''%s'': use TList<T> (Generics.Collections), which needs ' +
    'no casts (M-007)');
  GNames['TLIST'].Next := nxNotAngle;
  Name('TFPLIST', 'MIG-LIST', fkReview, ncName,
    'Blaise has no ''%s'': use TList<T> (Generics.Collections), which needs ' +
    'no casts (M-007)');
  GNames['TFPLIST'].Next := nxNotAngle;
  Name('TFPGMAP', 'MIG-LIST', fkReview, ncName,
    'Blaise has no ''%s'': use TDictionary<K, V> (Generics.Collections); ' +
    'its methods differ (TryGetValue, ContainsKey, Items[K])');

  { MIG-STREAM (M-029, M-104) }
  R := nil;
  Name('TSTREAM', 'MIG-STREAM', fkRedesign, ncName,
    'Blaise has no ''%s'': unit Streams has one-way input and output ' +
    'streams (TFileInputStream, TFileOutputStream, TMemoryInputStream, ' +
    'TMemoryOutputStream) with Seek, and TStreamReader for lines');
  Name('TFILESTREAM', 'MIG-STREAM', fkRedesign, ncName,
    'Blaise has no ''%s'': use TFileInputStream or TFileOutputStream ' +
    '(unit Streams), or ReadFile and WriteFile for a whole file');
  Name('TMEMORYSTREAM', 'MIG-STREAM', fkRedesign, ncName,
    'Blaise has no ''%s'': use TMemoryInputStream or TMemoryOutputStream ' +
    '(unit Streams); to compare files, ReadFile and a string comparison');
  Name('TSTRINGSTREAM', 'MIG-STREAM', fkRedesign, ncName,
    'Blaise has no ''%s'': a TMemoryOutputStream collects bytes, and a ' +
    'TMemoryInputStream reads a string (unit Streams)');
  Name('TBYTESSTREAM', 'MIG-STREAM', fkRedesign, ncName,
    'Blaise has no ''%s'': use TMemoryInputStream or TMemoryOutputStream ' +
    '(unit Streams)');
  Name('THANDLESTREAM', 'MIG-STREAM', fkRedesign, ncName,
    'Blaise has no ''%s'': TFileInputStream.FromHandle and ' +
    'TFileOutputStream.FromHandle borrow a descriptor (unit Streams)');
  Name('TRESOURCESTREAM', 'MIG-STREAM', fkRedesign, ncName,
    'Blaise has no resources: embed the file with {$EMBEDSTR} and read it ' +
    'as a string');
  Name('TCUSTOMMEMORYSTREAM', 'MIG-STREAM', fkRedesign, ncName,
    'Blaise has no ''%s'': use TMemoryInputStream or TMemoryOutputStream ' +
    '(unit Streams)');

  { MIG-TEXTFILE (M-032) }
  Name('TEXTFILE', 'MIG-TEXTFILE', fkRedesign, ncName,
    'Blaise has no ''%s'': read a file with ReadFile and SplitLines ' +
    '(StrUtils) or a TStreamReader (Streams); write it with WriteFile or a ' +
    'TFileOutputStream');
  Name('TEXT', 'MIG-TEXTFILE', fkRedesign, ncType,
    'Blaise has no ''%s'' file type: read a file with ReadFile and ' +
    'SplitLines (StrUtils) or a TStreamReader (Streams)');
  Name('ASSIGNFILE', 'MIG-TEXTFILE', fkRedesign, ncCall,
    'Blaise has no ''%s'': read a file with ReadFile and SplitLines ' +
    '(StrUtils) or a TStreamReader (Streams); write it with WriteFile');
  Name('CLOSEFILE', 'MIG-TEXTFILE', fkRedesign, ncCall,
    'Blaise has no ''%s'': streams are closed when released');

  { MIG-FINDFIRST }
  Name('FINDFIRST', 'MIG-FINDFIRST', fkRedesign, ncCall,
    'Blaise has no ''%s'': FindFiles (IO.Files) returns the matching files ' +
    'as a list, and ListDirectory one directory''s entries');
  Name('FINDNEXT', 'MIG-FINDFIRST', fkRedesign, ncCall,
    'Blaise has no ''%s'': FindFiles (IO.Files) returns the matching files ' +
    'as a list');
  Name('FINDCLOSE', 'MIG-FINDFIRST', fkRedesign, ncCall,
    'Blaise has no ''%s'': FindFiles (IO.Files) returns a list');
  Name('TSEARCHREC', 'MIG-FINDFIRST', fkRedesign, ncName,
    'Blaise has no ''%s'': ListDirectory (IO.Files) returns TDirEntry ' +
    'records with the kind, size and time');

  { MIG-STRINGLIST }
  Name('VALUES', 'MIG-STRINGLIST', fkRedesign, ncMemberIndex,
    'Blaise''s TStringList has no ''%s'': keep name-value pairs in a ' +
    'TDictionary<string, string> (Generics.Collections)');
  Name('NAMES', 'MIG-STRINGLIST', fkRedesign, ncMemberIndex,
    'Blaise''s TStringList has no ''%s'': keep name-value pairs in a ' +
    'TDictionary<string, string> (Generics.Collections)');
  Name('VALUEFROMINDEX', 'MIG-STRINGLIST', fkRedesign, ncMemberIndex,
    'Blaise''s TStringList has no ''%s'': keep name-value pairs in a ' +
    'TDictionary<string, string> (Generics.Collections)');
  Name('INDEXOFNAME', 'MIG-STRINGLIST', fkRedesign, ncMemberCall,
    'Blaise''s TStringList has no ''%s'': keep name-value pairs in a ' +
    'TDictionary<string, string> and use ContainsKey');
  Name('NAMEVALUESEPARATOR', 'MIG-STRINGLIST', fkRedesign, ncMember,
    'Blaise''s TStringList has no ''%s'': keep name-value pairs in a ' +
    'TDictionary<string, string>');
  Name('DELIMITER', 'MIG-STRINGLIST', fkRedesign, ncMember,
    'Blaise''s TStringList has no ''%s'': split with SplitChar and join ' +
    'with JoinStr or JoinList (StrUtils)');
  Name('STRICTDELIMITER', 'MIG-STRINGLIST', fkRedesign, ncMember,
    'Blaise''s TStringList has no ''%s'': split with SplitChar and join ' +
    'with JoinStr or JoinList (StrUtils)');
  Name('DELIMITEDTEXT', 'MIG-STRINGLIST', fkRedesign, ncMember,
    'Blaise''s TStringList has no ''%s'': split with SplitChar and join ' +
    'with JoinStr or JoinList (StrUtils)');

  { MIG-DATETIME (M-021, M-028) }
  Name('NOW', 'MIG-DATETIME', fkRedesign, ncName,
    'Blaise''s dates and times are records, not a Float64: ''%s'' is ' +
    'InstantNow() for a point in time, LocalNow(SystemOffset()) for the ' +
    'local date and time (DateUtils)');
  Name('FORMATDATETIME', 'MIG-DATETIME', fkRedesign, ncCall,
    'Blaise has no ''%s'': format the fields of a TDate, TTime or ' +
    'TDateTime record (DateUtils) with Format');
  Name('DATETIMETOSTR', 'MIG-DATETIME', fkRedesign, ncCall,
    'Blaise has no ''%s'': format the fields of a TDateTime record ' +
    '(DateUtils)');
  Name('DATETOSTR', 'MIG-DATETIME', fkRedesign, ncCall,
    'Blaise has no ''%s'': format the fields of a TDate record (DateUtils)');
  Name('TIMETOSTR', 'MIG-DATETIME', fkRedesign, ncCall,
    'Blaise has no ''%s'': format the fields of a TTime record (DateUtils)');
  Name('STRTODATE', 'MIG-DATETIME', fkRedesign, ncCall,
    'Blaise has no ''%s'': ParseDate (DateUtils) reads ISO 8601');
  Name('STRTODATETIME', 'MIG-DATETIME', fkRedesign, ncCall,
    'Blaise has no ''%s'': ParseDateTime (DateUtils) reads ISO 8601');
  Name('ENCODEDATE', 'MIG-DATETIME', fkRedesign, ncCall,
    'Blaise has no ''%s'': MakeDate (DateUtils) makes a TDate record');
  Name('ENCODETIME', 'MIG-DATETIME', fkRedesign, ncCall,
    'Blaise has no ''%s'': MakeTime (DateUtils) makes a TTime record');
  Name('DECODEDATE', 'MIG-DATETIME', fkRedesign, ncCall,
    'Blaise has no ''%s'': a TDate record has Year, Month and Day fields');
  Name('DECODETIME', 'MIG-DATETIME', fkRedesign, ncCall,
    'Blaise has no ''%s'': a TTime record has Hour, Minute and Second ' +
    'fields');
  Name('INCDAY', 'MIG-DATETIME', fkRedesign, ncCall,
    'Blaise has no ''%s'': DateAddDays (DateUtils) adds days to a TDate');
end;

procedure BuildUnits;
const
  Gui = 'Blaise has no LCL or VCL: the user interface is rewritten';
begin
  GUnits := TDictionary<string, TUnitMap>.Create();
  UnitRename('FGL', 'Generics.Collections');
  UnitRename('FPCUNIT', 'blaise.testing');
  UnitRename('TESTFRAMEWORK', 'blaise.testing');
  UnitRename('CONSOLETESTRUNNER', 'blaise.testing.runner.text');
  UnitRename('TEXTTESTRUNNER', 'blaise.testing.runner.text');
  UnitDrop('TESTREGISTRY', 'RegisterTest is in blaise.testing');
  UnitDrop('CTHREADS', 'threads need no unit');
  UnitDrop('CMEM', 'Blaise has its own memory manager');
  UnitDrop('CWSTRING', 'strings are UTF-8 and need no widestring manager');
  UnitDrop('HEAPTRC', 'compile with --debug to report leaks');
  UnitRename('SYSTEM.SYSUTILS', 'SysUtils');
  UnitRename('SYSTEM.CLASSES', 'Classes');
  UnitRename('SYSTEM.STRUTILS', 'StrUtils');
  UnitRename('SYSTEM.MATH', 'Math');
  UnitRename('SYSTEM.DATEUTILS', 'DateUtils');
  UnitRename('SYSTEM.GENERICS.COLLECTIONS', 'Generics.Collections');
  UnitRename('SYSTEM.GENERICS.DEFAULTS', 'Generics.Defaults');
  UnitRename('SYSTEM.CONTNRS', 'Contnrs');

  UnitRedesign('DOM', 'unit ''%s'': use Xml.Types, Xml.Reader and ' +
    'Xml.Writer, a document model of their own rather than the W3C DOM');
  UnitRedesign('XMLREAD', 'unit ''%s'': use Xml.Reader, which builds an ' +
    'Xml.Types document');
  UnitRedesign('XMLWRITE', 'unit ''%s'': use Xml.Writer');
  UnitRedesign('XMLUTILS', 'unit ''%s'': use Xml.Types');
  UnitRedesign('FPJSON', 'unit ''%s'': use Json.Types, Json.Reader and ' +
    'Json.Writer: close to fpjson, but AsInteger is AsInt64, Items needs a ' +
    'cast to TJSONArray, and Get(Name, Default) is Find with a default ' +
    '(M-112)');
  UnitRedesign('JSONPARSER', 'unit ''%s'': use Json.Reader');
  UnitRedesign('SYSTEM.JSON', 'unit ''%s'': use Json.Types, Json.Reader ' +
    'and Json.Writer');
  UnitRedesign('ZIPPER', 'unit ''%s'': use Compression.Zip; ' +
    'TZipWriter.AddFile(Name, DiskPath) takes its arguments in the other ' +
    'order from AddFileEntry (M-016)');
  UnitRedesign('SYSTEM.ZIP', 'unit ''%s'': use Compression.Zip');
  UnitRedesign('FPHTTPCLIENT', 'unit ''%s'': use Net.Http.Client; ' +
    'THttpClient.Request returns nil on a failed connection rather than ' +
    'raising (M-033)');
  UnitRedesign('SYSTEM.NET.HTTPCLIENT', 'unit ''%s'': use Net.Http.Client');
  UnitRedesign('OPENSSLSOCKETS', 'unit ''%s'': use Net.Http.Client.Tls, ' +
    'and call InstallOpenSSLProvider() before the first https request ' +
    '(M-034)');
  UnitRedesign('SSLSOCKETS', 'unit ''%s'': use Net.Tls');
  UnitRedesign('OPENSSL', 'unit ''%s'': use Net.Tls');
  UnitRedesign('SSOCKETS', 'unit ''%s'': use Net.Sockets or Net.Tcp');
  UnitRedesign('REGEXPR', 'unit ''%s'': use Text.Regex (TRegex, TMatch)');
  UnitRedesign('SYSTEM.REGULAREXPRESSIONS', 'unit ''%s'': use Text.Regex');
  UnitRedesign('BASE64', 'unit ''%s'': use Encoding.Base64');
  UnitRedesign('SYSTEM.NETENCODING', 'unit ''%s'': use Encoding.Base64');
  UnitRedesign('BASEUNIX', 'unit ''%s'': use IO.Files and Platform.Info, ' +
    'or a unit of your own declaring the C calls with external ''c''');
  UnitRedesign('UNIX', 'unit ''%s'': use IO.Files and Platform.Info, ' +
    'or a unit of your own declaring the C calls with external ''c''');
  UnitRedesign('LINUX', 'unit ''%s'': declare the calls you need with ' +
    'external ''c''');
  UnitRedesign('WINDOWS', 'unit ''%s'': declare the Win32 calls you need ' +
    'with external');
  UnitRedesign('WINAPI.WINDOWS', 'unit ''%s'': declare the Win32 calls ' +
    'you need with external');
  UnitRedesign('SYNCOBJS', 'unit ''%s'': TCriticalSection and TEvent are ' +
    'in Classes');
  UnitRedesign('SYSTEM.SYNCOBJS', 'unit ''%s'': TCriticalSection and ' +
    'TEvent are in Classes');
  UnitRedesign('VARIANTS', 'unit ''%s'': Blaise has no Variant type');
  UnitRedesign('SYSTEM.VARIANTS', 'unit ''%s'': Blaise has no Variant type');
  UnitRedesign('LAZUTF8', 'unit ''%s'': strings are UTF-8, and StrUtils has ' +
    'the code-point routines');
  UnitRedesign('LAZFILEUTILS', 'unit ''%s'': use IO.Files');
  UnitRedesign('FILEUTIL', 'unit ''%s'': use IO.Files');
  UnitRedesign('FORMS', Gui);
  UnitRedesign('CONTROLS', Gui);
  UnitRedesign('GRAPHICS', Gui);
  UnitRedesign('DIALOGS', Gui);
  UnitRedesign('STDCTRLS', Gui);
  UnitRedesign('EXTCTRLS', Gui);
  UnitRedesign('COMCTRLS', Gui);
  UnitRedesign('MENUS', Gui);
  UnitRedesign('LCLTYPE', Gui);
  UnitRedesign('LCLINTF', Gui);
  UnitRedesign('INTERFACES', Gui);
end;

function UnitMapFor(const AUpper: string): TUnitMap;
begin
  if GUnits.ContainsKey(AUpper) then
    Result := GUnits[AUpper]
  else if StartsText('VCL.', AUpper) or StartsText('FMX.', AUpper) then
    Result := GUnits['FORMS']
  else
    Result := nil;
end;

{ ---- helpers ---- }

function IsStatementEnd(ATok: TSrcToken): Boolean;
begin
  Result := ATok.IsSym(';') or ATok.IsSym(')') or ATok.IsSym(',') or
    (ATok.Kind = fptkEOF) or
    ((ATok.Upper = 'END') or (ATok.Upper = 'ELSE') or
     (ATok.Upper = 'UNTIL') or (ATok.Upper = 'EXCEPT') or
     (ATok.Upper = 'FINALLY'));
end;

{ A bare name: not after '.', not declared by the file, not a unit name. }
function IsBareName(C: TRuleContext; I: Int): Boolean;
begin
  Result := C.T[I].IsWord() and not C.T[I - 1].IsSym('.') and
    not C.T.Declares(C.T[I].Upper) and not C.T.InUses(I);
end;

function IsRoutineKeyword(const AUpper: string): Boolean;
begin
  Result := (AUpper = 'PROCEDURE') or (AUpper = 'FUNCTION') or
    (AUpper = 'CONSTRUCTOR') or (AUpper = 'DESTRUCTOR') or
    (AUpper = 'OPERATOR');
end;

{ Make sure the file names AUnit in a uses clause: add it to the first
  clause, or add a clause after 'interface' or the program heading. }
procedure EnsureUnit(C: TRuleContext; F: TMigrationFinding;
  const AUnit: string);
var
  I, J: Int;
  M: TUnitMap;
  Clause: TUsesClause;
begin
  if (AUnit = '') or C.T.HasUnit(AUnit) then
    Exit;
  for I := 0 to C.T.UsesClauses.Count - 1 do
    for J := 0 to C.T.UsesClauses[I].Items.Count - 1 do
    begin
      M := UnitMapFor(C.T.UsesClauses[I].Items[J].Upper);
      if (M <> nil) and (M.Kind = umRename) and SameText(M.Target, AUnit) then
        Exit;
    end;
  if C.T.UsesClauses.Count > 0 then
  begin
    Clause := C.T.UsesClauses[0];
    if Clause.SemiTok >= 0 then
      F.AddEdit(C.T[Clause.SemiTok].Offset, 0, ', ' + AUnit);
    Exit;
  end;
  for I := 0 to C.T.Count() - 1 do
  begin
    if (C.T[I].Upper = 'INTERFACE') and C.T[I - 1].IsSym(';') then
    begin
      F.AddEdit(C.T[I].EndOffset(), 0, C.NL + C.NL + 'uses' + C.NL + '  ' +
        AUnit + ';');
      Exit;
    end;
    if ((C.T[I].Upper = 'PROGRAM') or (C.T[I].Upper = 'LIBRARY')) and
       (I = 0) then
    begin
      J := I;
      while (J < C.T.Count()) and not C.T[J].IsSym(';') do
        Inc(J);
      if J < C.T.Count() then
        F.AddEdit(C.T[J].EndOffset(), 0, C.NL + C.NL + 'uses' + C.NL +
          '  ' + AUnit + ';');
      Exit;
    end;
  end;
end;

{ The top-level arguments of the call whose '(' is at AOpen and ')' at
  AClose: each as the index of its first and last token. }
procedure SplitArgs(C: TRuleContext; AOpen, AClose: Int;
  AFirst, ALast: TList<Int>);
var
  I, Depth, Start: Int;
begin
  Depth := 0;
  Start := AOpen + 1;
  for I := AOpen + 1 to AClose - 1 do
  begin
    if C.T[I].IsSym('(') or C.T[I].IsSym('[') then
      Inc(Depth)
    else if C.T[I].IsSym(')') or C.T[I].IsSym(']') then
      Dec(Depth)
    else if (Depth = 0) and C.T[I].IsSym(',') then
    begin
      AFirst.Add(Start);
      ALast.Add(I - 1);
      Start := I + 1;
    end;
  end;
  if Start <= AClose - 1 then
  begin
    AFirst.Add(Start);
    ALast.Add(AClose - 1);
  end;
end;

{ ---- names ---- }

procedure CheckNames(C: TRuleContext);
var
  I: Int;
  R: TNameRule;
  T: TSrcToken;
  Ok: Boolean;
  F: TMigrationFinding;
begin
  for I := 0 to C.T.Count() - 1 do
  begin
    T := C.T[I];
    if not T.IsWord() or not GNames.ContainsKey(T.Upper) then
      Continue;
    R := GNames[T.Upper];
    case R.Context of
      ncName: Ok := IsBareName(C, I);
      ncCall: Ok := IsBareName(C, I) and C.T[I + 1].IsSym('(');
      ncType: Ok := IsBareName(C, I) and
        (C.T[I - 1].IsSym(':') or (C.T[I - 1].Upper = 'OF'));
      ncMember: Ok := C.T[I - 1].IsSym('.');
      ncMemberIndex: Ok := C.T[I - 1].IsSym('.') and C.T[I + 1].IsSym('[');
    else
      Ok := C.T[I - 1].IsSym('.') and C.T[I + 1].IsSym('(');
    end;
    if Ok and (R.Next = nxAngle) then
      Ok := C.T[I + 1].IsSym('<');
    if Ok and (R.Next = nxNotAngle) then
      Ok := not C.T[I + 1].IsSym('<');
    if not Ok then
      Continue;
    F := C.Add(I, R.RuleId, R.Kind, Format(R.Message, [T.Text]));
    if R.HasEdit then
    begin
      C.T.ReplaceTok(F, I, R.Replacement);
      EnsureUnit(C, F, R.NeedUnit);
    end;
  end;
end;

{ ---- calling conventions ---- }

function IsRemovedConvention(const AUpper: string): Boolean;
begin
  Result := (AUpper = 'STDCALL') or (AUpper = 'SAFECALL') or
    (AUpper = 'REGISTER') or (AUpper = 'PASCAL');
end;

{ The routine directives of FPC, Delphi and Blaise.  A token after a header's
  closing semicolon that is none of these ends the directive list. }
function IsRoutineDirective(const AUpper: string): Boolean;
begin
  Result := (AUpper = 'CDECL') or (AUpper = 'INLINE') or
    (AUpper = 'OVERLOAD') or (AUpper = 'VIRTUAL') or
    (AUpper = 'OVERRIDE') or (AUpper = 'ABSTRACT') or
    (AUpper = 'REINTRODUCE') or (AUpper = 'FINAL') or
    (AUpper = 'STATIC') or (AUpper = 'ASSEMBLER') or
    (AUpper = 'NOSTACKFRAME') or (AUpper = 'VARARGS') or
    (AUpper = 'FORWARD') or (AUpper = 'EXTERNAL') or
    (AUpper = 'DEPRECATED') or (AUpper = 'PLATFORM') or
    (AUpper = 'EXPERIMENTAL') or (AUpper = 'UNIMPLEMENTED') or
    (AUpper = 'LIBRARY') or (AUpper = 'MESSAGE') or
    (AUpper = 'DYNAMIC') or (AUpper = 'EXPORT') or
    (AUpper = 'LOCAL') or (AUpper = 'FAR') or (AUpper = 'NEAR') or
    (AUpper = 'PUBLIC') or (AUpper = 'ALIAS') or
    (AUpper = 'DISPID') or (AUpper = 'WINAPI') or
    (AUpper = 'NORETURN') or (AUpper = 'INTERRUPT') or
    (AUpper = 'IOCHECK') or (AUpper = 'VECTORCALL') or
    (AUpper = 'CPPDECL') or (AUpper = 'MWPASCAL') or
    (AUpper = 'SAVEREGISTERS') or (AUpper = 'OLDFPCCALL') or
    (AUpper = 'COMPILERPROC') or (AUpper = 'NODEBUG');
end;

function ConventionAdvice(const AUpper: string): string;
begin
  if (AUpper = 'STDCALL') or (AUpper = 'SAFECALL') then
    Result := 'replace it with ''cdecl'', the only Blaise calling-convention ' +
      'directive'
  else
    Result := 'delete it: a routine without a directive uses the Blaise ' +
      'convention (''cdecl'' is only for C interop)';
end;

type
  TScanState = (ssCode, ssHeader, ssDirectives);

procedure CheckCallingConventions(C: TRuleContext);
var
  I, Depth: Int;
  T: TSrcToken;
  State: TScanState;
  Upper: string;
  InDirective: Boolean;
  F: TMigrationFinding;
begin
  State := ssCode;
  Depth := 0;
  InDirective := False;
  for I := 0 to C.T.Count() - 1 do
  begin
    T := C.T[I];
    Upper := T.Upper;
    case State of
      ssCode:
        if T.IsWord() and IsRoutineKeyword(Upper) then
        begin
          State := ssHeader;
          Depth := 0;
        end;
      ssHeader:
        begin
          if T.IsSym('(') or T.IsSym('[') then
            Inc(Depth)
          else if T.IsSym(')') or T.IsSym(']') then
            Dec(Depth)
          else if (Depth = 0) and ((Upper = 'BEGIN') or (Upper = 'VAR') or
                  (Upper = 'CONST') or (Upper = 'ASM')) then
            { an anonymous method: a body, not a directive list, follows }
            State := ssCode
          else if (Depth = 0) and T.IsSym(';') then
          begin
            State := ssDirectives;
            InDirective := False;
          end;
        end;
      ssDirectives:
        if InDirective then
        begin
          { skip the directive's arguments: external 'lib' name 'x', ... }
          if T.IsSym(';') then
            InDirective := False;
        end
        else if T.IsWord() and IsRemovedConvention(Upper) then
        begin
          F := C.Add(I, RuleCallingConvention, fkFix,
            Format('''%s'' is not a Blaise calling-convention directive: %s',
              [LowerCase(T.Text), ConventionAdvice(Upper)]));
          if (Upper = 'STDCALL') or (Upper = 'SAFECALL') then
            C.T.ReplaceTok(F, I, 'cdecl')
          else if C.T[I + 1].IsSym(';') then
            C.T.DeleteSpan(F, T.Offset, C.T[I + 1].EndOffset())
          else
            C.T.DeleteSpan(F, T.Offset, T.EndOffset());
          InDirective := True;
        end
        else if T.IsWord() and IsRoutineDirective(Upper) then
          InDirective := True
        else if T.IsWord() and IsRoutineKeyword(Upper) then
        begin
          State := ssHeader;
          Depth := 0;
        end
        else
          State := ssCode;
    end;
  end;
end;

{ ---- directives ---- }

type
  TDirectiveAction = (daNone, daDelete, daReview);

procedure ClassifyDirective(D: TSrcToken; out AAction: TDirectiveAction;
  out ARule, AMessage: string);
var
  N, A, AU: string;
begin
  N := D.DirectiveName();
  A := D.DirectiveArg();
  AU := UpperCase(A);
  AAction := daNone;
  ARule := '';
  AMessage := '';
  if (N = 'MODE') or (N = 'MODESWITCH') then
  begin
    AAction := daDelete;
    ARule := 'MIG-DIRECTIVE';
    AMessage := Format('''%s'' is not needed: Blaise has one language mode',
      [D.Text]);
  end
  else if (N = 'H') and (A = '+') or (N = 'LONGSTRINGS') and (AU = 'ON') then
  begin
    AAction := daDelete;
    ARule := 'MIG-DIRECTIVE';
    AMessage := Format('''%s'' is not needed: Blaise has one string type',
      [D.Text]);
  end
  else if (N = 'H') and (A = '-') or (N = 'LONGSTRINGS') and (AU = 'OFF') then
  begin
    AAction := daReview;
    ARule := 'MIG-STRINGTYPE';
    AMessage := Format('''%s'' selects short strings, which Blaise does not ' +
      'have: code relying on the 255-byte limit or the length byte needs ' +
      'review', [D.Text]);
  end
  else if N = 'INTERFACES' then
  begin
    AAction := daDelete;
    ARule := 'MIG-DIRECTIVE';
    AMessage := Format('''%s'' is not needed: Blaise interfaces are ' +
      'reference-counted under ARC (M-101)', [D.Text]);
  end
  else if (N = 'IF') or (N = 'ELSEIF') or (N = 'IFEND') then
  begin
    AAction := daReview;
    ARule := 'MIG-CONDITION';
    AMessage := Format('''%s'': conditional compilation tests only whether ' +
      'a symbol is defined: write {$IFDEF symbol} or {$IFNDEF symbol}, nested ' +
      'for and, one after another for or, and {$DEFINE} a symbol to name a ' +
      'condition', [D.Text]);
  end
  else if ((N = 'I') or (N = 'INCLUDE')) and (A <> '') and
          (A <> '+') and (A <> '-') then
  begin
    AAction := daReview;
    ARule := 'MIG-INCLUDE';
    if StartsStr('%', A) then
      AMessage := Format('''%s'': Blaise has no compile-time %%...%% ' +
        'values: take the target from Platform.Info at run time, or choose ' +
        'a constant with {$IFDEF DARWIN}, {$IFDEF CPUAARCH64} and so on ' +
        '(M-030)', [D.Text])
    else
      AMessage := Format('''%s'': Blaise has no include files: make the ' +
        'shared declarations a unit, or embed a text file with {$EMBEDSTR} ' +
        '(M-113)', [D.Text]);
  end
  else if ((N = 'R') or (N = 'RESOURCE')) and (A <> '') and
          (A <> '+') and (A <> '-') then
  begin
    AAction := daReview;
    ARule := 'MIG-RESOURCE';
    AMessage := Format('''%s'': Blaise has no resource files: embed a file ' +
      'with {$EMBEDSTR}', [D.Text]);
  end;
end;

procedure CheckDirectives(C: TRuleContext);
var
  I, J, K, LineFirst, LineLast: Int;
  D: TSrcToken;
  Action, Other: TDirectiveAction;
  Rule, Msg, R2, M2: string;
  F: TMigrationFinding;
  WholeLine, CodeOnLine: Boolean;
  Handled: TList<Int>;
begin
  Handled := TList<Int>.Create();
  for I := 0 to C.T.DirectiveCount() - 1 do
  begin
    D := C.T.Directive(I);
    ClassifyDirective(D, Action, Rule, Msg);
    if Action = daNone then
      Continue;
    F := C.AddAt(D, Rule, fkReview, Msg);
    if Action = daReview then
      Continue;
    F.Kind := fkFix;
    if Handled.IndexOf(I) >= 0 then
      Continue;
    { the directives on this line: if all of them go and no code shares the
      line, the line goes in one edit }
    LineFirst := I;
    while (LineFirst > 0) and (C.T.Directive(LineFirst - 1).Line = D.Line) do
      Dec(LineFirst);
    LineLast := I;
    while (LineLast < C.T.DirectiveCount() - 1) and
          (C.T.Directive(LineLast + 1).Line = D.Line) do
      Inc(LineLast);
    WholeLine := True;
    for J := LineFirst to LineLast do
    begin
      ClassifyDirective(C.T.Directive(J), Other, R2, M2);
      if Other <> daDelete then
        WholeLine := False;
    end;
    CodeOnLine := False;
    for K := 0 to C.T.Count() - 1 do
      if C.T[K].Line = D.Line then
        CodeOnLine := True;
    if WholeLine and not CodeOnLine and (LineFirst < LineLast) then
    begin
      C.T.DeleteRaw(F, C.T.Directive(LineFirst).Offset,
        C.T.Directive(LineLast).EndOffset());
      for J := LineFirst to LineLast do
        Handled.Add(J);
    end
    else
      C.T.DeleteSpan(F, D.Offset, D.EndOffset());
  end;
end;

{ ---- uses clauses ---- }

function IsOpenDirective(D: TSrcToken): Boolean;
var
  N: string;
begin
  N := D.DirectiveName();
  Result := (N = 'IFDEF') or (N = 'IFNDEF') or (N = 'IF') or (N = 'IFOPT');
end;

function IsCloseDirective(D: TSrcToken): Boolean;
var
  N: string;
begin
  N := D.DirectiveName();
  Result := (N = 'ENDIF') or (N = 'IFEND');
end;

{ Widen [AStart, AEnd) over adjacent directives until the conditional
  directives inside it balance.  False when they cannot. }
function BalanceSpan(C: TRuleContext; var AStart, AEnd: Int): Boolean;
var
  I, Opens, Closes, Guard: Int;
  D: TSrcToken;
  Changed: Boolean;
begin
  Guard := 0;
  repeat
    Opens := 0;
    Closes := 0;
    for I := 0 to C.T.DirectiveCount() - 1 do
    begin
      D := C.T.Directive(I);
      if (D.Offset >= AStart) and (D.Offset < AEnd) then
      begin
        if IsOpenDirective(D) then
          Inc(Opens)
        else if IsCloseDirective(D) then
          Inc(Closes)
        else if (D.DirectiveName() = 'ELSE') or
                (D.DirectiveName() = 'ELSEIF') then
          Exit(False);
      end;
    end;
    if Opens = Closes then
      Exit(True);
    Changed := False;
    if Opens > Closes then
    begin
      { take the next directive, if no code comes before it }
      for I := 0 to C.T.DirectiveCount() - 1 do
      begin
        D := C.T.Directive(I);
        if (D.Offset >= AEnd) and not Changed then
        begin
          if C.T.Source <> '' then
            AEnd := D.EndOffset();
          Changed := True;
        end;
      end;
    end
    else
    begin
      for I := C.T.DirectiveCount() - 1 downto 0 do
      begin
        D := C.T.Directive(I);
        if (D.EndOffset() <= AStart) and not Changed then
        begin
          AStart := D.Offset;
          Changed := True;
        end;
      end;
    end;
    Inc(Guard);
  until not Changed or (Guard > 4);
  Result := False;
end;

{ True when no code token lies in [AStart, AEnd) except those of the items
  being deleted, which are between AFirstTok and ALastTok. }
function OnlyItemCode(C: TRuleContext; AStart, AEnd, AFirstTok,
  ALastTok: Int): Boolean;
var
  I: Int;
begin
  for I := 0 to C.T.Count() - 1 do
    if (C.T[I].Offset >= AStart) and (C.T[I].Offset < AEnd) and
       ((I < AFirstTok) or (I > ALastTok)) and not C.T[I].IsSym(',') then
      Exit(False);
  Result := True;
end;

procedure DeleteUnitSpan(C: TRuleContext; F: TMigrationFinding;
  AStart, AEnd, AFirstTok, ALastTok: Int; ALineAware: Boolean);
var
  A, B: Int;
begin
  A := AStart;
  B := AEnd;
  if not BalanceSpan(C, A, B) or
     not OnlyItemCode(C, A, B, AFirstTok, ALastTok) then
  begin
    F.Kind := fkReview;
    F.Message := F.Message + '; remove it by hand (a conditional directive ' +
      'guards it)';
    Exit;
  end;
  if ALineAware then
    C.T.DeleteSpan(F, A, B)
  else
    C.T.DeleteRaw(F, A, B);
end;

procedure CheckUsesClause(C: TRuleContext; AClause: TUsesClause;
  ASeen: TDictionary<string, Boolean>);
var
  I, J, N, RunEnd, After, Before: Int;
  Item: TUsesItem;
  M: TUnitMap;
  Drop: TList<Boolean>;
  Finding: TList<TMigrationFinding>;
  F: TMigrationFinding;
  AllDropped: Boolean;
begin
  N := AClause.Items.Count;
  Drop := TList<Boolean>.Create();
  Finding := TList<TMigrationFinding>.Create();
  for I := 0 to N - 1 do
  begin
    Drop.Add(False);
    Finding.Add(nil);
    Item := AClause.Items[I];
    M := UnitMapFor(Item.Upper);
    if M = nil then
      Continue;
    F := C.Add(Item.FirstTok, 'MIG-UNIT', fkFix, Format(M.Message, [Item.Name]));
    Finding[I] := F;
    case M.Kind of
      umRedesign:
        F.Kind := fkRedesign;
      umDrop:
        Drop[I] := True;
      umRename:
        if ASeen.ContainsKey(UpperCase(M.Target)) then
        begin
          F.Message := F.Message + ', which is already listed';
          Drop[I] := True;
        end
        else
        begin
          ASeen[UpperCase(M.Target)] := True;
          F.AddEdit(C.T[Item.FirstTok].Offset,
            C.T[Item.LastTok].EndOffset() - C.T[Item.FirstTok].Offset,
            M.Target);
        end;
    end;
  end;
  AllDropped := N > 0;
  for I := 0 to N - 1 do
    if not Drop[I] then
      AllDropped := False;
  if AllDropped then
  begin
    if AClause.SemiTok >= 0 then
      DeleteUnitSpan(C, Finding[0], C.T[AClause.UsesTok].Offset,
        C.T[AClause.SemiTok].EndOffset(), AClause.UsesTok, AClause.SemiTok,
        True);
    Exit;
  end;
  { each run of dropped units goes in one edit, carried by its first
    finding: up to the next unit kept, or, for a run at the end, from the
    unit kept before it }
  I := 0;
  while I < N do
  begin
    if not Drop[I] then
    begin
      Inc(I);
      Continue;
    end;
    RunEnd := I;
    while (RunEnd + 1 < N) and Drop[RunEnd + 1] do
      Inc(RunEnd);
    After := RunEnd + 1;
    if After < N then
      DeleteUnitSpan(C, Finding[I], C.T[AClause.Items[I].FirstTok].Offset,
        C.T[AClause.Items[After].FirstTok].Offset,
        AClause.Items[I].FirstTok, AClause.Items[RunEnd].LastTok, False)
    else
    begin
      Before := I - 1;
      DeleteUnitSpan(C, Finding[I],
        C.T[AClause.Items[Before].LastTok].EndOffset(),
        C.T[AClause.Items[RunEnd].LastTok].EndOffset(),
        AClause.Items[I].FirstTok, AClause.Items[RunEnd].LastTok, False);
    end;
    for J := I + 1 to RunEnd do
      Finding[J].Edits.Clear();
    I := RunEnd + 1;
  end;
end;

procedure CheckUses(C: TRuleContext);
var
  Seen: TDictionary<string, Boolean>;
  I, J: Int;
begin
  Seen := TDictionary<string, Boolean>.Create();
  { units kept as they are claim their names first, so a rename onto one of
    them drops the renamed unit instead of listing it twice }
  for I := 0 to C.T.UsesClauses.Count - 1 do
    for J := 0 to C.T.UsesClauses[I].Items.Count - 1 do
      if UnitMapFor(C.T.UsesClauses[I].Items[J].Upper) = nil then
        Seen[C.T.UsesClauses[I].Items[J].Upper] := True;
  for I := 0 to C.T.UsesClauses.Count - 1 do
    CheckUsesClause(C, C.T.UsesClauses[I], Seen);
end;

{ ---- declarations ---- }

procedure CheckDeclarations(C: TRuleContext);
var
  I: Int;
  T, N: TSrcToken;
  F: TMigrationFinding;
begin
  for I := 0 to C.T.Count() - 1 do
  begin
    T := C.T[I];
    N := C.T[I + 1];
    if not T.IsWord() then
      Continue;
    if (T.Upper = 'SPECIALIZE') and N.IsWord() then
    begin
      F := C.Add(I, 'MIG-GENERICKW', fkFix, '''specialize'' is not needed ' +
        'in Blaise: generics use the Delphi syntax');
      C.T.DeleteSpan(F, T.Offset, T.EndOffset());
    end
    else if (T.Upper = 'GENERIC') and not C.T[I - 1].IsSym('.') and
            ((N.IsWord() and C.T[I + 2].IsSym('<')) or
             (N.Upper = 'FUNCTION') or (N.Upper = 'PROCEDURE')) then
    begin
      F := C.Add(I, 'MIG-GENERICKW', fkFix, '''generic'' is not needed in ' +
        'Blaise: generics use the Delphi syntax');
      C.T.DeleteSpan(F, T.Offset, T.EndOffset());
    end
    else if T.Upper = 'CLASS' then
    begin
      if (N.Upper = 'FUNCTION') or (N.Upper = 'PROCEDURE') or
         (N.Upper = 'VAR') or (N.Upper = 'PROPERTY') then
      begin
        F := C.Add(I, 'MIG-STATIC', fkFix, Format('''class %s'' is ' +
          '''static %s'' in Blaise: a member of the type itself is static',
          [LowerCase(N.Text), LowerCase(N.Text)]));
        C.T.ReplaceTok(F, I, 'static');
      end
      else if (N.Upper = 'CONSTRUCTOR') or (N.Upper = 'DESTRUCTOR') then
        C.Add(I, 'MIG-STATIC', fkReview, Format('Blaise has no ''class %s'': ' +
          'move its code to the unit''s initialization and finalization ' +
          'sections', [LowerCase(N.Text)]))
      else if ((N.Upper = 'ABSTRACT') or (N.Upper = 'SEALED')) and
              C.T[I - 1].IsSym('=') then
      begin
        F := C.Add(I + 1, 'MIG-CLASSMOD', fkFix, Format('''class %s'' is ' +
          'not Blaise, and Delphi and Free Pascal do not enforce it at ' +
          'creation: delete ''%s''; a method a descendant must supply is ' +
          '''virtual; abstract;''', [LowerCase(N.Text), LowerCase(N.Text)]));
        C.T.DeleteSpan(F, N.Offset, N.EndOffset());
      end;
    end
    else if T.Upper = 'RESOURCESTRING' then
    begin
      F := C.Add(I, 'MIG-RESSTRING', fkFix, '''resourcestring'' is ''const'' ' +
        'in Blaise, which has no resources');
      C.T.ReplaceTok(F, I, 'const');
    end;
  end;
end;

procedure CheckGuids(C: TRuleContext);
var
  I: Int;
  F: TMigrationFinding;
begin
  for I := 0 to C.T.Count() - 1 do
    if C.T[I].IsSym('[') and (C.T[I + 1].Kind = fptkString) and
       StartsStr('''{', C.T[I + 1].Text) and C.T[I + 2].IsSym(']') and
       ((C.T[I - 1].Upper = 'INTERFACE') or
        (C.T[I - 1].Upper = 'DISPINTERFACE') or C.T[I - 1].IsSym(')')) then
    begin
      F := C.Add(I, 'MIG-GUID', fkFix, 'an interface GUID is not needed in ' +
        'Blaise: an interface is identified by its type, so Supports, as and ' +
        'is need no GUID');
      C.T.DeleteSpan(F, C.T[I].Offset, C.T[I + 2].EndOffset());
    end;
end;

{ ---- statements ---- }

procedure CheckParens(C: TRuleContext);
var
  I: Int;
  F: TMigrationFinding;
  U: string;
begin
  for I := 0 to C.T.Count() - 1 do
  begin
    if (C.T[I].Upper = 'INHERITED') and C.T[I + 1].IsWord() and
       IsStatementEnd(C.T[I + 2]) and not C.T[I + 2].IsSym(')') and
       not C.T[I + 2].IsSym(',') and (C.T[I + 1].Upper <> 'END') then
    begin
      F := C.Add(I + 1, 'MIG-PARENS', fkFix, Format('a call has ' +
        'parentheses in Blaise: ''inherited %s()''', [C.T[I + 1].Text]));
      F.AddEdit(C.T[I + 1].EndOffset(), 0, '()');
    end;
    if C.T[I].IsSym('.') and C.T[I + 1].IsWord() and
       IsStatementEnd(C.T[I + 2]) then
    begin
      U := C.T[I + 1].Upper;
      if ((U = 'FREE') or (U = 'CREATE') or (U = 'DESTROY')) and
         not IsRoutineKeyword(C.T[I - 2].Upper) then
      begin
        F := C.Add(I + 1, 'MIG-PARENS', fkFix, Format('a call has ' +
          'parentheses in Blaise: ''%s()''', [C.T[I + 1].Text]));
        F.AddEdit(C.T[I + 1].EndOffset(), 0, '()');
      end;
    end;
  end;
end;

procedure CheckFreeAndNil(C: TRuleContext);
var
  I, Close: Int;
  F: TMigrationFinding;
  Arg: string;
begin
  for I := 0 to C.T.Count() - 1 do
  begin
    if (C.T[I].Upper <> 'FREEANDNIL') or not IsBareName(C, I) or
       not C.T[I + 1].IsSym('(') then
      Continue;
    Close := C.T.MatchClose(I + 1);
    if (Close < 0) or not IsStatementEnd(C.T[Close + 1]) or
       (Close = I + 2) then
      Continue;
    Arg := C.T.SourceText(I + 2, Close - 1);
    F := C.Add(I, 'MIG-FREEANDNIL', fkFix, Format('Blaise has no ' +
      '''FreeAndNil'': under ARC, ''%s := nil'' releases the object when ' +
      'nothing else refers to it', [Arg]));
    F.AddEdit(C.T[I].Offset, C.T[Close].EndOffset() - C.T[I].Offset,
      Arg + ' := nil');
  end;
end;

procedure CheckFreeObjects(C: TRuleContext);
var
  I, Start, Semi: Int;
  F: TMigrationFinding;
begin
  for I := 0 to C.T.Count() - 1 do
  begin
    if (C.T[I].Upper <> 'FREEOBJECTS') or not C.T[I - 1].IsSym('.') or
       not C.T[I + 1].IsSym(':=') then
      Continue;
    Start := I - 2;
    while C.T[Start - 1].IsSym('.') and C.T[Start - 2].IsWord() do
      Start := Start - 2;
    Semi := I + 2;
    while (Semi < I + 6) and not C.T[Semi].IsSym(';') do
      Inc(Semi);
    F := C.Add(I, 'MIG-OWNS', fkFix, '''FreeObjects'' is not needed: under ' +
      'ARC a list keeps its objects alive, and they are released with it');
    if C.T[Semi].IsSym(';') then
      C.T.DeleteSpan(F, C.T[Start].Offset, C.T[Semi].EndOffset());
  end;
end;

procedure CheckStringReplace(C: TRuleContext);
var
  I, Close: Int;
  First, Last: TList<Int>;
  Flags: string;
  K: Int;
  F: TMigrationFinding;
  NewName: string;
begin
  for I := 0 to C.T.Count() - 1 do
  begin
    if (C.T[I].Upper <> 'STRINGREPLACE') or not IsBareName(C, I) or
       not C.T[I + 1].IsSym('(') then
      Continue;
    Close := C.T.MatchClose(I + 1);
    if Close < 0 then
      Continue;
    First := TList<Int>.Create();
    Last := TList<Int>.Create();
    SplitArgs(C, I + 1, Close, First, Last);
    if First.Count <> 4 then
      Continue;
    Flags := '';
    for K := First[3] to Last[3] do
      Flags := Flags + C.T[K].Upper;
    if Pos('RFIGNORECASE', Flags) >= 0 then
    begin
      C.Add(I, 'MIG-ROUTINE', fkReview, 'Blaise has no case-insensitive ' +
        'replace: ''StringReplace'' with rfIgnoreCase needs a loop over Pos ' +
        'on upper-cased copies, or Text.Regex');
      Continue;
    end;
    if Pos('RFREPLACEALL', Flags) >= 0 then
      NewName := 'ReplaceAll'
    else
      NewName := 'Replace';
    F := C.Add(I, 'MIG-RENAME', fkFix, Format('''StringReplace'' is ''%s(S, ' +
      'Old, New)'' (StrUtils) in Blaise', [NewName]));
    C.T.ReplaceTok(F, I, NewName);
    F.AddEdit(C.T[Last[2]].EndOffset(),
      C.T[Close].Offset - C.T[Last[2]].EndOffset(), '');
    EnsureUnit(C, F, 'StrUtils');
  end;
end;

{ ---- 0-based strings ---- }

procedure CheckPos(C: TRuleContext);
var
  I, Close: Int;
  Call, Op, Num, Better: string;
begin
  for I := 0 to C.T.Count() - 1 do
  begin
    if not IsBareName(C, I) or not C.T[I + 1].IsSym('(') then
      Continue;
    if C.T[I].Upper = 'POSEX' then
    begin
      C.Add(I, 'MIG-POS', fkReview, '''PosEx'' counts from 0 in Blaise, its ' +
        'offset too, and returns -1 when the substring is absent');
      Continue;
    end;
    if C.T[I].Upper <> 'POS' then
      Continue;
    Close := C.T.MatchClose(I + 1);
    if Close < 0 then
      Continue;
    Call := C.T.SourceText(I, Close);
    Op := C.T[Close + 1].Text;
    Num := C.T[Close + 2].Text;
    Better := '';
    if (C.T[Close + 2].Kind = fptkNumber) then
    begin
      if (Op = '=') and (Num = '0') then
        Better := Call + ' < 0'
      else if ((Op = '>') or (Op = '<>')) and (Num = '0') then
        Better := Call + ' >= 0'
      else if ((Op = '=') or (Op = '>=')) and (Num = '1') then
        Better := Call + ' ' + Op + ' 0'
      else if (Op = '>') and (Num = '1') then
        Better := Call + ' > 0';
    end;
    if Better <> '' then
      C.Add(I, 'MIG-POS', fkReview, Format('''Pos'' returns -1 when the ' +
        'substring is absent and 0 for the first byte: ''%s %s %s'' is ' +
        '''%s''', [Call, Op, Num, Better]))
    else
      C.Add(I, 'MIG-POS', fkReview, '''Pos'' counts from 0 in Blaise and ' +
        'returns -1 when the substring is absent: check how the result is ' +
        'used');
  end;
end;

function IsOneCharLiteral(T: TSrcToken): Boolean;
begin
  Result := (T.Kind = fptkString) and
    ((Length(T.Text) = 3) or (T.Text = ''''''''''));
end;

{ The subscript AName[...] whose '[' is at AOpen and ']' at AClose, as
  Blaise wants it: a constant position one lower, or the text as written
  when the position is computed.  AShifted says which. }
function ZeroBasedSubscript(C: TRuleContext; AName, AOpen, AClose: Int;
  out AShifted: Boolean): string;
begin
  AShifted := (AClose = AOpen + 2) and (C.T[AOpen + 1].Kind = fptkNumber);
  if AShifted then
    Result := Format('%s[%d]', [C.T[AName].Text,
      StrToInt(C.T[AOpen + 1].Text) - 1])
  else
    Result := Copy(C.T.Source, C.T[AName].Offset,
      C.T[AClose].EndOffset() - C.T[AName].Offset);
end;

{ A case on a string's byte with character labels, or a set test on one
  with character elements: the literals carry over (ADR-0148), the position
  does not. }
procedure AddCharacterTest(C: TRuleContext; AAt, AName, AOpen, AClose: Int;
  const AForm, AWhat: string);
var
  Sub: string;
  Shifted: Boolean;
begin
  Sub := ZeroBasedSubscript(C, AName, AOpen, AClose, Shifted);
  if Shifted then
    C.Add(AAt, 'MIG-STRINDEX', fkReview, Format('''%s[N]'' is a Byte at a ' +
      '0-based index in Blaise: write ''' + AForm + '''; one-byte literal ' +
      '%s stand for their codes as before', [C.T[AName].Text, Sub, AWhat]))
  else
    C.Add(AAt, 'MIG-STRINDEX', fkReview, Format('string positions count ' +
      'from 0 in Blaise: check that the index of ''%s'' is 0-based; one-byte ' +
      'literal %s stand for their codes as before', [Sub, AWhat]));
end;

procedure CheckStringIndex(C: TRuleContext);
var
  I, Close, ArgPos: Int;
  First, Last: TList<Int>;
  U, Call, Tail: string;
  T: TSrcToken;
begin
  for I := 0 to C.T.Count() - 1 do
  begin
    T := C.T[I];
    U := T.Upper;
    { Copy(S, 1, N), Delete(S, 1, N), Insert(X, S, 1) }
    if ((U = 'COPY') or (U = 'DELETE') or (U = 'INSERT')) and
       IsBareName(C, I) and C.T[I + 1].IsSym('(') then
    begin
      Close := C.T.MatchClose(I + 1);
      if Close < 0 then
        Continue;
      First := TList<Int>.Create();
      Last := TList<Int>.Create();
      SplitArgs(C, I + 1, Close, First, Last);
      if U = 'INSERT' then
        ArgPos := 2
      else
        ArgPos := 1;
      if (First.Count > ArgPos) and (First[ArgPos] = Last[ArgPos]) and
         (C.T[First[ArgPos]].Text = '1') then
      begin
        Call := C.T.SourceText(I, First[ArgPos] - 1) + '0' +
          C.T.SourceText(First[ArgPos] + 1, Close);
        { SourceText joins across the gap, so rebuild from offsets }
        Call := Copy(C.T.Source, T.Offset, C.T[First[ArgPos]].Offset -
          T.Offset) + '0' + Copy(C.T.Source, C.T[First[ArgPos]].EndOffset(),
          C.T[Close].EndOffset() - C.T[First[ArgPos]].EndOffset());
        C.Add(I, 'MIG-STRINDEX', fkReview, Format('string positions count ' +
          'from 0 in Blaise: position 1 is the second byte; for the start of ' +
          'the string write ''%s''', [Call]));
      end;
    end
    { S[1] = 'c' }
    else if T.IsWord() and C.T[I + 1].IsSym('[') and
            (C.T[I + 2].Kind = fptkNumber) and C.T[I + 3].IsSym(']') and
            (C.T[I + 4].IsSym('=') or C.T[I + 4].IsSym('<>')) and
            IsOneCharLiteral(C.T[I + 5]) and not C.T[I - 1].IsSym('.') then
      C.Add(I, 'MIG-STRINDEX', fkReview, Format('''%s[N]'' is a Byte at a ' +
        '0-based index in Blaise: write ''%s[%d] %s %s''',
        [T.Text, T.Text, StrToInt(C.T[I + 2].Text) - 1, C.T[I + 4].Text,
         C.T[I + 5].Text]))
    { case S[2] of '#': ... }
    else if (U = 'CASE') and C.T[I + 1].IsWord() and C.T[I + 2].IsSym('[') then
    begin
      Close := C.T.MatchClose(I + 2);
      if (Close >= 0) and (C.T[Close + 1].Upper = 'OF') and
         IsOneCharLiteral(C.T[Close + 2]) then
        AddCharacterTest(C, I, I + 1, I + 2, Close, 'case %s of', 'labels');
    end
    { for I := 1 to Length(S) }
    else if (U = 'FOR') and C.T[I + 1].IsWord() and C.T[I + 2].IsSym(':=') and
            (C.T[I + 3].Text = '1') and (C.T[I + 4].Upper = 'TO') and
            (C.T[I + 5].Upper = 'LENGTH') and C.T[I + 6].IsSym('(') then
    begin
      Close := C.T.MatchClose(I + 6);
      if Close < 0 then
        Continue;
      Tail := C.T.SourceText(I + 5, Close);
      C.Add(I, 'MIG-STRINDEX', fkReview, Format('string positions count ' +
        'from 0 in Blaise: a loop over a string''s bytes is ''0 to %s - 1''',
        [Tail]));
    end
    { S[Length(S)] }
    else if T.IsWord() and C.T[I + 1].IsSym('[') and
            (C.T[I + 2].Upper = 'LENGTH') and C.T[I + 3].IsSym('(') and
            (C.T[I + 4].Upper = U) and C.T[I + 5].IsSym(')') and
            C.T[I + 6].IsSym(']') then
      C.Add(I, 'MIG-STRINDEX', fkReview, Format('the last byte of a string ' +
        'is ''%s[Length(%s) - 1]'' in Blaise', [T.Text, T.Text]))
    { S[2] in ['0'..'9'] }
    else if T.IsWord() and C.T[I + 1].IsSym('[') and
            not C.T[I - 1].IsSym('.') and (C.T[I - 1].Upper <> 'CASE') then
    begin
      Close := C.T.MatchClose(I + 1);
      if (Close >= 0) and (C.T[Close + 1].Upper = 'IN') and
         C.T[Close + 2].IsSym('[') and IsOneCharLiteral(C.T[Close + 3]) then
        AddCharacterTest(C, I, I, I + 1, Close, '%s in', 'elements');
    end;
  end;
end;

{ string[N] in a type position }
procedure CheckShortStrings(C: TRuleContext);
var
  I: Int;
begin
  for I := 0 to C.T.Count() - 1 do
    if (C.T[I].Upper = 'STRING') and C.T[I + 1].IsSym('[') and
       (C.T[I - 1].IsSym(':') or C.T[I - 1].IsSym('=') or
        (C.T[I - 1].Upper = 'OF')) then
      C.Add(I, 'MIG-STRINGTYPE', fkReview, 'Blaise has no short strings: ' +
        'write ''string''; code relying on the length limit needs review');
end;

{ ---- review: constructs ---- }

{ True when token I lies inside parentheses that open after the last
  statement or section keyword before it: a parameter list. }
function InParens(C: TRuleContext; I: Int): Boolean;
var
  J, Depth: Int;
  U: string;
begin
  Depth := 0;
  J := I - 1;
  while (J >= 0) and (J > I - 400) do
  begin
    U := C.T[J].Upper;
    if C.T[J].IsSym(')') then
      Inc(Depth)
    else if C.T[J].IsSym('(') then
    begin
      if Depth = 0 then
        Exit(True);
      Dec(Depth);
    end
    else if (U = 'BEGIN') or (U = 'END') or (U = 'IMPLEMENTATION') or
            (U = 'TYPE') then
      Exit(False);
    Dec(J);
  end;
  Result := False;
end;

procedure CheckConstructs(C: TRuleContext);
var
  I, J, Depth: Int;
  T, N: TSrcToken;
  U: string;
begin
  for I := 0 to C.T.Count() - 1 do
  begin
    T := C.T[I];
    N := C.T[I + 1];
    U := T.Upper;
    if not T.IsWord() or C.T[I - 1].IsSym('.') then
      Continue;
    if (U = 'WITH') and (T.Kind = fptkKeyword) then
      C.Add(I, 'MIG-WITH', fkReview, 'Blaise has no ''with'': name the ' +
        'record or object in each access, assigning a long expression to a ' +
        'local variable first')
    else if ((U = 'VAR') or (U = 'CONST') or (U = 'OUT') or
             (U = 'CONSTREF')) and
            (C.T[I - 1].IsSym('(') or C.T[I - 1].IsSym(';')) and N.IsWord() then
    begin
      J := I + 1;
      while C.T[J].IsWord() and C.T[J + 1].IsSym(',') do
        J := J + 2;
      if C.T[J].IsWord() and (C.T[J + 1].IsSym(';') or
         C.T[J + 1].IsSym(')')) and InParens(C, I) then
        C.Add(I + 1, 'MIG-UNTYPED', fkReview, Format('''%s'' has no type: ' +
          'Blaise has no untyped parameters; take a typed pointer (PByte, or ' +
          '^TRecord) and pass @Variable, or give it a type (M-106)',
          [N.Text]));
    end
    else if (U = 'GOTO') and (T.Kind = fptkKeyword) then
      C.Add(I, 'MIG-GOTO', fkReview, 'Blaise has no ''goto'': use Exit (or ' +
        'Exit(Value)) to leave a routine, Break or Continue in a loop')
    else if (U = 'LABEL') and (T.Kind = fptkKeyword) and
            ((N.Kind = fptkNumber) or N.IsWord()) then
      C.Add(I, 'MIG-GOTO', fkReview, 'Blaise has no labels, because it has ' +
        'no ''goto''')
    else if (U = 'OBJECT') and (C.T[I - 1].IsSym('=') or
            ((C.T[I - 1].Upper = 'PACKED') and C.T[I - 2].IsSym('='))) then
      C.Add(I, 'MIG-OBJECT', fkReview, 'Blaise has no old-style ''object'' ' +
        'types: use a record with methods for a value, or a class')
    else if (U = 'ABSOLUTE') and C.T[I - 1].IsWord() and N.IsWord() and
            not C.T.Declares('ABSOLUTE') then
      C.Add(I, 'MIG-ABSOLUTE', fkReview, 'Blaise has no ''absolute'': use a ' +
        'typecast, or a typed pointer to the variable')
    else if (U = 'RECORD') and (C.T[I - 1].IsSym('=') or
            C.T[I - 1].IsSym(':') or (C.T[I - 1].Upper = 'PACKED')) then
    begin
      Depth := 1;
      J := I + 1;
      while (J < C.T.Count()) and (Depth > 0) do
      begin
        if C.T[J].Upper = 'RECORD' then
          Inc(Depth)
        else if C.T[J].Upper = 'END' then
          Dec(Depth)
        else if (C.T[J].Upper = 'CASE') and (C.T[J].Kind = fptkKeyword) then
        begin
          C.Add(J, 'MIG-VARIANT', fkReview, 'Blaise has no variant parts: ' +
            'give the record a kind field and a field for each kind, or use ' +
            'a class for each kind; for a C union, read the bytes through a ' +
            'typed pointer');
          Break;
        end;
        Inc(J);
      end;
    end;
  end;
end;

{ What the statement in tokens [A, B] of a destructor body is: 0 something
  else, 1 a call of inherited, 2 a release of a field: X.Free,
  FreeAndNil(X), X := nil. }
function DestructorStatement(C: TRuleContext; A, B: Int): Int;
var
  J: Int;
begin
  Result := 0;
  if C.T[A].Upper = 'INHERITED' then
  begin
    if (B = A) or ((B = A + 1) and C.T[B].IsWord()) or
       ((B = A + 3) and C.T[A + 1].IsWord() and C.T[A + 2].IsSym('(') and
        C.T[B].IsSym(')')) then
      Result := 1;
    Exit;
  end;
  if (C.T[A].Upper = 'FREEANDNIL') and C.T[A + 1].IsSym('(') and
     (C.T.MatchClose(A + 1) = B) then
    Exit(2);
  { X(.Y)* followed by .Free [()] or := nil }
  if not C.T[A].IsWord() then
    Exit;
  J := A;
  while C.T[J + 1].IsSym('.') and C.T[J + 2].IsWord() and
        (C.T[J + 2].Upper <> 'FREE') do
    J := J + 2;
  if C.T[J + 1].IsSym('.') and (C.T[J + 2].Upper = 'FREE') and
     ((B = J + 2) or ((B = J + 4) and C.T[J + 3].IsSym('(') and
      C.T[B].IsSym(')'))) then
    Exit(2);
  if C.T[J + 1].IsSym(':=') and (C.T[J + 2].Upper = 'NIL') and
     (B = J + 2) then
    Result := 2;
end;

{ A destructor whose body only frees fields and calls inherited. }
procedure CheckDestructors(C: TRuleContext);
var
  I, J, Start, Kind, Frees: Int;
  Simple: Boolean;
begin
  for I := 0 to C.T.Count() - 1 do
  begin
    if (C.T[I].Upper <> 'DESTRUCTOR') or not C.T[I + 2].IsSym('.') then
      Continue;
    J := I + 1;
    while (J < C.T.Count()) and (C.T[J].Upper <> 'BEGIN') and
          (C.T[J].Upper <> 'VAR') and (C.T[J].Upper <> 'CONST') and
          (C.T[J].Upper <> 'PROCEDURE') and (C.T[J].Upper <> 'FUNCTION') do
      Inc(J);
    if C.T[J].Upper <> 'BEGIN' then
      Continue;
    Simple := True;
    Frees := 0;
    Start := J + 1;
    J := Start;
    while Simple and (J < C.T.Count()) do
    begin
      if C.T[J].IsSym(';') or (C.T[J].Upper = 'END') then
      begin
        if J > Start then
        begin
          Kind := DestructorStatement(C, Start, J - 1);
          if Kind = 0 then
            Simple := False
          else if Kind = 2 then
            Inc(Frees);
        end;
        if C.T[J].Upper = 'END' then
          Break;
        Start := J + 1;
      end
      else if (C.T[J].Upper = 'BEGIN') or (C.T[J].Upper = 'TRY') or
              (C.T[J].Upper = 'CASE') or (C.T[J].Upper = 'ASM') then
        Simple := False;
      Inc(J);
    end;
    if Simple and (Frees > 0) then
      C.Add(I, 'MIG-DESTRUCTOR', fkReview, 'this destructor only frees ' +
        'fields: under ARC the fields are released with the object, so it ' +
        'can be deleted, with its declaration (M-005)');
  end;
end;

procedure CheckStreamPosition(C: TRuleContext);
var
  I: Int;
  HasStream: Boolean;
begin
  HasStream := False;
  for I := 0 to C.T.Count() - 1 do
    if GNames.ContainsKey(C.T[I].Upper) and
       (GNames[C.T[I].Upper].RuleId = 'MIG-STREAM') then
      HasStream := True;
  if not HasStream then
    Exit;
  for I := 0 to C.T.Count() - 1 do
    if (C.T[I].Upper = 'POSITION') and C.T[I - 1].IsSym('.') and
       C.T[I + 1].IsSym(':=') then
      C.Add(I, 'MIG-STREAM', fkRedesign, 'a Blaise stream has no ' +
        'assignable Position: ''Stream.Position := X'' is ' +
        '''Stream.Seek(X, soBeginning)'' (M-104)');
end;

{ ---- entry point ---- }

procedure AnalyseSource(const ASource, AFileName: string;
  AReport: TMigrationReport);
var
  C: TRuleContext;
begin
  C := TRuleContext.Create();
  C.T := TSourceTokens.Create(ASource);
  C.FileName := AFileName;
  C.Report := AReport;
  if Pos(#13#10, ASource) >= 0 then
    C.NL := #13#10
  else
    C.NL := #10;
  CheckDirectives(C);
  CheckUses(C);
  CheckCallingConventions(C);
  CheckDeclarations(C);
  CheckGuids(C);
  CheckNames(C);
  CheckStringReplace(C);
  CheckFreeAndNil(C);
  CheckFreeObjects(C);
  CheckParens(C);
  CheckPos(C);
  CheckStringIndex(C);
  CheckShortStrings(C);
  CheckConstructs(C);
  CheckDestructors(C);
  CheckStreamPosition(C);
end;

initialization
  BuildNames();
  BuildUnits();

end.
