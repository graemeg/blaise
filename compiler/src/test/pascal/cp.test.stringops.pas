{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.stringops;

{ Tests for built-in string operation functions:
  Length, Pos, Copy, UpperCase, LowerCase, SameText, IntToStr, StrToInt. }

interface

uses
  Classes, SysUtils, blaise.testing,
  uLexer, uParser, uAST, uSymbolTable, uSemantic, cp.test.harness;

type
  TStringOpsTests = class(TTestCase)
  private
    procedure SemanticOK(const ASrc: string);
    procedure SemanticError(const ASrc: string);
  published
    { S := S + X on a plain local appends in place (_StringAppend), so an
      append loop is linear: each one copied the whole string into a new
      one.  A global, a field, a var parameter and a captured local keep the
      concatenation, since another holder can see them change. }
    procedure TestCodegen_LocalSelfAppend_AppendsInPlace;
    { BUG-20261217-const-string-byte-addr: @S[I] on a const string
      parameter, on a field of a const record parameter (directly, nested,
      or from a nested routine) takes the address without making the string
      unique: the slot borrows the caller's reference, so _StringUnique
      released a reference it never held and leaked its copy.  A by-value
      parameter, which owns its reference, still makes it unique. }
    procedure TestCodegen_ConstParamByteAddr_NotMadeUnique;
    { S[N] := B on a string FIELD or ELEMENT: accepted (it was "not an array" /
      "Undeclared variable") and copy-on-write in the field's own slot; a
      getter property is still rejected }
    procedure TestSemCodegen_ByteWriteIntoStringField;
    { A byte element write (S[I] := V, P[I] := V) takes a string value only
      when the lowering stores it as a byte: a one-character literal or
      named constant, or Chr(N).  Any other string -- UpCase(S[0]), a
      variable, '' or 'ab' -- stored its POINTER's low byte; a PChar write
      took any value at all, a float included. }
    procedure TestSemantic_ByteElementWrite_StringValueMustBeByteShaped;
    { ------------------------------------------------------------------ }
    { Length                                                               }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_Length_StringArg_OK;
    procedure TestSemantic_Length_IntArg_Error;
    procedure TestSemantic_Length_ReturnsInt;

    { ------------------------------------------------------------------ }
    { Pos                                                                  }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_Pos_TwoStringArgs_OK;
    procedure TestSemantic_Pos_ReturnsInt;

    { ------------------------------------------------------------------ }
    { Copy                                                                 }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_Copy_OK;
    procedure TestSemantic_Copy_ReturnsString;

    { ------------------------------------------------------------------ }
    { UpperCase / LowerCase                                                }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_UpperCase_OK;
    procedure TestSemantic_UpperCase_ReturnsString;
    procedure TestSemantic_LowerCase_OK;

    { ------------------------------------------------------------------ }
    { SameText                                                             }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_SameText_OK;
    procedure TestSemantic_SameText_ReturnsBoolean;

    { ------------------------------------------------------------------ }
    { IntToStr / StrToInt                                                  }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_IntToStr_OK;
    procedure TestSemantic_IntToStr_ReturnsString;
    procedure TestSemantic_StrToInt_OK;
    procedure TestSemantic_StrToInt_ReturnsInteger;

    { ------------------------------------------------------------------ }
    { Format                                                               }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_Format_OneIntArg_OK;
    procedure TestSemantic_Format_OneStringArg_OK;
    procedure TestSemantic_Format_MixedArgs_OK;
    procedure TestSemantic_Format_ReturnsString;
    procedure TestSemantic_Format_FloatArg_OK;
    { ------------------------------------------------------------------ }
    { String subscript S[N]                                               }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_StringSubscript_NonStringError;
    procedure TestSemantic_StringSubscript_MultiByteCharError;

    { ------------------------------------------------------------------ }
    { Delete / SetLength                                                  }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_Delete_OK;
    procedure TestSemantic_Delete_NonStringError;
    procedure TestSemantic_SetLength_OK;
    procedure TestSemantic_SetLength_NonStringError;

    { ------------------------------------------------------------------ }
    { ARC on var/out string parameter assignment                           }
    { ------------------------------------------------------------------ }

    { ------------------------------------------------------------------ }
    { Low / High on strings                                                }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_Low_StringArg_OK;
    procedure TestSemantic_High_StringArg_OK;
    procedure TestSemantic_Low_StringArg_Accepted;
    procedure TestSemantic_High_StringArg_Accepted;
    { Delete(FS, I, N) on an implicit-Self string field (and any l-value):
      the new string is stored through the field's ADDRESS.  arm64 refused
      it ("load of variable 'FS'"). }
    procedure TestCodegen_Delete_ImplicitSelfField_StoresThroughAddress;
    { Write/WriteLn of a PChar writes up to its NUL through _SysWritePChar.
      It went to _SysWriteStr, which reads a Blaise string's length header
      in front of the pointer -- right for PChar(S), garbage for C memory. }
    procedure TestCodegen_WritePChar_UsesNulTerminatedWrite;
  end;

implementation

procedure TStringOpsTests.TestCodegen_WritePChar_UsesNulTerminatedWrite;
const
  Src = '''
    program P;
    var B: array[0..2] of Byte; Q: PChar;
    begin
      B[0] := 104; B[1] := 105; B[2] := 0;
      Q := PChar(@B[0]);
      WriteLn(Q)
    end.
    ''';
begin
  AssertEquals('', AsmMissing(Src, 'callq _SysWritePChar', 'bl __SysWritePChar'));
end;

{ ------------------------------------------------------------------ }
{ Helpers                                                              }
{ ------------------------------------------------------------------ }

procedure TStringOpsTests.SemanticOK(const ASrc: string);
var
  L:  TLexer;
  P:  TParser;
  Pr: TProgram;
  A:  TSemanticAnalyser;
begin
  L  := TLexer.Create(ASrc);
  P  := TParser.Create(L);
  Pr := P.Parse();
  A  := TSemanticAnalyser.Create();
  try
    A.Analyse(Pr);
  finally
    A.Free();
    Pr.Free();
    P.Free();
    L.Free();
  end;
end;

procedure TStringOpsTests.SemanticError(const ASrc: string);
var
  L:  TLexer;
  P:  TParser;
  Pr: TProgram;
  A:  TSemanticAnalyser;
begin
  L  := TLexer.Create(ASrc);
  P  := TParser.Create(L);
  Pr := P.Parse();
  A  := TSemanticAnalyser.Create();
  try
    try
      A.Analyse(Pr);
      Fail('Expected ESemanticError');
    except
      on E: ESemanticError do ;
    end;
  finally
    A.Free();
    Pr.Free();
    P.Free();
    L.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ Source snippets                                                       }
{ ------------------------------------------------------------------ }

const
  SrcLength =
    '''
        program P;
        var s: string;
        var n: Int;
        begin
          n := Length(s)
        end.
        ''';

  SrcPos =
    '''
        program P;
        var s, sub: string;
        var n: Int;
        begin
          n := Pos(sub, s)
        end.
        ''';

  SrcCopy =
    '''
        program P;
        var s, t: string;
        var i, n: Int;
        begin
          t := Copy(s, i, n)
        end.
        ''';

  SrcUpperCase =
    '''
        program P;
        var s, t: string;
        begin
          t := UpperCase(s)
        end.
        ''';

  SrcLowerCase =
    '''
        program P;
        var s, t: string;
        begin
          t := LowerCase(s)
        end.
        ''';

  SrcSameText =
    '''
        program P;
        var s, t: string;
        var b: Boolean;
        begin
          b := SameText(s, t)
        end.
        ''';

  SrcIntToStr =
    '''
        program P;
        var n: Int;
        var s: string;
        begin
          s := IntToStr(n)
        end.
        ''';

  SrcStrToInt =
    '''
        program P;
        var s: string;
        var n: Int32;
        begin
          n := StrToInt(s)
        end.
        ''';

{ ------------------------------------------------------------------ }
{ Length tests                                                          }
{ ------------------------------------------------------------------ }

procedure TStringOpsTests.TestSemantic_Length_StringArg_OK;
begin
  SemanticOK(SrcLength);
end;

procedure TStringOpsTests.TestSemantic_Length_IntArg_Error;
begin
  SemanticError(
    '''
        program P;
        var n: Int;
        var r: Int;
        begin
          r := Length(n)
        end.
        ''');
end;

procedure TStringOpsTests.TestSemantic_Length_ReturnsInt;
var
  L:  TLexer;
  P:  TParser;
  Pr: TProgram;
  A:  TSemanticAnalyser;
  Assign: TAssignment;
begin
  L  := TLexer.Create(SrcLength);
  P  := TParser.Create(L);
  Pr := P.Parse();
  A  := TSemanticAnalyser.Create();
  try
    A.Analyse(Pr);
    Assign := TAssignment(Pr.Block.Stmts[0]);
    AssertNotNull('expr resolved', Assign.Expr.ResolvedType);
    AssertEquals('Length is Int (D5)',
      Ord(tyInt64), Ord(Assign.Expr.ResolvedType.Kind));
  finally
    A.Free();
    Pr.Free();
    P.Free();
    L.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ Pos tests                                                            }
{ ------------------------------------------------------------------ }

procedure TStringOpsTests.TestSemantic_Pos_TwoStringArgs_OK;
begin
  SemanticOK(SrcPos);
end;

procedure TStringOpsTests.TestSemantic_Pos_ReturnsInt;
var
  L:  TLexer;
  P:  TParser;
  Pr: TProgram;
  A:  TSemanticAnalyser;
  Assign: TAssignment;
begin
  L  := TLexer.Create(SrcPos);
  P  := TParser.Create(L);
  Pr := P.Parse();
  A  := TSemanticAnalyser.Create();
  try
    A.Analyse(Pr);
    Assign := TAssignment(Pr.Block.Stmts[0]);
    AssertEquals('Pos is Int (D5)',
      Ord(tyInt64), Ord(Assign.Expr.ResolvedType.Kind));
  finally
    A.Free();
    Pr.Free();
    P.Free();
    L.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ Copy tests                                                           }
{ ------------------------------------------------------------------ }

procedure TStringOpsTests.TestSemantic_Copy_OK;
begin
  SemanticOK(SrcCopy);
end;

procedure TStringOpsTests.TestSemantic_Copy_ReturnsString;
var
  L:  TLexer;
  P:  TParser;
  Pr: TProgram;
  A:  TSemanticAnalyser;
  Assign: TAssignment;
begin
  L  := TLexer.Create(SrcCopy);
  P  := TParser.Create(L);
  Pr := P.Parse();
  A  := TSemanticAnalyser.Create();
  try
    A.Analyse(Pr);
    Assign := TAssignment(Pr.Block.Stmts[0]);
    AssertEquals('Copy returns string',
      Ord(tyString), Ord(Assign.Expr.ResolvedType.Kind));
  finally
    A.Free();
    Pr.Free();
    P.Free();
    L.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ UpperCase tests                                                       }
{ ------------------------------------------------------------------ }

procedure TStringOpsTests.TestSemantic_UpperCase_OK;
begin
  SemanticOK(SrcUpperCase);
end;

procedure TStringOpsTests.TestSemantic_UpperCase_ReturnsString;
var
  L:  TLexer;
  P:  TParser;
  Pr: TProgram;
  A:  TSemanticAnalyser;
  Assign: TAssignment;
begin
  L  := TLexer.Create(SrcUpperCase);
  P  := TParser.Create(L);
  Pr := P.Parse();
  A  := TSemanticAnalyser.Create();
  try
    A.Analyse(Pr);
    Assign := TAssignment(Pr.Block.Stmts[0]);
    AssertEquals('UpperCase returns string',
      Ord(tyString), Ord(Assign.Expr.ResolvedType.Kind));
  finally
    A.Free();
    Pr.Free();
    P.Free();
    L.Free();
  end;
end;

procedure TStringOpsTests.TestSemantic_LowerCase_OK;
begin
  SemanticOK(SrcLowerCase);
end;

{ ------------------------------------------------------------------ }
{ SameText tests                                                        }
{ ------------------------------------------------------------------ }

procedure TStringOpsTests.TestSemantic_SameText_OK;
begin
  SemanticOK(SrcSameText);
end;

procedure TStringOpsTests.TestSemantic_SameText_ReturnsBoolean;
var
  L:  TLexer;
  P:  TParser;
  Pr: TProgram;
  A:  TSemanticAnalyser;
  Assign: TAssignment;
begin
  L  := TLexer.Create(SrcSameText);
  P  := TParser.Create(L);
  Pr := P.Parse();
  A  := TSemanticAnalyser.Create();
  try
    A.Analyse(Pr);
    Assign := TAssignment(Pr.Block.Stmts[0]);
    AssertEquals('SameText returns Boolean',
      Ord(tyBoolean), Ord(Assign.Expr.ResolvedType.Kind));
  finally
    A.Free();
    Pr.Free();
    P.Free();
    L.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ IntToStr / StrToInt tests                                            }
{ ------------------------------------------------------------------ }

procedure TStringOpsTests.TestSemantic_IntToStr_OK;
begin
  SemanticOK(SrcIntToStr);
end;

procedure TStringOpsTests.TestSemantic_IntToStr_ReturnsString;
var
  L:  TLexer;
  P:  TParser;
  Pr: TProgram;
  A:  TSemanticAnalyser;
  Assign: TAssignment;
begin
  L  := TLexer.Create(SrcIntToStr);
  P  := TParser.Create(L);
  Pr := P.Parse();
  A  := TSemanticAnalyser.Create();
  try
    A.Analyse(Pr);
    Assign := TAssignment(Pr.Block.Stmts[0]);
    AssertEquals('IntToStr returns string',
      Ord(tyString), Ord(Assign.Expr.ResolvedType.Kind));
  finally
    A.Free();
    Pr.Free();
    P.Free();
    L.Free();
  end;
end;

procedure TStringOpsTests.TestSemantic_StrToInt_OK;
begin
  SemanticOK(SrcStrToInt);
end;

procedure TStringOpsTests.TestSemantic_StrToInt_ReturnsInteger;
var
  L:  TLexer;
  P:  TParser;
  Pr: TProgram;
  A:  TSemanticAnalyser;
  Assign: TAssignment;
begin
  L  := TLexer.Create(SrcStrToInt);
  P  := TParser.Create(L);
  Pr := P.Parse();
  A  := TSemanticAnalyser.Create();
  try
    A.Analyse(Pr);
    Assign := TAssignment(Pr.Block.Stmts[0]);
    AssertEquals('StrToInt returns Int32',
      Ord(tyInteger), Ord(Assign.Expr.ResolvedType.Kind));
  finally
    A.Free();
    Pr.Free();
    P.Free();
    L.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ Format tests                                                         }
{ ------------------------------------------------------------------ }

const
  SrcFormatOneInt =
    '''
        program P;
        var n: Int;
        var s: string;
        begin
          n := 42;
          s := Format('value=%d', n)
        end.
        ''';

  SrcFormatOneStr =
    '''
        program P;
        var t: string;
        var s: string;
        begin
          t := 'hello';
          s := Format('say %s', t)
        end.
        ''';

  SrcFormatMixed =
    '''
        program P;
        var name: string;
        var age: Int;
        var s: string;
        begin
          name := 'Bob';
          age  := 30;
          s := Format('%s is %d', name, age)
        end.
        ''';

  SrcFormatFloat =
    '''
        program P;
        var x: Float64;
        var s: string;
        begin
          x := 3.5;
          s := Format('v=%.1f', x)
        end.
        ''';

procedure TStringOpsTests.TestSemantic_Format_OneIntArg_OK;
begin
  SemanticOK(SrcFormatOneInt);
end;

procedure TStringOpsTests.TestSemantic_Format_OneStringArg_OK;
begin
  SemanticOK(SrcFormatOneStr);
end;

procedure TStringOpsTests.TestSemantic_Format_MixedArgs_OK;
begin
  SemanticOK(SrcFormatMixed);
end;

procedure TStringOpsTests.TestSemantic_Format_ReturnsString;
var
  L:  TLexer;
  P:  TParser;
  Pr: TProgram;
  A:  TSemanticAnalyser;
  Assign: TAssignment;
begin
  L  := TLexer.Create(SrcFormatOneInt);
  P  := TParser.Create(L);
  Pr := P.Parse();
  A  := TSemanticAnalyser.Create();
  try
    A.Analyse(Pr);
    Assign := TAssignment(Pr.Block.Stmts[1]);
    AssertEquals('Format returns string',
      Ord(tyString), Ord(Assign.Expr.ResolvedType.Kind));
  finally
    A.Free();
    Pr.Free();
    P.Free();
    L.Free();
  end;
end;

procedure TStringOpsTests.TestSemantic_Format_FloatArg_OK;
begin
  SemanticOK(SrcFormatFloat);
end;

{ ------------------------------------------------------------------ }
{ String subscript S[N]                                               }
{ ------------------------------------------------------------------ }

procedure TStringOpsTests.TestSemantic_StringSubscript_NonStringError;
const
  Src =
    '''
        program T;
        var N: Int;
        var B: Int;
        begin
          B := N[0]
        end.
        ''';
begin
  SemanticError(Src);
end;

procedure TStringOpsTests.TestSemantic_StringSubscript_MultiByteCharError;
{ A multi-byte string literal (more than 1 byte) cannot coerce to a byte
  value for comparison with a string subscript.  Use a 2-ASCII-byte literal
  ('AB') to test this without triggering the parser's pre-existing
  limitation with bytes > 127 in string literals. }
const
  Src =
    '''
        program T;
        var S: string;
        begin
          if S[0] = 'AB' then WriteLn('yes')
        end.
        ''';
begin
  SemanticError(Src);
end;

{ ------------------------------------------------------------------ }
{ Delete / SetLength                                                   }
{ ------------------------------------------------------------------ }

procedure TStringOpsTests.TestSemantic_Delete_OK;
begin
  SemanticOK(
    '''
        program P; var S: string;
        begin S := 'hello'; Delete(S, 2, 3) end.
        ''');
end;

procedure TStringOpsTests.TestSemantic_Delete_NonStringError;
begin
  SemanticError(
    '''
        program P; var N: Int;
        begin Delete(N, 1, 1) end.
        ''');
end;

procedure TStringOpsTests.TestSemantic_SetLength_OK;
begin
  SemanticOK(
    '''
        program P; var S: string;
        begin S := 'hello'; SetLength(S, 3) end.
        ''');
end;

procedure TStringOpsTests.TestSemantic_SetLength_NonStringError;
begin
  SemanticError(
    '''
        program P; var N: Int;
        begin SetLength(N, 5) end.
        ''');
end;

{ ------------------------------------------------------------------ }
{ Low / High on strings                                               }
{ ------------------------------------------------------------------ }

procedure TStringOpsTests.TestSemantic_Low_StringArg_OK;
begin
  SemanticOK(
    'program P;'          + LineEnding +
    'var S: string; I: Int;' + LineEnding +
    'begin I := Low(S) end.');
end;

procedure TStringOpsTests.TestSemantic_High_StringArg_OK;
begin
  SemanticOK(
    'program P;'          + LineEnding +
    'var S: string; I: Int;' + LineEnding +
    'begin I := High(S) end.');
end;

procedure TStringOpsTests.TestSemantic_Low_StringArg_Accepted;
var
  L: TLexer;
  P: TParser;
  Pr: TProgram;
  A: TSemanticAnalyser;
  Expr: TASTExpr;
begin
  { Parse and analyse: the Int result narrows into an Integer variable }
  SemanticOK(
    'program P;'          + LineEnding +
    'var S: string; I: Int;' + LineEnding +
    'begin I := Low(S) end.');
end;

procedure TStringOpsTests.TestSemantic_High_StringArg_Accepted;
begin
  SemanticOK(
    'program P;'          + LineEnding +
    'var S: string; I: Int;' + LineEnding +
    'begin I := High(S) end.');
end;

procedure TStringOpsTests.TestCodegen_Delete_ImplicitSelfField_StoresThroughAddress;
const
  Src = '''
    program Prg;
    type TBox = class FS: string; procedure Trim2; end;
    procedure TBox.Trim2; begin Delete(FS, 0, 2) end;
    begin
    end.
    ''';
begin
  AssertEquals('the field''s address is parked across the call', '',
    AsmMissing(Src,
      #9'movq -8(%rbp), %rdx'#10#9'addq $8, %rdx'#10#9'pushq %rdx'#10 +
        #9'movq (%rdx), %rdi'#10#9'callq _StringRelease',
      #9'ldr x9, [sp]'#10#9'ldr x0, [x9]'#10#9'bl __StringDelete'));
end;

procedure TStringOpsTests.TestSemCodegen_ByteWriteIntoStringField;
const
  Src = '''
      program P;
      type
        TR = record S: string; end;
        TObj = class
          S: string;
          procedure Go();
        end;
      procedure TObj.Go();
      begin
        S[1] := 66
      end;
      procedure Put(var R: TR; O: TObj; var A: array of string);
      begin
        R.S[0] := 65;
        O.S[0] := 65;
        A[0][1] := 67
      end;
      begin
      end.
      ''';
  SrcGetter = '''
      program P;
      type
        TObj = class
          FG: string;
          function GetG(): string;
          property G: string read GetG;
        end;
      function TObj.GetG(): string;
      begin
        Result := FG
      end;
      var O: TObj;
      begin
        O.G[0] := 65
      end.
      ''';
var
  Prog: TProgram;
  Msg:  string;
begin
  Prog := Analyse(Src);
  Prog.Free();
  AssertEquals('each write makes the string unique in its slot', '',
    AsmMissing(Src, 'callq _StringUnique', 'bl __StringUnique'));
  Msg := '';
  try
    Prog := Analyse(SrcGetter);
    Prog.Free();
  except
    on E: ESemanticError do Msg := E.Message;
  end;
  AssertTrue('a getter property is not storage: ' + Msg,
    Pos('read through a method', Msg) >= 0);
end;

function ByteWriteProg(const AStmt: string): string;
begin
  Result := 'program Q;' + LineEnding +
    'const C = ''x''; CC = ''xy'';' + LineEnding +
    'var S, T: string; P: PChar;' + LineEnding +
    'begin' + LineEnding +
    '  S := ''abc''; T := ''q''; P := PChar(S);' + LineEnding +
    '  ' + AStmt + LineEnding +
    'end.' + LineEnding;
end;

procedure TStringOpsTests.TestSemantic_ByteElementWrite_StringValueMustBeByteShaped;
const
  Bad: array[0..8] of string = ('S[0] := UpCase(S[0]);', 'S[0] := T;',
    'S[0] := '''';', 'S[0] := ''ab'';', 'S[0] := CC;', 'P[0] := T;',
    'P[0] := UpCase(T);', 'P[0] := 1.5;', 'S[0] := 1.5;');
  Good: array[0..7] of string = ('S[0] := ''z'';', 'S[0] := C;',
    'S[0] := Chr(65);', 'S[0] := T[0];', 'S[0] := 65;', 'P[0] := C;',
    'P[0] := ''z'';', 'P[1] := Chr(66);');
var
  I: Int;
  Msg: string;
begin
  for I := 0 to High(Bad) do
  begin
    Msg := cp.test.harness.SemanticError(ByteWriteProg(Bad[I]));
    AssertTrue(Bad[I] + ' is rejected (got: ' + Msg + ')',
      Pos('element assignment', Msg) >= 0);
  end;
  for I := 0 to High(Good) do
    SemanticOK(ByteWriteProg(Good[I]));
end;

procedure TStringOpsTests.TestCodegen_LocalSelfAppend_AppendsInPlace;
const
  Src = '''
    program P;
    procedure Main();
    var
      S: string;
      I: Int;
    begin
      S := '';
      for I := 0 to 9 do
        S := S + IntToStr(I);
      WriteLn(S)
    end;
    begin
      Main()
    end.
    ''';
  SrcGlobal = '''
    program P;
    var
      G: string;
    begin
      G := 'a';
      G := G + 'b';
      WriteLn(G)
    end.
    ''';
begin
  AssertEquals('a local appends in place', '',
    AsmMissing(Src, 'callq _StringAppend', 'bl __StringAppend'));
  AssertEquals('a global concatenates', '',
    AsmMissing(SrcGlobal, 'callq _StringConcat', 'bl __StringConcat'));
  AssertTrue('a global does not append in place',
    AsmMissing(SrcGlobal, 'callq _StringAppend', 'bl __StringAppend') =
    TargetX86_64 + ' lacks [callq _StringAppend]; ' + TargetArm64 + ' lacks [bl __StringAppend]');
end;

procedure TStringOpsTests.TestCodegen_ConstParamByteAddr_NotMadeUnique;
const
  SrcConst =
    '''
    program P;
    type
      TR = record S: string; end;
      TW = record R: TR; end;
    function A(const S: string): Byte;
    begin
      Result := PByte(@S[0])^
    end;
    function B(const R: TR): Byte;
    begin
      Result := PByte(@R.S[0])^
    end;
    function C(const W: TW): Byte;
    begin
      Result := PByte(@W.R.S[0])^
    end;
    function D(const S: string): Byte;
      function Inner: Byte;
      begin
        Result := PByte(@S[0])^
      end;
    begin
      Result := Inner()
    end;
    var W: TW;
    begin
      WriteLn(A('x'), B(W.R), C(W), D('y'))
    end.
    ''';
  SrcValue =
    '''
    program P;
    function A(S: string): Byte;
    begin
      Result := PByte(@S[0])^
    end;
    begin
      WriteLn(A('x'))
    end.
    ''';
var
  Prog: TProgram;
begin
  Prog := Analyse(SrcConst);
  Prog.Free();
  AssertTrue('x86-64: no const parameter is made unique',
    Pos('_StringUnique', GenAsm(SrcConst, TargetX86_64)) < 0);
  AssertTrue('arm64: no const parameter is made unique',
    Pos('_StringUnique', GenAsm(SrcConst, TargetArm64)) < 0);
  AssertEquals('a by-value parameter is still made unique', '',
    AsmMissing(SrcValue, 'callq _StringUnique', 'bl __StringUnique'));
end;

initialization
  RegisterTest(TStringOpsTests);

end.
