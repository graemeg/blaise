{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.pchar;

{ Tests for PChar type: PChar(str) cast and string(pchar) cast.
  Covers semantic analysis and QBE IR code generation. }

interface

uses
  Classes, SysUtils, blaise.testing,
  uLexer, uParser, uAST, uSymbolTable, uSemantic, cp.test.harness;

type
  TPCharTests = class(TTestCase)
  private
    function AnalyseSrc(const ASrc: string): TProgram;
  published
    { ------------------------------------------------------------------ }
    { Semantic                                                             }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_PChar_CastFromString;
    procedure TestSemantic_PChar_VarKind;
    procedure TestSemantic_String_CastFromPChar;
    { PChar(P)[I] := V is an assignable subscript, as its read is
      (BUG-20261113-cast-subscript-lvalue) }
    procedure TestSemantic_PCharCastSubscript_Assignable;
    procedure TestSemantic_PCharCastSubscript_FloatIndex_Rejected;
    procedure TestSemantic_NonArraySubscriptBase_NamesTheType;

    { ------------------------------------------------------------------ }
    { Codegen                                                              }
    { ------------------------------------------------------------------ }
    procedure TestCodegen_PCharSubscript_StoresByteDirectly;
  end;

implementation

function TPCharTests.AnalyseSrc(const ASrc: string): TProgram;
var L: TLexer; P: TParser; A: TSemanticAnalyser;
begin
  L := TLexer.Create(ASrc);
  P := TParser.Create(L);
  try
    Result := P.Parse();
  finally
    P.Free(); L.Free();
  end;
  A := TSemanticAnalyser.Create();
  try
    A.Analyse(Result);
  finally
    A.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ Shared source snippets                                              }
{ ------------------------------------------------------------------ }

const
  SrcPCharCast =
    '''
        program PC;
        procedure Foo(s: string);
        var p: PChar;
        begin
          p := PChar(s)
        end;
        begin end.
        ''';

  SrcStringCast =
    '''
        program PC;
        function Bar(p: PChar): string;
        begin
          Result := string(p)
        end;
        begin end.
        ''';

{ ------------------------------------------------------------------ }
{ Semantic tests                                                      }
{ ------------------------------------------------------------------ }

procedure TPCharTests.TestSemantic_PChar_CastFromString;
var P: TProgram; MDecl: TMethodDecl; Assign: TAssignment;
begin
  P := AnalyseSrc(SrcPCharCast);
  try
    MDecl  := TMethodDecl(P.Block.ProcDecls[0]);
    Assign := TAssignment(MDecl.Body.Stmts[0]);
    AssertNotNull('assign expr resolved', Assign.Expr.ResolvedType);
    AssertEquals('PChar(s) resolves to tyPChar',
      Ord(tyPChar), Ord(Assign.Expr.ResolvedType.Kind));
  finally P.Free(); end;
end;

procedure TPCharTests.TestSemantic_PCharCastSubscript_Assignable;
begin
  AssertEquals('accepted', '', SemanticError(
    '''
        program P;
        var B: array[0..7] of Byte; Q: Pointer; I: Int64;
        begin
          Q := @B[0]; I := 1;
          PChar(Q)[I] := 'x';
          PChar(Q)[0] := Chr(65)
        end.
        '''));
end;

procedure TPCharTests.TestSemantic_PCharCastSubscript_FloatIndex_Rejected;
var
  Msg: string;
begin
  Msg := SemanticError(
    '''
        program P;
        var B: array[0..7] of Byte; Q: Pointer; D: Float64;
        begin
          Q := @B[0]; D := 1.0;
          PChar(Q)[D] := 'x'
        end.
        ''');
  AssertTrue('float index rejected, got: ' + Msg,
    Pos('PChar subscript index must be an integer', Msg) >= 0);
end;

procedure TPCharTests.TestSemantic_NonArraySubscriptBase_NamesTheType;
var
  Msg: string;
begin
  Msg := SemanticError(
    '''
        program P;
        var Q: Pointer;
        begin
          Q := nil;
          Int64(Q)[0] := 1
        end.
        ''');
  AssertTrue('names the base type, not multi-dimensional, got: ' + Msg,
    (Pos('Int64', Msg) >= 0) and (Pos('Multi-dimensional', Msg) < 0));
end;

procedure TPCharTests.TestSemantic_PChar_VarKind;
var P: TProgram; MDecl: TMethodDecl; Decl: TVarDecl;
begin
  P := AnalyseSrc(SrcPCharCast);
  try
    MDecl := TMethodDecl(P.Block.ProcDecls[0]);
    Decl  := TVarDecl(MDecl.Body.Decls[0]);
    AssertNotNull('ResolvedType set', Decl.ResolvedType);
    AssertEquals('var p: PChar resolves to tyPChar',
      Ord(tyPChar), Ord(Decl.ResolvedType.Kind));
  finally P.Free(); end;
end;

procedure TPCharTests.TestSemantic_String_CastFromPChar;
var P: TProgram; MDecl: TMethodDecl; Assign: TAssignment;
begin
  P := AnalyseSrc(SrcStringCast);
  try
    MDecl  := TMethodDecl(P.Block.ProcDecls[0]);
    Assign := TAssignment(MDecl.Body.Stmts[0]);
    AssertNotNull('assign expr resolved', Assign.Expr.ResolvedType);
    AssertEquals('string(p) resolves to tyString',
      Ord(tyString), Ord(Assign.Expr.ResolvedType.Kind));
  finally P.Free(); end;
end;

{ ------------------------------------------------------------------ }
{ Codegen tests                                                       }
{ ------------------------------------------------------------------ }

procedure TPCharTests.TestCodegen_PCharSubscript_StoresByteDirectly;
const
  { p[i] := Chr(N) and p[i] := #0 store one byte straight from an immediate:
    no call to the _Chr RTL helper, and no string literal built for the char.
    Invisible when the program runs (the byte is right either way), so this
    is an assembly check, on both ISAs. }
  Src = '''
    program PCC;
    var p: PChar;
    begin
      p := GetMem(4);
      p[0] := Chr(65);
      p[1] := #0;
      FreeMem(p)
    end.
    ''';
var
  AsmT: string;
begin
  AssertEquals('byte store', '', AsmMissing(Src, 'movb', 'strb'));
  AsmT := GenAsm(Src, TargetX86_64);
  AssertTrue('x86-64: no _Chr call', Pos('_Chr', AsmT) < 0);
  AssertTrue('x86-64: no string literal', Pos('__s.n0', AsmT) < 0);
  AsmT := GenAsm(Src, TargetArm64);
  AssertTrue('arm64: no _Chr call', Pos('_Chr', AsmT) < 0);
  AssertTrue('arm64: no string literal', Pos('__s.n0', AsmT) < 0);
end;

initialization
  RegisterTest(TPCharTests);

end.
