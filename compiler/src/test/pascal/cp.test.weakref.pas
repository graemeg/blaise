{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for the [Weak] attribute: zeroing weak references used to break
  reference cycles under universal ARC.  Organised in the order the
  feature is implemented:

    1. Lexer    — tkLBracket / tkRBracket token recognition.
    2. Parser   — [Ident] attribute list before var and field decls.
    3. Semantic — resolve WeakAttribute (with suffix fallback) and flag
                  the declaration; reject on non-reference types.
    4. Codegen  — weak vars use _WeakAssign / _WeakClear at every ARC
                  insertion site (run-time coverage:
                  TE2EArcTests.TestRun_WeakAndUnretained_NonOwning).
    5. E2E      — parent/child cycle that leaks without [Weak] and is
                  valgrind-clean with it.

  Each section is driven by a TDD cycle: failing test first, then the
  minimum code change to pass it.  When tests in a section pass, they
  act as a regression fence for later work. }

unit cp.test.weakref;

interface

uses
  Classes, SysUtils, blaise.testing,
  uLexer, uParser, uAST, uSymbolTable, uSemantic, cp.test.harness;

type
  TWeakRefTests = class(TTestCase)
  private
    function ParseSrc(const ASrc: string): TProgram;
    function AnalyseSrc(const ASrc: string): TProgram;
    procedure AnalyseExpectError(const ASrc, AExpectedFragment: string);
    function NonOwningArgMsg(const AMethodBody, AMainBody: string): string;
    function MsgText(const AMsg: string): string;
  published
    { ------------------------------------------------------------------ }
    { Lexer — bracket tokens                                               }
    { ------------------------------------------------------------------ }
    procedure TestLex_LBracket;
    procedure TestLex_RBracket;

    { ------------------------------------------------------------------ }
    { Parser — attribute list on var and field declarations                }
    { ------------------------------------------------------------------ }
    procedure TestParse_WeakAttribute_OnVarDecl;
    procedure TestParse_WeakAttribute_OnClassField;
    procedure TestParse_UnknownAttribute_AcceptedSilently;
    procedure TestParse_MultipleAttributes_OnVar;

    { ------------------------------------------------------------------ }
    { Semantic — name resolution + type validation                         }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_Weak_OnClassVar_OK;
    procedure TestSemantic_Weak_OnInterfaceVar_OK;
    procedure TestSemantic_Weak_OnInteger_RaisesError;
    procedure TestSemantic_Weak_OnString_RaisesError;
    procedure TestSemantic_WeakAttribute_SuffixMatches_Weak;

    { ------------------------------------------------------------------ }
    { [Unretained] — non-owning, no ARC, no weak registry                 }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_Unretained_OnInteger_RaisesError;
    procedure TestSemantic_Unretained_WithWeak_RaisesError;

    { ------------------------------------------------------------------ }
    { Codegen — a weak read loads and retains as one step (_WeakLoad)      }
    { BUG-20261219-weak-read-race: a plain load then a retain could retain }
    { an object whose last owner, on another thread, was freeing it.      }
    { Run-time coverage: TE2EThreadingTests.TestRun_WeakReads_*, and      }
    { TE2ELeakCheckTests.TestDebug_WeakReadsEveryConstruct_NoLeak.         }
    { ------------------------------------------------------------------ }
    { every class-typed weak read -- a variable, a field of Self, a field of
      an object, a global; as a value, a receiver, a base, an argument and the
      receiver bound into a method pointer (@W.M),
      written by name or as an expression -- calls _WeakLoad once }
    procedure TestCodegen_WeakClassReads_EveryForm_CallWeakLoad;
    { the same for a weak interface: a value, a receiver, an argument, a
      cast to its class }
    procedure TestCodegen_WeakInterfaceReads_CallWeakLoad;
    { a weak interface's (obj, itab) pair is stored by _WeakAssignIntf and
      read by _WeakLoadIntf -- a variable, a field, nil -- never half by
      half: a load on another thread could pair one object with another's
      interface table.  Run-time coverage:
      TE2EThreadingTests.TestRun_WeakInterfacePair_NeverMixed }
    procedure TestCodegen_WeakInterfacePair_OneStep;
    { a weak variable read by a closure or a nested routine }
    procedure TestCodegen_CapturedWeakReads_CallWeakLoad;
    { a nil test (= nil, <> nil, Assigned) is a plain load of the slot; a
      weak base under it is still read through _WeakLoad }
    procedure TestCodegen_WeakNilTests_PlainLoad;
    { a [Weak Self] closure loads Self through _WeakLoad once, on entry, and
      holds it for the call: its Self and field reads use that }
    procedure TestCodegen_WeakSelfClosure_HoldsSelfForTheCall;

    { ------------------------------------------------------------------ }
    { Unit-level globals (BUG-20261219-weak-unit-global): a [Weak] or      }
    { [Unretained] global declared in a unit's interface or implementation }
    { section, or a unit threadvar, was silently strong -- the attribute   }
    { was never resolved there.  Run-time coverage:                        }
    { TSepCompileTests.TestWarmRebuild_WeakUnitGlobalsZeroOnTargetDeath.   }
    { ------------------------------------------------------------------ }
    { the unit's own stores register each weak slot (_WeakAssign), its reads
      go through _WeakLoad, and its finalization deregisters the globals }
    procedure TestCodegen_WeakUnitGlobals_AssignLoadAndClear;
    { a program storing to and reading a unit's weak global does the same }
    procedure TestCodegen_WeakUnitGlobal_UsedFromProgram;
    { an [Unretained] unit global is a plain store: no retain, no release }
    procedure TestCodegen_UnretainedUnitGlobal_TakesNoReference;
    { the attribute is checked on a unit global as on a program one }
    procedure TestSemantic_WeakUnitGlobal_OnInteger_RaisesError;
    { program exit releases no [Unretained] program global: x86-64 released
      the reference it never took (BUG-20261219-x86-unretained-global-exit) }
    procedure TestCodegen_UnretainedProgramGlobal_NotReleasedAtExit;

    { ------------------------------------------------------------------ }
    { Static vars (BUG-20261219-weak-static-var): `static var [Weak] V`    }
    { of a class or record, generic or not, was silently strong -- the    }
    { attribute never reached the static var's symbols.  Run-time         }
    { coverage: TSepCompileTests.TestWarmRebuild_WeakStaticVarsZero...    }
    { ------------------------------------------------------------------ }
    { stores, bare and qualified, register the slot; reads -- a value, a
      receiver, a field base -- go through _WeakLoad; a nil test does not }
    procedure TestCodegen_WeakStaticVars_AssignAndLoad;
    { an [Unretained] static var is a plain store, never released }
    procedure TestCodegen_UnretainedStaticVar_TakesNoReference;
    { the attribute is checked on a static var as on any variable }
    procedure TestSemantic_WeakStaticVar_OnInteger_RaisesError;
    { a [Weak] field of a generic record instance: its store registers the
      slot and its read goes through _WeakLoad
      (BUG-20261219-weak-generic-record-field) }
    procedure TestCodegen_WeakGenericRecordField_AssignAndLoad;
    { the attribute is checked against the instance's field type }
    procedure TestSemantic_WeakGenericRecordField_OnInteger_RaisesError;
    { a copy of a record takes a reference to the weak box in each of its
      [Weak] fields, class or interface, and drops the one it overwrites
      without clearing the slot (R := R would lose it): a copy that shared
      the bytes alone named freed memory once the target died.  Run-time
      coverage: TE2EThreadingTests.TestRun_WeakRecordFields_* }
    procedure TestCodegen_WeakRecordField_CopyAddsReference;
    { W.Free() on a [Weak] W clears the slot through the weak table and
      releases nothing; on an [Unretained] one it only stores nil
      (BUG-20261219-weak-free-overrelease) }
    procedure TestCodegen_FreeOnNonOwningReference_ClearsOnly;
    { for W in A with a [Weak] W stores each element through _WeakAssign; the
      loop stored the object into W's slot itself, which holds a weak box
      (BUG-20261220-forin-weak-loop-variable).  Run-time coverage:
      TE2EArcTests.TestRun_ForIn_NonOwningLoopVariable }
    procedure TestCodegen_ForInWeakVariable_AssignsThroughWeakTable;
    { a [Weak] or [Unretained] slot passed as a var or out argument, or
      its address taken, is rejected: the callee would store into it as an
      owning slot.  Every form -- a local, a global, a field of Self or of
      another object, a static var bare or qualified, a field of a generic
      record instance -- through a routine, a function in an expression, a
      method and an interface method }
    procedure TestSemantic_NonOwningSlot_AsVarArgOrAddress_Rejected;
    { the same for a unit global, from the program and inside the unit }
    procedure TestSemantic_NonOwningUnitGlobal_AsVarArg_Rejected;
    { a by-value or const argument, and a local copy passed as var, stay legal }
    procedure TestSemantic_NonOwningSlot_ByValueAndLocalCopy_Accepted;
  end;

implementation

{ ------------------------------------------------------------------ }
{ Helpers                                                             }
{ ------------------------------------------------------------------ }

function TWeakRefTests.ParseSrc(const ASrc: string): TProgram;
var
  L: TLexer;
  P: TParser;
begin
  L := TLexer.Create(ASrc);
  P := TParser.Create(L);
  try
    Result := P.Parse();
  finally
    P.Free();
    L.Free();
  end;
end;

function TWeakRefTests.AnalyseSrc(const ASrc: string): TProgram;
var
  Prog:     TProgram;
  Analyser: TSemanticAnalyser;
begin
  Prog     := ParseSrc(ASrc);
  Analyser := TSemanticAnalyser.Create();
  try
    Analyser.Analyse(Prog);
    Result := Prog;
  finally
    Analyser.Free();
  end;
end;

procedure TWeakRefTests.AnalyseExpectError(const ASrc, AExpectedFragment: string);
var
  Raised: Boolean;
  Msg:    string;
begin
  Raised := False;
  Msg    := '';
  try
    AnalyseSrc(ASrc).Free();
  except
    on E: ESemanticError do
    begin
      Raised := True;
      Msg    := E.FMessage;
    end;
  end;
  AssertTrue('expected ESemanticError', Raised);
  AssertTrue(
    Format('error message ''%s'' did not contain ''%s''', [Msg, AExpectedFragment]),
    Pos(LowerCase(AExpectedFragment), LowerCase(Msg)) > 0);
end;

{ ------------------------------------------------------------------ }
{ Lexer                                                               }
{ ------------------------------------------------------------------ }

procedure TWeakRefTests.TestLex_LBracket;
var
  L:   TLexer;
  Tok: TToken;
begin
  L := TLexer.Create('[');
  try
    Tok := L.Next();
    AssertEquals('kind is tkLBracket', Ord(tkLBracket), Ord(Tok.Kind));
  finally
    L.Free();
  end;
end;

procedure TWeakRefTests.TestLex_RBracket;
var
  L:   TLexer;
  Tok: TToken;
begin
  L := TLexer.Create(']');
  try
    Tok := L.Next();
    AssertEquals('kind is tkRBracket', Ord(tkRBracket), Ord(Tok.Kind));
  finally
    L.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ Parser                                                              }
{ ------------------------------------------------------------------ }

const
  SrcWeakOnVar =
    '''
        program P;
        type
          TFoo = class
            X: Int;
          end;
        var
          [Weak] F: TFoo;
        begin
        end.
        ''';

  SrcWeakOnField =
    '''
        program P;
        type
          TParent = class
          end;
          TChild = class
            [Weak] Parent: TParent;
          end;
        begin
        end.
        ''';

  SrcUnknownAttr =
    '''
        program P;
        type
          TFoo = class
          end;
        var
          [SomeUnknown] F: TFoo;
        begin
        end.
        ''';

  SrcMultiAttr =
    '''
        program P;
        type
          TFoo = class
          end;
        var
          [Weak][SomeOther] F: TFoo;
        begin
        end.
        ''';

procedure TWeakRefTests.TestParse_WeakAttribute_OnVarDecl;
var
  Prog: TProgram;
  VD:   TVarDecl;
begin
  Prog := ParseSrc(SrcWeakOnVar);
  try
    AssertEquals('one var decl in block', 1, Prog.Block.Decls.Count);
    VD := TVarDecl(Prog.Block.Decls[0]);
    AssertNotNull('attributes list allocated', VD.Attributes);
    AssertTrue('Weak attribute recorded',
      VD.Attributes.IndexOf('Weak') >= 0);
  finally
    Prog.Free();
  end;
end;

procedure TWeakRefTests.TestParse_WeakAttribute_OnClassField;
var
  Prog:  TProgram;
  TD:    TTypeDecl;
  Cls:   TClassTypeDef;
  FDecl: TFieldDecl;
  I:     Int;
begin
  Prog := ParseSrc(SrcWeakOnField);
  try
    { Locate TChild among the type decls and pull its Parent field. }
    TD  := nil;
    for I := 0 to Prog.Block.TypeDecls.Count - 1 do
      if SameText(TTypeDecl(Prog.Block.TypeDecls[I]).Name, 'TChild') then
      begin
        TD := TTypeDecl(Prog.Block.TypeDecls[I]);
        Break;
      end;
    AssertNotNull('TChild declared', TD);
    Cls := TClassTypeDef(TD.Def);
    AssertEquals('TChild has one field', 1, Cls.Fields.Count);
    FDecl := TFieldDecl(Cls.Fields[0]);
    AssertNotNull('field attributes allocated', FDecl.Attributes);
    AssertTrue('Weak attribute recorded on field',
      FDecl.Attributes.IndexOf('Weak') >= 0);
  finally
    Prog.Free();
  end;
end;

procedure TWeakRefTests.TestParse_UnknownAttribute_AcceptedSilently;
var
  Prog: TProgram;
begin
  { Parser must accept attributes it doesn't recognise — forward-compatibility
    with user-defined attributes.  Recording the name is sufficient. }
  Prog := ParseSrc(SrcUnknownAttr);
  try
    AssertEquals('one var decl parsed despite unknown attr',
      1, Prog.Block.Decls.Count);
    AssertTrue('attribute name captured',
      TVarDecl(Prog.Block.Decls[0]).Attributes.IndexOf('SomeUnknown') >= 0);
  finally
    Prog.Free();
  end;
end;

procedure TWeakRefTests.TestParse_MultipleAttributes_OnVar;
var
  Prog: TProgram;
  VD:   TVarDecl;
begin
  Prog := ParseSrc(SrcMultiAttr);
  try
    VD := TVarDecl(Prog.Block.Decls[0]);
    AssertTrue('Weak recorded',      VD.Attributes.IndexOf('Weak') >= 0);
    AssertTrue('SomeOther recorded', VD.Attributes.IndexOf('SomeOther') >= 0);
  finally
    Prog.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ Semantic                                                            }
{ ------------------------------------------------------------------ }

const
  SrcSemWeakClassVar =
    '''
        program P;
        type
          TFoo = class
          end;
        var
          [Weak] F: TFoo;
        begin
        end.
        ''';

  SrcSemWeakInterfaceVar =
    '''
        program P;
        type
          IFoo = interface
            procedure DoIt;
          end;
        var
          [Weak] F: IFoo;
        begin
        end.
        ''';

  SrcSemWeakInt =
    '''
        program P;
        var
          [Weak] N: Int;
        begin
        end.
        ''';

  SrcSemWeakString =
    '''
        program P;
        var
          [Weak] S: string;
        begin
        end.
        ''';

  SrcSemWeakSuffix =
    '''
        program P;
        type
          TFoo = class
          end;
        var
          [WeakAttribute] F: TFoo;
        begin
        end.
        ''';

procedure TWeakRefTests.TestSemantic_Weak_OnClassVar_OK;
var
  Prog: TProgram;
  VD:   TVarDecl;
begin
  Prog := AnalyseSrc(SrcSemWeakClassVar);
  try
    VD := TVarDecl(Prog.Block.Decls[0]);
    AssertTrue('IsWeak flag set on class var', VD.IsWeak);
  finally
    Prog.Free();
  end;
end;

procedure TWeakRefTests.TestSemantic_Weak_OnInterfaceVar_OK;
var
  Prog: TProgram;
  VD:   TVarDecl;
begin
  Prog := AnalyseSrc(SrcSemWeakInterfaceVar);
  try
    VD := TVarDecl(Prog.Block.Decls[0]);
    AssertTrue('IsWeak flag set on interface var', VD.IsWeak);
  finally
    Prog.Free();
  end;
end;

procedure TWeakRefTests.TestSemantic_Weak_OnInteger_RaisesError;
begin
  AnalyseExpectError(SrcSemWeakInt, 'weak');
end;

procedure TWeakRefTests.TestSemantic_Weak_OnString_RaisesError;
begin
  AnalyseExpectError(SrcSemWeakString, 'weak');
end;

procedure TWeakRefTests.TestSemantic_WeakAttribute_SuffixMatches_Weak;
var
  Prog: TProgram;
  VD:   TVarDecl;
begin
  { [WeakAttribute] is the long form; the compiler must resolve it the
    same way as [Weak] by stripping the 'Attribute' suffix. }
  Prog := AnalyseSrc(SrcSemWeakSuffix);
  try
    VD := TVarDecl(Prog.Block.Decls[0]);
    AssertTrue('IsWeak set via long form', VD.IsWeak);
  finally
    Prog.Free();
  end;
end;

const
  { [Unretained] on a non-class field is rejected. }
  SrcSemUnretainedInt =
    '''
        program P;
        type
          TFoo = class
            [Unretained] N: Int;
          end;
        begin
        end.
        ''';

  { [Weak] and [Unretained] together is rejected. }
  SrcSemUnretainedWithWeak =
    '''
        program P;
        type
          TFoo = class
          end;
          TBar = class
            [Weak][Unretained] F: TFoo;
          end;
        begin
        end.
        ''';

procedure TWeakRefTests.TestSemantic_Unretained_OnInteger_RaisesError;
begin
  AnalyseExpectError(SrcSemUnretainedInt, 'Unretained');
end;

procedure TWeakRefTests.TestSemantic_Unretained_WithWeak_RaisesError;
begin
  AnalyseExpectError(SrcSemUnretainedWithWeak, 'mutually exclusive');
end;

{ ------------------------------------------------------------------ }
{ Codegen — weak reads through _WeakLoad                                }
{ ------------------------------------------------------------------ }

function CountOf(const AText, ANeedle: string): Int;
var
  P: Int;
  Rest: string;
begin
  Result := 0;
  Rest := AText;
  P := Pos(ANeedle, Rest);
  while P >= 0 do
  begin
    Inc(Result);
    Rest := Copy(Rest, P + Length(ANeedle), Length(Rest));
    P := Pos(ANeedle, Rest);
  end;
end;

{ The _WeakLoad calls in ASrc's assembly on each ISA. }
function WeakLoadCalls(const ASrc: string): string;
begin
  Result := Format('x86-64 %d, arm64 %d',
    [CountOf(GenAsm(ASrc, TargetX86_64), #9'callq _WeakLoad'),
     CountOf(GenAsm(ASrc, TargetArm64), #9'bl __WeakLoad')]);
end;

procedure TWeakRefTests.TestCodegen_WeakClassReads_EveryForm_CallWeakLoad;
const
  Src = '''
    program P;
    type
      TMeth = procedure of object;
      TNode = class
        N: Int;
        [Weak] Peer: TNode;
        procedure Run;
        procedure Reads;
      end;
    var
      [Weak] GW: TNode;
    procedure TNode.Run;
    begin
    end;
    procedure Show(A: TNode);
    begin
    end;
    procedure TNode.Reads;
    var
      S: TNode;
      X: Int;
      M: TMeth;
    begin
      S := Peer;
      M := @Peer.Run;
      Peer.Run();
      X := Peer.N;
      Peer.N := 1;
    end;
    procedure Locals(H: TNode);
    var
      [Weak] W: TNode;
      S: TNode;
      X: Int;
      M: TMeth;
    begin
      W := H;
      M := @W.Run;
      M := @H.Peer.Run;
      M := @GW.Run;
      S := W;
      W.Run();
      X := W.N;
      W.N := 2;
      S := H.Peer;
      H.Peer.Run();
      Show(W);
      Show(H.Peer);
      S := GW;
      GW.Run();
    end;
    begin
    end.
    ''';
begin
  AssertEquals('weak reads', 'x86-64 18, arm64 18', WeakLoadCalls(Src));
end;

procedure TWeakRefTests.TestCodegen_WeakInterfaceReads_CallWeakLoad;
const
  Src = '''
    program P;
    type
      IThing = interface
        function Val: Int;
      end;
      TNode = class(TObject, IThing)
        [Weak] WI: IThing;
        function Val: Int;
      end;
    function TNode.Val: Int;
    begin
      Result := 1;
    end;
    procedure UseI(A: IThing);
    begin
    end;
    procedure Reads(H: TNode);
    var
      [Weak] W: IThing;
      I: IThing;
      X: Int;
      O: TNode;
    begin
      W := H;
      I := W;
      X := W.Val();
      UseI(W);
      O := TNode(W);
      X := H.WI.Val();
      I := H.WI;
    end;
    begin
    end.
    ''';
begin
  AssertEquals('weak interface reads', 'x86-64 6, arm64 6',
    WeakLoadCalls(Src));
end;

procedure TWeakRefTests.TestCodegen_CapturedWeakReads_CallWeakLoad;
const
  Src = '''
    program P;
    type
      TNode = class
        N: Int;
      end;
    procedure Reads(H: TNode);
    var
      [Weak] W: TNode;
      F: reference to function: Int;
      procedure Nested;
      begin
        WriteLn(W.N);
      end;
    begin
      W := H;
      F := function: Int begin Result := W.N end;
      Nested();
      WriteLn(F());
    end;
    begin
    end.
    ''';
begin
  AssertEquals('captured weak reads', 'x86-64 2, arm64 2', WeakLoadCalls(Src));
end;

procedure TWeakRefTests.TestCodegen_WeakNilTests_PlainLoad;
const
  Src = '''
    program P;
    type
      TNode = class
        [Weak] Peer: TNode;
      end;
    procedure Tests(H: TNode);
    var
      [Weak] W: TNode;
      B: Boolean;
    begin
      W := H;
      if W <> nil then
        B := True;
      if H.Peer = nil then
        B := False;
      B := Assigned(W) or (nil = H.Peer);
      while W <> nil do
        W := nil;
      B := W.Peer <> nil;
    end;
    begin
    end.
    ''';
begin
  { only the dereferenced base W of W.Peer <> nil }
  AssertEquals('weak nil tests', 'x86-64 1, arm64 1', WeakLoadCalls(Src));
end;

procedure TWeakRefTests.TestCodegen_WeakSelfClosure_HoldsSelfForTheCall;
const
  Src = '''
    program P;
    type
      TProc = reference to procedure;
      TBox = class
        FValue: Int;
        procedure Wire;
      end;
    var
      G: TProc;
    procedure TBox.Wire;
    begin
      G := procedure [Weak Self]
      begin
        if Self <> nil then
          WriteLn(FValue, Self.FValue);
      end;
    end;
    begin
    end.
    ''';
begin
  AssertEquals('one held load on entry', 'x86-64 1, arm64 1',
    WeakLoadCalls(Src));
end;

{ ------------------------------------------------------------------ }
{ Unit-level globals                                                    }
{ ------------------------------------------------------------------ }

{ The _WeakAssign, _WeakLoad and _WeakClear calls in AAsm on each ISA. }
function WeakCalls(const AX86, AArm64: string): string;
begin
  Result := Format('x86-64 assign %d load %d clear %d, ' +
    'arm64 assign %d load %d clear %d',
    [CountOf(AX86, #9'callq _WeakAssign'), CountOf(AX86, #9'callq _WeakLoad'),
     CountOf(AX86, #9'callq _WeakClear'),
     CountOf(AArm64, #9'bl __WeakAssign'), CountOf(AArm64, #9'bl __WeakLoad'),
     CountOf(AArm64, #9'bl __WeakClear')]);
end;

const
  SrcWeakUnitGlobals = '''
    unit UWeakGlobals;
    interface
    type
      TNode = class
        N: Int;
      end;
    var
      [Weak] UW: TNode;
    threadvar
      [Weak] TW: TNode;
    procedure Store(A: TNode);
    procedure Load();
    implementation
    var
      [Weak] IW: TNode;
    procedure Store(A: TNode);
    begin
      UW := A;
      IW := A;
      TW := A;
    end;
    procedure Load();
    var
      S: TNode;
    begin
      S := UW;
      S := IW;
      S := TW;
    end;
    end.
    ''';

procedure TWeakRefTests.TestCodegen_WeakUnitGlobals_AssignLoadAndClear;
begin
  { UW and IW are deregistered by the unit's finalization, TW by its
    threadvar finaliser }
  AssertEquals('unit weak globals',
    'x86-64 assign 3 load 3 clear 3, arm64 assign 3 load 3 clear 3',
    WeakCalls(GenUnitAsm(SrcWeakUnitGlobals, TargetX86_64),
      GenUnitAsm(SrcWeakUnitGlobals, TargetArm64)));
end;

procedure TWeakRefTests.TestCodegen_WeakUnitGlobal_UsedFromProgram;
const
  UnitSrc = '''
    unit UWeakG;
    interface
    var
      [Weak] UW: TObject;
    implementation
    end.
    ''';
  Src = '''
    program P;
    uses UWeakG;
    var
      S: TObject;
    begin
      S := TObject.Create();
      UW := S;
      S := UW;
    end.
    ''';
begin
  AssertEquals('weak unit global used from the program',
    'x86-64 assign 1 load 1 clear 1, arm64 assign 1 load 1 clear 1',
    WeakCalls(GenAsmWithUnit(UnitSrc, Src, TargetX86_64),
      GenAsmWithUnit(UnitSrc, Src, TargetArm64)));
end;

procedure TWeakRefTests.TestCodegen_UnretainedUnitGlobal_TakesNoReference;
const
  UnitSrc = '''
    unit UUnretG;
    interface
    var
      [Unretained] UU: TObject;
    procedure Store(const A: TObject);
    implementation
    var
      [Unretained] IU: TObject;
    procedure Store(const A: TObject);
    begin
      UU := A;
      IU := A;
    end;
    end.
    ''';
var
  X86, Arm: string;
begin
  X86 := GenUnitAsm(UnitSrc, TargetX86_64);
  Arm := GenUnitAsm(UnitSrc, TargetArm64);
  AssertEquals('no reference counting on [Unretained] unit globals',
    'x86-64 0 0, arm64 0 0',
    Format('x86-64 %d %d, arm64 %d %d',
      [CountOf(X86, '_ClassAddRef'), CountOf(X86, '_ClassRelease'),
       CountOf(Arm, '_ClassAddRef'), CountOf(Arm, '_ClassRelease')]));
end;

procedure TWeakRefTests.TestSemantic_WeakUnitGlobal_OnInteger_RaisesError;
const
  UnitSrc = '''
    unit UWeakInt;
    interface
    var
      [Weak] N: Int;
    implementation
    end.
    ''';
var
  Msg: string;
begin
  Msg := '';
  try
    GenUnitAsm(UnitSrc, TargetArm64);
  except
    on E: ESemanticError do
      Msg := E.FMessage;
  end;
  AssertTrue('[Weak] on an Int unit global is rejected: ' + Msg,
    Pos('[Weak] can only be applied', Msg) >= 0);
end;

procedure TWeakRefTests.TestCodegen_UnretainedProgramGlobal_NotReleasedAtExit;
const
  Src = '''
    program P;
    var
      [Unretained] GU: TObject;
    procedure Keep(const A: TObject);
    begin
      GU := A;
    end;
    begin
    end.
    ''';
var
  X86, Arm: string;
begin
  X86 := GenAsm(Src, TargetX86_64);
  Arm := GenAsm(Src, TargetArm64);
  AssertEquals('no reference counting on an [Unretained] program global',
    'x86-64 0 0, arm64 0 0',
    Format('x86-64 %d %d, arm64 %d %d',
      [CountOf(X86, '_ClassAddRef'), CountOf(X86, '_ClassRelease'),
       CountOf(Arm, '_ClassAddRef'), CountOf(Arm, '_ClassRelease')]));
end;

{ ------------------------------------------------------------------ }
{ Static vars                                                           }
{ ------------------------------------------------------------------ }

{ The _WeakAssign and _WeakLoad calls in AAsm on each ISA (program exit
  clears a weak global through the weak table on x86-64 only). }
function WeakAssignsAndLoads(const AX86, AArm64: string): string;
begin
  Result := Format('x86-64 assign %d load %d, arm64 assign %d load %d',
    [CountOf(AX86, #9'callq _WeakAssign'), CountOf(AX86, #9'callq _WeakLoad'),
     CountOf(AArm64, #9'bl __WeakAssign'), CountOf(AArm64, #9'bl __WeakLoad')]);
end;

procedure TWeakRefTests.TestCodegen_WeakStaticVars_AssignAndLoad;
const
  Src = '''
    program P;
    type
      TNode = class
        N: Int;
        procedure Run;
      end;
      TBox = class
        static var [Weak] SV: TNode;
        procedure Use(A: TNode);
      end;
      TRec = record
        static var [Weak] RV: TNode;
      end;
      TGBox<T> = class
        static var [Weak] GV: T;
      end;
      TGRec<T> = record
        static var [Weak] GR: T;
      end;
    procedure TNode.Run;
    begin
    end;
    procedure TBox.Use(A: TNode);
    var
      S: TNode;
    begin
      SV := A;
      S := SV;
      SV.Run();
    end;
    procedure Outside(A: TNode);
    var
      S: TNode;
      X: Int;
    begin
      TBox.SV := A;
      S := TBox.SV;
      TBox.SV.Run();
      X := TBox.SV.N;
      TRec.RV := A;
      S := TRec.RV;
      TGBox<TNode>.GV := A;
      S := TGBox<TNode>.GV;
      TGRec<TNode>.GR := A;
      S := TGRec<TNode>.GR;
      if TBox.SV <> nil then
        X := 1;
    end;
    begin
    end.
    ''';
begin
  AssertEquals('weak static vars', 'x86-64 assign 5 load 8, arm64 assign 5 load 8',
    WeakAssignsAndLoads(GenAsm(Src, TargetX86_64), GenAsm(Src, TargetArm64)));
end;

procedure TWeakRefTests.TestCodegen_UnretainedStaticVar_TakesNoReference;
const
  Src = '''
    program P;
    type
      TBox = class
        static var [Unretained] SU: TObject;
        procedure Keep(const A: TObject);
      end;
      TGBox<T> = class
        static var [Unretained] GU: T;
      end;
    procedure TBox.Keep(const A: TObject);
    begin
      SU := A;
    end;
    procedure Outside(const A: TObject);
    begin
      TBox.SU := A;
      TGBox<TObject>.GU := A;
    end;
    begin
    end.
    ''';
var
  X86, Arm: string;
begin
  X86 := GenAsm(Src, TargetX86_64);
  Arm := GenAsm(Src, TargetArm64);
  AssertEquals('no reference counting on an [Unretained] static var',
    'x86-64 0 0, arm64 0 0',
    Format('x86-64 %d %d, arm64 %d %d',
      [CountOf(X86, '_ClassAddRef'), CountOf(X86, '_ClassRelease'),
       CountOf(Arm, '_ClassAddRef'), CountOf(Arm, '_ClassRelease')]));
end;

procedure TWeakRefTests.TestSemantic_WeakStaticVar_OnInteger_RaisesError;
const
  Src = '''
    program P;
    type
      TBox = class
        static var [Weak] N: Int;
      end;
    begin
    end.
    ''';
begin
  AnalyseExpectError(Src, 'can only be applied to class or interface');
end;

procedure TWeakRefTests.TestCodegen_WeakGenericRecordField_AssignAndLoad;
const
  Src = '''
    program P;
    type
      TNode = class
      end;
      TGR<T> = record
        [Weak] W: T;
      end;
    procedure Use(A: TNode);
    var
      G: TGR<TNode>;
      S: TNode;
    begin
      G.W := A;
      S := G.W;
    end;
    begin
    end.
    ''';
begin
  AssertEquals('weak generic record field',
    'x86-64 assign 1 load 1, arm64 assign 1 load 1',
    WeakAssignsAndLoads(GenAsm(Src, TargetX86_64), GenAsm(Src, TargetArm64)));
end;

procedure TWeakRefTests.TestSemantic_WeakGenericRecordField_OnInteger_RaisesError;
const
  Src = '''
    program P;
    type
      TGR<T> = record
        [Weak] W: T;
      end;
    var
      G: TGR<Int>;
    begin
    end.
    ''';
begin
  AnalyseExpectError(Src, 'can only be applied to class or interface');
end;

procedure TWeakRefTests.TestCodegen_WeakRecordField_CopyAddsReference;
const
  Src = '''
    program P;
    type
      IThing = interface
        procedure Go();
      end;
      TRec = record
        [Weak] C: TObject;
        [Weak] I: IThing;
        [Unretained] U: TObject;
      end;
    procedure Keep(var D: TRec; const S: TRec);
    begin
      D := S;
    end;
    begin
    end.
    ''';
var
  X86, Arm: string;
begin
  X86 := GenAsm(Src, TargetX86_64);
  Arm := GenAsm(Src, TargetArm64);
  AssertEquals('weak fields of a copied record',
    'x86-64 add 2 release 2 clear 0, arm64 add 2 release 2 clear 0',
    Format('x86-64 add %d release %d clear %d, ' +
      'arm64 add %d release %d clear %d',
      [CountOf(X86, #9'callq _WeakAddRef'), CountOf(X86, #9'callq _WeakRelease'),
       CountOf(X86, #9'callq _WeakClear'),
       CountOf(Arm, #9'bl __WeakAddRef'), CountOf(Arm, #9'bl __WeakRelease'),
       CountOf(Arm, #9'bl __WeakClear')]));
end;

procedure TWeakRefTests.TestCodegen_FreeOnNonOwningReference_ClearsOnly;
const
  Src = '''
    program P;
    type
      TNode = class
        [Weak] FW: TNode;
        [Unretained] FU: TNode;
        procedure Drop;
      end;
    procedure TNode.Drop;
    begin
      FW.Free();
      FU.Free();
    end;
    procedure Locals(const H: TNode);
    var
      [Weak] W: TNode;
      [Unretained] U: TNode;
    begin
      W.Free();
      U.Free();
      H.FW.Free();
      H.FU.Free();
    end;
    begin
    end.
    ''';
var
  X86, Arm: string;
begin
  X86 := GenAsm(Src, TargetX86_64);
  Arm := GenAsm(Src, TargetArm64);
  AssertEquals('Free on non-owning references',
    'x86-64 assign 3 release 0, arm64 assign 3 release 0',
    Format('x86-64 assign %d release %d, arm64 assign %d release %d',
      [CountOf(X86, #9'callq _WeakAssign'), CountOf(X86, '_ClassRelease'),
       CountOf(Arm, #9'bl __WeakAssign'), CountOf(Arm, '_ClassRelease')]));
end;

procedure TWeakRefTests.TestCodegen_ForInWeakVariable_AssignsThroughWeakTable;
const
  Src = '''
    program P;
    procedure Go(const A: array of TObject);
    var [Weak] W: TObject;
    begin
      for W in A do
        WriteLn(Assigned(W));
    end;
    begin
    end.
    ''';
begin
  AssertEquals('for-in over a weak variable',
    'x86-64 assign 1 load 0 clear 1, arm64 assign 1 load 0 clear 1',
    WeakCalls(GenAsm(Src, TargetX86_64), GenAsm(Src, TargetArm64)));
end;

const
  NonOwningArgHead = '''
    program P;
    type
      TNode = class
        [Weak] FW: TNode;
        [Unretained] FU: TNode;
        static var [Weak] SW: TNode;
        static var [Unretained] SU: TNode;
        procedure Take(var V: TNode);
        procedure Run();
      end;
      INode = interface
        procedure Take(var V: TNode);
      end;
      TGR<T> = record
        [Weak] W: T;
      end;
    var
      [Weak] GW: TNode;
      [Unretained] GU: TNode;
      GR: TGR<TNode>;
      H: TNode;
      I: INode;
      P0: Pointer;
    procedure G(var V: TNode);
    begin
    end;
    procedure O(out V: TNode);
    begin
      V := nil;
    end;
    function F(var V: TNode): Int;
    begin
      Result := 0;
    end;
    procedure TNode.Take(var V: TNode);
    begin
    end;
    procedure TNode.Run();
    begin
    ''';
  NonOwningArgMid = '''

    end;
    begin
    ''';
  NonOwningArgTail = '''

    end.
    ''';

{ AMsg without its ' at line L col C in Unit' position }
function TWeakRefTests.MsgText(const AMsg: string): string;
var
  At: Int;
begin
  Result := AMsg;
  At := Pos(' at line ', AMsg);
  if At >= 0 then
    Result := Copy(AMsg, 0, At);
end;

function TWeakRefTests.NonOwningArgMsg(const AMethodBody, AMainBody: string): string;
begin
  Result := '';
  try
    AnalyseSrc(NonOwningArgHead + #10 + AMethodBody + #10 + NonOwningArgMid +
      #10 + AMainBody + #10 + NonOwningArgTail).Free();
  except
    on E: ESemanticError do
      Result := Self.MsgText(E.FMessage);
  end;
end;

procedure TWeakRefTests.TestSemantic_NonOwningSlot_AsVarArgOrAddress_Rejected;
const
  VarW = 'a [Weak] variable cannot be passed as a var or out argument; ' +
    'copy it to a local first';
  VarU = 'an [Unretained] variable cannot be passed as a var or out ' +
    'argument; copy it to a local first';
  AddrW = 'the address of a [Weak] variable cannot be taken; copy it to a ' +
    'local first';
  AddrU = 'the address of an [Unretained] variable cannot be taken; copy ' +
    'it to a local first';
var
  Got: string;
begin
  Got := '';
  Got := Got + 'FW:' + NonOwningArgMsg('G(FW);', '') + '|';
  Got := Got + 'FU:' + NonOwningArgMsg('G(FU);', '') + '|';
  Got := Got + 'SW:' + NonOwningArgMsg('G(SW);', '') + '|';
  Got := Got + 'SU:' + NonOwningArgMsg('O(SU);', '') + '|';
  Got := Got + 'GW:' + NonOwningArgMsg('', 'G(GW);') + '|';
  Got := Got + 'out GW:' + NonOwningArgMsg('', 'O(GW);') + '|';
  Got := Got + 'GU:' + NonOwningArgMsg('', 'G(GU);') + '|';
  Got := Got + 'F(H.FW):' + NonOwningArgMsg('', 'WriteLn(F(H.FW));') + '|';
  Got := Got + 'H.FU:' + NonOwningArgMsg('', 'G(H.FU);') + '|';
  Got := Got + 'TNode.SW:' + NonOwningArgMsg('', 'G(TNode.SW);') + '|';
  Got := Got + 'TNode.SU:' + NonOwningArgMsg('', 'G(TNode.SU);') + '|';
  Got := Got + 'GR.W:' + NonOwningArgMsg('', 'G(GR.W);') + '|';
  Got := Got + 'H.Take:' + NonOwningArgMsg('', 'H.Take(GW);') + '|';
  Got := Got + 'I.Take:' + NonOwningArgMsg('', 'I.Take(H.FW);') + '|';
  Got := Got + '@GW:' + NonOwningArgMsg('', 'P0 := @GW;') + '|';
  Got := Got + '@H.FU:' + NonOwningArgMsg('', 'P0 := @H.FU;') + '|';
  Got := Got + '@FW:' + NonOwningArgMsg('P0 := @FW;', '') + '|';
  Got := Got + '@TNode.SW:' + NonOwningArgMsg('', 'P0 := @TNode.SW;') + '|';
  AssertEquals('non-owning slots as var/out arguments or addresses',
    'FW:' + VarW + '|FU:' + VarU + '|SW:' + VarW + '|SU:' + VarU +
    '|GW:' + VarW + '|out GW:' + VarW + '|GU:' + VarU +
    '|F(H.FW):' + VarW + '|H.FU:' + VarU + '|TNode.SW:' + VarW +
    '|TNode.SU:' + VarU + '|GR.W:' + VarW + '|H.Take:' + VarW +
    '|I.Take:' + VarW + '|@GW:' + AddrW + '|@H.FU:' + AddrU +
    '|@FW:' + AddrW + '|@TNode.SW:' + AddrW + '|', Got);
end;

procedure TWeakRefTests.TestSemantic_NonOwningUnitGlobal_AsVarArg_Rejected;
const
  UnitInner = '''
    unit UWeakArgIn;
    interface
    type
      TNode = class
      end;
    procedure G(var V: TNode);
    implementation
    var
      [Unretained] IU: TNode;
    procedure G(var V: TNode);
    begin
    end;
    procedure Inner();
    begin
      G(IU);
    end;
    end.
    ''';
  UnitSrc = '''
    unit UWeakArg;
    interface
    type
      TNode = class
      end;
    var
      [Weak] GW: TNode;
    procedure G(var V: TNode);
    implementation
    procedure G(var V: TNode);
    begin
    end;
    end.
    ''';
  Src = '''
    program P;
    uses UWeakArg;
    begin
      G(GW);
    end.
    ''';
var
  UnitMsg, ProgMsg: string;
begin
  UnitMsg := '';
  try
    GenUnitAsm(UnitInner, TargetArm64);
  except
    on E: ESemanticError do
      UnitMsg := E.FMessage;
  end;
  ProgMsg := '';
  try
    GenAsmWithUnit(UnitSrc, Src, TargetArm64);
  except
    on E: ESemanticError do
      ProgMsg := E.FMessage;
  end;
  AssertEquals('unit global as var argument',
    'unit: an [Unretained] variable cannot be passed as a var or out ' +
    'argument; copy it to a local first | program: a [Weak] variable ' +
    'cannot be passed as a var or out argument; copy it to a local first',
    'unit: ' + Self.MsgText(UnitMsg) + ' | program: ' +
    Self.MsgText(ProgMsg));
end;

procedure TWeakRefTests.TestSemantic_NonOwningSlot_ByValueAndLocalCopy_Accepted;
begin
  AssertEquals('by value, const and a local copy', '',
    NonOwningArgMsg('''
      H := FW;
      G(H);
      WriteLn(FW = nil);
      ''', '''
      H := GW;
      G(H);
      H := TNode.SW;
      O(H);
      P0 := @H;
      '''));
end;

procedure TWeakRefTests.TestCodegen_WeakInterfacePair_OneStep;
const
  Src = '''
    program P;
    type
      IThing = interface
        procedure Go();
      end;
      THold = class
        [Weak] FW: IThing;
        procedure Keep(const X: IThing);
      end;
    var
      [Weak] GW: IThing;
    procedure THold.Keep(const X: IThing);
    begin
      FW := X;
      FW := nil;
    end;
    procedure Use(H: THold; const X: IThing);
    var
      [Weak] W: IThing;
      S: IThing;
    begin
      W := X;
      W := nil;
      GW := X;
      H.FW := X;
      S := W;
      S := GW;
      S := H.FW;
      W.Go();
    end;
    begin
    end.
    ''';
var
  X86, Arm: string;
begin
  X86 := GenAsm(Src, TargetX86_64);
  Arm := GenAsm(Src, TargetArm64);
  AssertEquals('pairs stored and loaded whole',
    'x86-64 store 6 load 4 halves 0, arm64 store 6 load 4 halves 0',
    Format('x86-64 store %d load %d halves %d, ' +
      'arm64 store %d load %d halves %d',
      [CountOf(X86, #9'callq _WeakAssignIntf'),
       CountOf(X86, #9'callq _WeakLoadIntf'),
       CountOf(X86, #9'callq _WeakAssign'#10) +
         CountOf(X86, #9'callq _WeakLoad'#10),
       CountOf(Arm, #9'bl __WeakAssignIntf'),
       CountOf(Arm, #9'bl __WeakLoadIntf'),
       CountOf(Arm, #9'bl __WeakAssign'#10) +
         CountOf(Arm, #9'bl __WeakLoad'#10)]));
end;

initialization
  RegisterTest(TWeakRefTests);

end.
