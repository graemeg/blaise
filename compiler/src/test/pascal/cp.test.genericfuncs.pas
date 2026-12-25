{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.genericfuncs;

{ Tests for standalone generic function monomorphization.
  Syntax: function Name<T>(Param: T): T — demand-driven instantiation on first call. }

interface

uses
  Classes, SysUtils, blaise.testing,
  uLexer, uParser, uAST, uSymbolTable, uSemantic, cp.test.harness;

type
  TGenericFuncTests = class(TTestCase)
  private
    function ParseSrc(const ASrc: string): TProgram;
    function AnalyseSrc(const ASrc: string): TProgram;
    function ProbeBody(const AAsm: string): string;
    procedure AssertProbeARC(const ASrc, ATarget: string; ABorrowed: Boolean);
  published
    { ------------------------------------------------------------------ }
    { Parser — generic function declarations                               }
    { ------------------------------------------------------------------ }
    procedure TestParse_GenericFunc_HasTypeParams;
    procedure TestParse_GenericFunc_TypeParamName;
    procedure TestParse_GenericFunc_TwoTypeParams;
    procedure TestParse_GenericFunc_ParamUsesTypeParam;
    procedure TestParse_GenericFunc_ReturnUsesTypeParam;

    { ------------------------------------------------------------------ }
    { Parser — generic function call sites                                 }
    { ------------------------------------------------------------------ }
    procedure TestParse_GenericFunc_CallSite_IsFuncCallExpr;
    procedure TestParse_GenericFunc_CallSite_Name;
    procedure TestParse_GenericFunc_CallSite_ArgCount;

    { ------------------------------------------------------------------ }
    { Semantic — instantiation on use                                      }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_GenericFunc_TemplateNotInstantiatedWithoutUse;
    procedure TestSemantic_GenericFunc_Usage_CreatesInstance;
    procedure TestSemantic_GenericFunc_ReturnType_IsInteger;
    procedure TestSemantic_GenericFunc_ParamType_IsInteger;

    { ------------------------------------------------------------------ }
    { Codegen — mangled names and emission                                 }
    { ------------------------------------------------------------------ }
    { Generic METHOD (method-level <T>) — monomorphised body + call site. }

    { ------------------------------------------------------------------ }
    { 'const' on a type-parameter param survives monomorphisation         }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_GenericMethod_ConstParamFlagPreserved;
    procedure TestCodegen_GenericClass_ConstStringParam_NoKeyARC;
    procedure TestCodegen_GenericClass_ByValStringParam_HasARC;
    { a generic function instance called a second time is the same instance
      (the second call instantiated it again and reported "Ambiguous
      overload of 'Twice<Int32>'") }
    procedure TestSemantic_GenericFunc_SecondCallReusesInstance;
    { The type parameter is bound inside the function BODY, not only in the
      signature and local var declarations: TBox<T>.Create() instantiated
      TBox<T> with a literal T ("Unknown type '^T' for field in
      'TPtrBox<T>'"), and SizeOf(T) was "Undeclared identifier 'T'". }
    procedure TestSemantic_GenericFunc_BodyConstructsGenericOfT;
    procedure TestSemantic_GenericFunc_BodySizeOfT;
    { T(X), a value cast to the type parameter, narrows like the concrete
      cast on both ISAs, in a generic class method and a generic function.
      arm64 rejected it: "call 'T' with no lowering"
      (BUG-20261028-arm64-typeparam-cast). }
    procedure TestCodegen_GenericClass_TypeParamCast_Narrows;
    procedure TestCodegen_GenericFunc_TypeParamCast_Narrows;
    { Every explicit call form of a generic method resolves: a STATIC
      generic method through the type name, an inherited one, the
      unqualified call from an instance and from a static method, and the
      statement forms (BUG-20261106-static-generic-method-call: all but
      Obj.M<T>(..) as an expression failed). }
    procedure TestSemantic_GenericMethod_EveryExplicitCallForm;
    procedure TestSemantic_StaticGenericMethod_InstanceIsStatic;
    procedure TestSemantic_StaticGenericMethod_ArgTypeChecked;
    { a generic method whose type arguments cannot be inferred (T appears
      only in the result) says to give them, instead of "No matching
      overload" }
    procedure TestSemantic_GenericMethod_UninferableTypeArgs_SaysExplicit;
    { ------------------------------------------------------------------ }
    { Type-argument inference from the arguments                         }
    { ------------------------------------------------------------------ }
    { F(C) resolves the same instance as F<TCircle>(C) }
    procedure TestSemantic_Infer_FromArg_SameInstanceAsExplicit;
    procedure TestSemantic_Infer_TwoTypeParams;
    procedure TestSemantic_Infer_StatementCall;
    { 'array of T' binds T to the argument's element type }
    procedure TestSemantic_Infer_FromArrayElement;
    { a literal (or an expression built only from literals) fills T only
      when no other argument binds it: Max(-1, W) with W: Int32 is
      Max<Int32> }
    procedure TestSemantic_Infer_LiteralYieldsToVariable;
    procedure TestSemantic_Infer_ConflictingArgs_Error;
    procedure TestSemantic_Infer_ResultOnlyTypeParam_Error;
    procedure TestSemantic_Infer_NilArg_Error;
    { the inferred argument is checked against the constraint }
    procedure TestSemantic_Infer_ConstraintChecked;
    { a non-generic routine of the same name is not displaced }
    procedure TestSemantic_Infer_NonGenericSameNameWins;
    { a static generic method called through its type infers too }
    procedure TestSemantic_Infer_StaticGenericMethod;
    { a RECORD may declare generic methods too, instance and static (its
      method pre-pass resolved their params eagerly: "Unknown type 'T'") }
    procedure TestSemantic_GenericMethod_OnRecord;
    { A generic routine's instance is analysed in the template's own
      context, not the caller's (BUG-20261203-generic-func-inherits-method-
      context): the caller's locals, its type's static members and its
      enclosing loop are not visible in the body }
    procedure TestSemantic_Instance_CallerLocalNotVisible;
    procedure TestSemantic_Instance_CallerStaticMemberNotVisible;
    procedure TestSemantic_Instance_CallerLoopDoesNotAllowBreak;
    { a generic routine declared inside a routine or method is rejected with
      a diagnostic: its template was emitted as an ordinary routine, and
      code generation failed on a parameter of type T }
    procedure TestSemantic_NestedGenericRoutine_Rejected;
    { ...but a type local to the caller is still a legal type argument:
      the body's locals of type T name it after substitution }
    procedure TestSemantic_Instance_CallerLocalTypeAsArgument;
  end;

implementation

{ ------------------------------------------------------------------ }
{ Source constants                                                     }
{ ------------------------------------------------------------------ }

const
  { Generic function declaration only — no usage }
  SrcGenericFuncDecl =
    '''
        program P;
        function Identity<T>(Val: T): T;
        begin
          Result := Val
        end;
        begin
        end.
        ''';

  { Two type params }
  SrcGenericFuncTwoParams =
    '''
        program P;
        function Swap<A, B>(X: A; Y: B): A;
        begin
          Result := X
        end;
        begin
        end.
        ''';

  { Usage — instantiates Identity<Integer> }
  SrcGenericFuncUsage =
    '''
        program P;
        function Identity<T>(Val: T): T;
        begin
          Result := Val
        end;
        var X: Int32;
        begin
          X := Identity<Int32>(42)
        end.
        ''';

  { Call-site source for parser test only (semantics not needed) }
  SrcGenericFuncCallSite =
    '''
        program P;
        function Identity<T>(Val: T): T;
        begin
          Result := Val
        end;
        var X: Int32;
        begin
          X := Identity<Int32>(42)
        end.
        ''';

{ ------------------------------------------------------------------ }
{ Helpers                                                             }
{ ------------------------------------------------------------------ }

function TGenericFuncTests.ParseSrc(const ASrc: string): TProgram;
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

function TGenericFuncTests.AnalyseSrc(const ASrc: string): TProgram;
var
  SA: TSemanticAnalyser;
begin
  Result := ParseSrc(ASrc);
  SA     := TSemanticAnalyser.Create();
  try
    SA.Analyse(Result);
  finally
    SA.Free();
  end;
end;

{ The instantiated TBox<string>.Probe body, label to first return; '' when
  the body is missing. }
function TGenericFuncTests.ProbeBody(const AAsm: string): string;
var
  P, Q: Int;
begin
  Result := '';
  P := Pos('TBox.1string.3..Probe:', AAsm);
  if P < 0 then Exit;
  Result := Copy(AAsm, P, Length(AAsm) - P);
  Q := Pos(#9'ret', Result);
  if Q >= 0 then
    Result := Copy(Result, 0, Q);
end;

{ A borrowed (const) key takes no ARC in the Probe body; a by-value key is
  retained on entry. }
const
  SrcGenMethodCallForms =
    '''
        program P;
        type
          TBase = class
          public
            static function Conv<T>(const A: T): T;
          end;
          TBox = class(TBase)
          public
            function Id<T>(const A: T): T;
            procedure Show<T>(const A: T);
            static procedure SShow<T>(const A: T);
            procedure Inner();
            static procedure SInner();
          end;
        static function TBase.Conv<T>(const A: T): T;
        begin
          Result := A;
        end;
        function TBox.Id<T>(const A: T): T;
        begin
          Result := A;
        end;
        procedure TBox.Show<T>(const A: T);
        begin
          WriteLn(A);
        end;
        static procedure TBox.SShow<T>(const A: T);
        begin
          WriteLn(A);
        end;
        procedure TBox.Inner();
        begin
          WriteLn(Id<string>('i1') + Conv<string>('i2'));
          Show<string>('i3');
          SShow<string>('i4');
          Self.Show<Int>(5);
        end;
        static procedure TBox.SInner();
        begin
          WriteLn(Conv<string>('s1'));
          SShow<string>('s2');
          TBox.SShow<Int>(3);
        end;
        var B: TBox;
        begin
          B := TBox.Create();
          WriteLn(TBox.Conv<string>('m1') + TBase.Conv<string>('m2'));
          TBox.SShow<string>('m3');
          B.Show<string>('m4');
          B.Inner();
          TBox.SInner();
          WriteLn(TBox.Conv<Int>(41) + 1);
        end.
        ''';

  SrcStaticGenMethodUninferable =
    '''
        program P;
        type
          TBox = class
          public
            static function Make<T>(): T;
          end;
        static function TBox.Make<T>(): T;
        begin
        end;
        begin
          WriteLn(TBox.Make());
        end.
        ''';

  SrcStaticGenMethodNoTypeArgs =
    '''
        program P;
        type
          TBox = class
          public
            static function Conv<T>(const A: T): T;
          end;
        static function TBox.Conv<T>(const A: T): T;
        begin
          Result := A;
        end;
        begin
          WriteLn(TBox.Conv('x'));
        end.
        ''';

  SrcRecordGenMethods =
    '''
        program R;
        type
          TRec = record
            N: Int;
            static function Wrap<T>(const A: T): T;
            function Id<T>(const A: T): T;
          end;
        static function TRec.Wrap<T>(const A: T): T;
        begin
          Result := A;
        end;
        function TRec.Id<T>(const A: T): T;
        begin
          Result := A;
        end;
        var V: TRec;
        begin
          WriteLn(V.Id<string>('r'));
          WriteLn(TRec.Wrap<Int>(41) + 1);
        end.
        ''';

  SrcStaticGenMethodBadArg =
    '''
        program P;
        type
          TBox = class
          public
            static function Conv<T>(const A: T): T;
          end;
        static function TBox.Conv<T>(const A: T): T;
        begin
          Result := A;
        end;
        begin
          WriteLn(TBox.Conv<string>(5));
        end.
        ''';

procedure TGenericFuncTests.AssertProbeARC(const ASrc, ATarget: string;
  ABorrowed: Boolean);
var
  Body: string;
begin
  Body := ProbeBody(GenAsm(ASrc, ATarget));
  AssertTrue(ATarget + ': instantiated Probe body emitted', Body <> '');
  if ABorrowed then
  begin
    AssertTrue(ATarget + ': const type-param string key is borrowed -- no _StringAddRef',
      Pos('_StringAddRef', Body) < 0);
    AssertTrue(ATarget + ': const type-param string key is borrowed -- no _StringRelease',
      Pos('_StringRelease', Body) < 0);
  end
  else
    AssertTrue(ATarget + ': by-value type-param string key still retains',
      Pos('_StringAddRef', Body) >= 0);
end;

{ ------------------------------------------------------------------ }
{ Parser — generic function declarations                               }
{ ------------------------------------------------------------------ }

procedure TGenericFuncTests.TestParse_GenericFunc_HasTypeParams;
var
  Prog: TProgram;
  MD:   TMethodDecl;
begin
  Prog := ParseSrc(SrcGenericFuncDecl);
  try
    AssertEquals('one proc decl', 1, Prog.Block.ProcDecls.Count);
    MD := TMethodDecl(Prog.Block.ProcDecls[0]);
    AssertNotNull('TypeParams not nil', MD.TypeParams);
  finally
    Prog.Free();
  end;
end;

procedure TGenericFuncTests.TestParse_GenericFunc_TypeParamName;
var
  Prog: TProgram;
  MD:   TMethodDecl;
begin
  Prog := ParseSrc(SrcGenericFuncDecl);
  try
    MD := TMethodDecl(Prog.Block.ProcDecls[0]);
    AssertEquals('one type param', 1, MD.TypeParams.Count);
    AssertEquals('param name T', 'T', MD.TypeParams[0]);
  finally
    Prog.Free();
  end;
end;

procedure TGenericFuncTests.TestParse_GenericFunc_TwoTypeParams;
var
  Prog: TProgram;
  MD:   TMethodDecl;
begin
  Prog := ParseSrc(SrcGenericFuncTwoParams);
  try
    MD := TMethodDecl(Prog.Block.ProcDecls[0]);
    AssertNotNull('TypeParams not nil', MD.TypeParams);
    AssertEquals('two type params', 2, MD.TypeParams.Count);
    AssertEquals('first param A', 'A', MD.TypeParams[0]);
    AssertEquals('second param B', 'B', MD.TypeParams[1]);
  finally
    Prog.Free();
  end;
end;

procedure TGenericFuncTests.TestParse_GenericFunc_ParamUsesTypeParam;
var
  Prog: TProgram;
  MD:   TMethodDecl;
  Par:  TMethodParam;
begin
  Prog := ParseSrc(SrcGenericFuncDecl);
  try
    MD  := TMethodDecl(Prog.Block.ProcDecls[0]);
    AssertEquals('one param', 1, MD.Params.Count);
    Par := TMethodParam(MD.Params[0]);
    AssertEquals('param name Val', 'Val', Par.ParamName);
    AssertEquals('param type T', 'T', Par.TypeName);
  finally
    Prog.Free();
  end;
end;

procedure TGenericFuncTests.TestParse_GenericFunc_ReturnUsesTypeParam;
var
  Prog: TProgram;
  MD:   TMethodDecl;
begin
  Prog := ParseSrc(SrcGenericFuncDecl);
  try
    MD := TMethodDecl(Prog.Block.ProcDecls[0]);
    AssertEquals('return type T', 'T', MD.ReturnTypeName);
  finally
    Prog.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ Parser — generic function call sites                                 }
{ ------------------------------------------------------------------ }

procedure TGenericFuncTests.TestParse_GenericFunc_CallSite_IsFuncCallExpr;
var
  Prog:   TProgram;
  Assign: TAssignment;
begin
  Prog := ParseSrc(SrcGenericFuncCallSite);
  try
    AssertEquals('one stmt', 1, Prog.Block.Stmts.Count);
    AssertTrue('assign stmt', Prog.Block.Stmts[0] is TAssignment);
    Assign := TAssignment(Prog.Block.Stmts[0]);
    AssertTrue('rhs is TFuncCallExpr', Assign.Expr is TFuncCallExpr);
  finally
    Prog.Free();
  end;
end;

procedure TGenericFuncTests.TestParse_GenericFunc_CallSite_Name;
var
  Prog:   TProgram;
  Assign: TAssignment;
  FCall:  TFuncCallExpr;
begin
  Prog := ParseSrc(SrcGenericFuncCallSite);
  try
    Assign := TAssignment(Prog.Block.Stmts[0]);
    FCall  := TFuncCallExpr(Assign.Expr);
    AssertEquals('call name', 'Identity<Int32>', FCall.Name);
  finally
    Prog.Free();
  end;
end;

procedure TGenericFuncTests.TestParse_GenericFunc_CallSite_ArgCount;
var
  Prog:   TProgram;
  Assign: TAssignment;
  FCall:  TFuncCallExpr;
begin
  Prog := ParseSrc(SrcGenericFuncCallSite);
  try
    Assign := TAssignment(Prog.Block.Stmts[0]);
    FCall  := TFuncCallExpr(Assign.Expr);
    AssertEquals('one arg', 1, FCall.Args.Count);
  finally
    Prog.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ Semantic — instantiation on use                                      }
{ ------------------------------------------------------------------ }

procedure TGenericFuncTests.TestSemantic_GenericFunc_TemplateNotInstantiatedWithoutUse;
var
  Prog: TProgram;
begin
  { Declaration without use: no instance created }
  Prog := AnalyseSrc(SrcGenericFuncDecl);
  try
    AssertEquals('no instances', 0, Prog.GenericFuncInstances.Count);
  finally
    Prog.Free();
  end;
end;

procedure TGenericFuncTests.TestSemantic_GenericFunc_Usage_CreatesInstance;
var
  Prog: TProgram;
begin
  Prog := AnalyseSrc(SrcGenericFuncUsage);
  try
    AssertEquals('one instance', 1, Prog.GenericFuncInstances.Count);
  finally
    Prog.Free();
  end;
end;

procedure TGenericFuncTests.TestSemantic_GenericFunc_ReturnType_IsInteger;
var
  Prog: TProgram;
  GFI:  TGenericFuncInstance;
begin
  Prog := AnalyseSrc(SrcGenericFuncUsage);
  try
    GFI := TGenericFuncInstance(Prog.GenericFuncInstances[0]);
    AssertNotNull('return type not nil', GFI.MethodDecl.ResolvedReturnType);
    AssertEquals('return type is Integer', Ord(tyInteger),
      Ord(GFI.MethodDecl.ResolvedReturnType.Kind));
  finally
    Prog.Free();
  end;
end;

procedure TGenericFuncTests.TestSemantic_GenericFunc_ParamType_IsInteger;
var
  Prog: TProgram;
  GFI:  TGenericFuncInstance;
  Par:  TMethodParam;
begin
  Prog := AnalyseSrc(SrcGenericFuncUsage);
  try
    GFI := TGenericFuncInstance(Prog.GenericFuncInstances[0]);
    AssertEquals('one param', 1, GFI.MethodDecl.Params.Count);
    Par := TMethodParam(GFI.MethodDecl.Params[0]);
    AssertNotNull('param type not nil', Par.ResolvedType);
    AssertEquals('param type is Integer', Ord(tyInteger), Ord(Par.ResolvedType.Kind));
  finally
    Prog.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ Codegen — mangled names and emission                                 }
{ ------------------------------------------------------------------ }

const
{ ------------------------------------------------------------------------ }
{ 'const' on a type-parameter param must survive monomorphisation.          }
{                                                                            }
{ The generic-instantiation paths hand-build each TMethodParam and copied    }
{ only ParamName/IsVarParam/TypeName, silently dropping IsConstParam.  So    }
{ `const AKey: K` monomorphised to string was treated as a BY-VALUE string   }
{ param and got the callee AddRef(entry)/Release(exit) pair, while a         }
{ concrete `const AKey: string` correctly borrowed.                          }
{                                                                            }
{ For a refcount-0 transient argument (a fresh concat/Format result) that    }
{ pair is AddRef(0->1) then Release(1->0) = FREE, freeing the string out     }
{ from under a caller that still owns it — the macOS/arm64 round-34          }
{ TDictionary key over-release, though the defect is backend-agnostic.       }
{ ------------------------------------------------------------------------ }

const
  SrcGenericConstParam =
    'program P;'#10 +
    'type'#10 +
    '  TBox<K> = record'#10 +
    '    function Probe(const AKey: K): Boolean;'#10 +
    '  end;'#10 +
    'function TBox<K>.Probe(const AKey: K): Boolean;'#10 +
    'begin'#10 +
    '  Result := True;'#10 +
    'end;'#10 +
    'var b: TBox<string>; r: Boolean; s: string;'#10 +
    'begin'#10 +
    '  s := ''x'';'#10 +
    '  r := b.Probe(s);'#10 +
    'end.';

  { Class form of the same shape — generic CLASS instances are recorded in
    TProgram.GenericInstances, which is what the semantic assertion walks. }
  SrcGenericConstParamClass =
    'program P;'#10 +
    'type'#10 +
    '  TBox<K> = class'#10 +
    '    function Probe(const AKey: K): Boolean;'#10 +
    '  end;'#10 +
    'function TBox<K>.Probe(const AKey: K): Boolean;'#10 +
    'begin'#10 +
    '  Result := True;'#10 +
    'end;'#10 +
    'var b: TBox<string>; r: Boolean; s: string;'#10 +
    'begin'#10 +
    '  s := ''x'';'#10 +
    '  b := TBox<string>.Create();'#10 +
    '  r := b.Probe(s);'#10 +
    'end.';

  SrcGenericByValParam =
    'program P;'#10 +
    'type'#10 +
    '  TBox<K> = record'#10 +
    '    function Probe(AKey: K): Boolean;'#10 +
    '  end;'#10 +
    'function TBox<K>.Probe(AKey: K): Boolean;'#10 +
    'begin'#10 +
    '  Result := True;'#10 +
    'end;'#10 +
    'var b: TBox<string>; r: Boolean; s: string;'#10 +
    'begin'#10 +
    '  s := ''x'';'#10 +
    '  r := b.Probe(s);'#10 +
    'end.';

{ The flag itself must reach the instantiated decl — asserted at the AST
  level so a failure points at the semantic pass, not at any one backend. }
procedure TGenericFuncTests.TestSemantic_GenericMethod_ConstParamFlagPreserved;
var
  Prog: TProgram;
  I, J: Int;
  GI: TGenericInstance;
  MD: TMethodDecl;
  Found: Boolean;
begin
  Prog := AnalyseSrc(SrcGenericConstParamClass);
  try
    Found := False;
    for I := 0 to Prog.GenericInstances.Count - 1 do
    begin
      GI := TGenericInstance(Prog.GenericInstances.Items[I]);
      if GI.ClassDef = nil then
        Continue;
      for J := 0 to GI.ClassDef.Methods.Count - 1 do
      begin
        MD := TMethodDecl(GI.ClassDef.Methods.Items[J]);
        if not SameText(MD.Name, 'Probe') then
          Continue;
        if MD.Params.Count < 1 then
          Continue;
        Found := True;
        AssertTrue('const survives monomorphisation of ''const AKey: K''',
          TMethodParam(MD.Params.Items[0]).IsConstParam);
      end;
    end;
    AssertTrue('instantiated TBox<string>.Probe was found', Found);
  finally
    Prog.Free();
  end;
end;

{ A `const` type-param string borrows: no callee-side ARC on the key. }
procedure TGenericFuncTests.TestCodegen_GenericClass_ConstStringParam_NoKeyARC;
begin
  AssertProbeARC(SrcGenericConstParam, TargetX86_64, True);
  AssertProbeARC(SrcGenericConstParam, TargetArm64, True);
end;

{ Control: WITHOUT const the by-value copy still retains/releases, so the
  test above is pinning `const`, not the absence of string-param ARC. }
procedure TGenericFuncTests.TestCodegen_GenericClass_ByValStringParam_HasARC;
begin
  AssertProbeARC(SrcGenericByValParam, TargetX86_64, False);
  AssertProbeARC(SrcGenericByValParam, TargetArm64, False);
end;

procedure TGenericFuncTests.TestSemantic_GenericFunc_SecondCallReusesInstance;
var
  Prog: TProgram;
begin
  Prog := AnalyseSrc(
    'program X; function Twice<T>(a: T): T; begin Result := a + a end; ' +
    'var I: Int; S: string; ' +
    'begin I := Twice<Int>(4); I := Twice<Int>(I); ' +
    'S := Twice<string>(''a''); S := Twice<string>(S) end.');
  try
    AssertEquals('one instance per type argument list', 2,
      Prog.GenericFuncInstances.Count);
  finally
    Prog.Free();
  end;
end;

procedure TGenericFuncTests.TestSemantic_GenericFunc_BodyConstructsGenericOfT;
var
  Prog:    TProgram;
  I:       Int;
  Names:   string;
begin
  Prog := AnalyseSrc(
    '''
        program P;
        type
          TPtrBox<T> = class
            F: ^T;
            N: Int32;
          end;
        function Make<T>(): TPtrBox<T>;
        begin
          Result := TPtrBox<T>.Create()
        end;
        var B: TPtrBox<Int32>;
        begin
          B := Make<Int32>()
        end.
        ''');
  try
    Names := '';
    for I := 0 to Prog.GenericInstances.Count - 1 do
      Names := Names + TGenericInstance(Prog.GenericInstances.Items[I]).TypeName + ' ';
    AssertTrue('TPtrBox<Int32> is instantiated: ' + Names,
      Pos('TPtrBox<Int32>', Names) >= 0);
    AssertTrue('no instance over the bare type parameter: ' + Names,
      Pos('TPtrBox<T>', Names) < 0);
  finally
    Prog.Free();
  end;
end;

procedure TGenericFuncTests.TestSemantic_GenericFunc_BodySizeOfT;
var
  Prog: TProgram;
begin
  Prog := AnalyseSrc(
    '''
        program P;
        function Size<T>(): Int;
        begin
          Result := SizeOf(T)
        end;
        var I: Int;
        begin
          I := Size<Int64>();
          I := Size<Byte>()
        end.
        ''');
  try
    AssertEquals('one instance per type argument', 2,
      Prog.GenericFuncInstances.Count);
  finally
    Prog.Free();
  end;
end;

procedure TGenericFuncTests.TestCodegen_GenericClass_TypeParamCast_Narrows;
const
  Src = '''
        program P;
        type
          TConv<T> = class
            function Conv(X: Int): T;
          end;
        function TConv<T>.Conv(X: Int): T;
        begin
          Result := T(X)
        end;
        var B: Byte;
        begin
          B := TConv<Byte>.Create().Conv(300)
        end.
        ''';
begin
  AssertEquals('T(X) at T = Byte narrows to a byte', '',
    AsmMissing(Src, 'movzbq %al, %rax', 'lsr x0, x0, #56'));
end;

procedure TGenericFuncTests.TestCodegen_GenericFunc_TypeParamCast_Narrows;
const
  Src = '''
        program P;
        function Conv<T>(X: Int): T;
        begin
          Result := T(X)
        end;
        var B: Byte;
        begin
          B := Conv<Byte>(300)
        end.
        ''';
begin
  AssertEquals('T(X) at T = Byte narrows to a byte', '',
    AsmMissing(Src, 'movzbq %al, %rax', 'lsr x0, x0, #56'));
end;

procedure TGenericFuncTests.TestSemantic_GenericMethod_EveryExplicitCallForm;
var
  Prog: TProgram;
begin
  Prog := Analyse(SrcGenMethodCallForms);
  Prog.Free();
end;

procedure TGenericFuncTests.TestSemantic_StaticGenericMethod_InstanceIsStatic;
var
  Prog: TProgram;
  GMI: TGenericMethodInstance;
  I: Int;
  Found: Boolean;
begin
  Prog := Analyse(SrcGenMethodCallForms);
  try
    Found := False;
    for I := 0 to Prog.GenericMethodInstances.Count - 1 do
    begin
      GMI := TGenericMethodInstance(Prog.GenericMethodInstances.Items[I]);
      if SameText(GMI.InstName, 'Conv<string>') then
      begin
        Found := True;
        AssertEquals('inherited static generic instance owner', 'TBase',
          GMI.OwnerType);
        AssertTrue('static survives monomorphisation',
          GMI.MethodDecl.IsStatic);
      end
      else if SameText(GMI.InstName, 'Id<string>') then
        AssertFalse('an instance generic method stays an instance method',
          GMI.MethodDecl.IsStatic);
    end;
    AssertTrue('TBase.Conv<string> was instantiated', Found);
  finally
    Prog.Free();
  end;
end;

procedure TGenericFuncTests.TestSemantic_StaticGenericMethod_ArgTypeChecked;
var
  Msg: string;
begin
  Msg := SemanticError(SrcStaticGenMethodBadArg);
  AssertTrue('a wrong-typed argument is rejected: ' + Msg,
    (Pos('mismatch', Msg) >= 0) or (Pos('No matching', Msg) >= 0));
end;

procedure TGenericFuncTests.TestSemantic_GenericMethod_UninferableTypeArgs_SaysExplicit;
var
  Msg: string;
begin
  Msg := SemanticError(SrcStaticGenMethodUninferable);
  AssertTrue('names the missing type arguments: ' + Msg,
    Pos('give its type arguments explicitly', Msg) >= 0);
end;

procedure TGenericFuncTests.TestSemantic_GenericMethod_OnRecord;
var
  Prog: TProgram;
begin
  Prog := Analyse(SrcRecordGenMethods);
  try
    AssertEquals('both record generic methods instantiated', 2,
      Prog.GenericMethodInstances.Count);
  finally
    Prog.Free();
  end;
end;

const
  { Declarations shared by the inference tests }
  InferDecls = '''
    program P;
    type
      IShape = interface
        function Area: Int;
      end;
      TCircle = class(TObject, IShape)
        function Area: Int;
      end;
      TPlain = class(TObject)
      end;
    function TCircle.Area: Int; begin Result := 3 end;
    function Id<T>(X: T): T; begin Result := X end;
    function Max<T>(A, B: T): T;
    begin if A > B then Result := A else Result := B end;
    function First<T>(const A: array of T): T; begin Result := A[0] end;
    function Pair<K, V>(A: K; B: V): Int; begin Result := 0 end;
    function Make<T>(): T; begin end;
    function AreaOf<T: IShape>(const S: T): Int; begin Result := S.Area() end;
    procedure Show<T>(const X: T); begin end;

    ''';

{ The instance names of AProg's generic functions, comma-separated. }
function InstNames(AProg: TProgram): string;
var
  I: Int;
begin
  Result := '';
  for I := 0 to AProg.GenericFuncInstances.Count - 1 do
  begin
    if Result <> '' then Result := Result + ',';
    Result := Result +
      TGenericFuncInstance(AProg.GenericFuncInstances[I]).InstName;
  end;
end;

procedure TGenericFuncTests.TestSemantic_Infer_FromArg_SameInstanceAsExplicit;
var
  Prog: TProgram;
begin
  Prog := Analyse(InferDecls + '''
    var C: TCircle; N: Int;
    begin
      C := TCircle.Create();
      N := Id(C).Area();
      N := Id<TCircle>(C).Area()
    end.
    ''');
  try
    AssertEquals('one shared instance', 'Id<P.TCircle>', InstNames(Prog));
  finally
    Prog.Free();
  end;
end;

procedure TGenericFuncTests.TestSemantic_Infer_TwoTypeParams;
var
  Prog: TProgram;
begin
  Prog := Analyse(InferDecls + '''
    var C: TCircle; S: string; N: Int;
    begin
      C := TCircle.Create();
      S := 'x';
      N := Pair(C, S)
    end.
    ''');
  try
    AssertEquals('both bound', 'Pair<P.TCircle,string>', InstNames(Prog));
  finally
    Prog.Free();
  end;
end;

procedure TGenericFuncTests.TestSemantic_Infer_StatementCall;
var
  Prog: TProgram;
begin
  Prog := Analyse(InferDecls + '''
    var C: TCircle;
    begin
      C := TCircle.Create();
      Show(C)
    end.
    ''');
  try
    AssertEquals('statement call inferred', 'Show<P.TCircle>', InstNames(Prog));
  finally
    Prog.Free();
  end;
end;

procedure TGenericFuncTests.TestSemantic_Infer_FromArrayElement;
var
  Prog: TProgram;
begin
  Prog := Analyse(InferDecls + '''
    var Names: array of string; S: string;
    begin
      SetLength(Names, 1);
      S := First(Names)
    end.
    ''');
  try
    AssertEquals('element type', 'First<string>', InstNames(Prog));
  finally
    Prog.Free();
  end;
end;

procedure TGenericFuncTests.TestSemantic_Infer_LiteralYieldsToVariable;
var
  Prog: TProgram;
begin
  { Int32, not Int: an unhinted literal is Int (64-bit), so an Int variable
    would agree with the literal and prove nothing.  -1 and 3 + 4 are
    expressions built only from literals and yield the same way. }
  Prog := Analyse(InferDecls + '''
    var W, M: Int32;
    begin
      W := 7;
      M := Max(1, W);
      M := Max(-1, W);
      M := Max(W, 3 + 4);
      M := Max<Int32>(W, W)
    end.
    ''');
  try
    AssertEquals('every call is the Int32 instance', 1,
      Prog.GenericFuncInstances.Count);
  finally
    Prog.Free();
  end;
end;

procedure TGenericFuncTests.TestSemantic_Infer_ConflictingArgs_Error;
var
  Msg: string;
begin
  Msg := SemanticError(InferDecls + '''
    var C: TCircle; N: Int64; R: Int64;
    begin
      R := Max(N, C)
    end.
    ''');
  AssertTrue('names both types: ' + Msg,
    Pos('Conflicting types for type argument ''T'' of generic function ' +
      '''Max'': ''Int64'' (argument 1) and ''TCircle'' (argument 2)', Msg) >= 0);
end;

procedure TGenericFuncTests.TestSemantic_Infer_ResultOnlyTypeParam_Error;
var
  Msg: string;
begin
  Msg := SemanticError(InferDecls + '''
    var N: Int;
    begin
      N := Make()
    end.
    ''');
  AssertTrue('cannot infer: ' + Msg,
    Pos('Cannot infer type argument ''T'' of generic function ''Make''', Msg) >= 0);
  AssertTrue('says how to fix it: ' + Msg,
    Pos('give its type arguments explicitly, as Make<...>(...)', Msg) >= 0);
end;

procedure TGenericFuncTests.TestSemantic_Infer_NilArg_Error;
var
  Msg: string;
begin
  Msg := SemanticError(InferDecls + '''
    var C: TCircle;
    begin
      C := Id(nil)
    end.
    ''');
  AssertTrue('nil binds nothing: ' + Msg,
    Pos('Cannot infer type argument ''T'' of generic function ''Id''', Msg) >= 0);
end;

procedure TGenericFuncTests.TestSemantic_Infer_ConstraintChecked;
var
  Msg: string;
begin
  Msg := SemanticError(InferDecls + '''
    var Pl: TPlain; N: Int;
    begin
      Pl := TPlain.Create();
      N := AreaOf(Pl)
    end.
    ''');
  AssertTrue('constraint applies: ' + Msg,
    Pos('''TPlain'' does not implement ''IShape''', Msg) >= 0);
end;

procedure TGenericFuncTests.TestSemantic_Infer_NonGenericSameNameWins;
var
  Prog: TProgram;
begin
  Prog := Analyse('''
    program P;
    function F(X: Int): Int; begin Result := 1 end;
    function F<T>(X: T): Int; begin Result := 2 end;
    var N: Int;
    begin
      N := F(5)
    end.
    ''');
  try
    AssertEquals('no generic instance made', 0, Prog.GenericFuncInstances.Count);
  finally
    Prog.Free();
  end;
end;

procedure TGenericFuncTests.TestSemantic_Infer_StaticGenericMethod;
var
  Prog: TProgram;
begin
  Prog := Analyse(SrcStaticGenMethodNoTypeArgs);
  try
    AssertEquals('one instance', 1, Prog.GenericMethodInstances.Count);
    AssertEquals('inferred from the argument', 'Conv<string>',
      TGenericMethodInstance(Prog.GenericMethodInstances[0]).InstName);
  finally
    Prog.Free();
  end;
end;

procedure TGenericFuncTests.TestSemantic_Instance_CallerLocalNotVisible;
var
  Msg: string;
begin
  Msg := SemanticError('''
    program P;
    procedure Show<T>(X: T); begin WriteLn(Hidden) end;
    procedure Caller();
    var Hidden: Int;
    begin
      Hidden := 1;
      Show<Int>(2)
    end;
    begin
      Caller()
    end.
    ''');
  AssertTrue('the caller''s local is not in scope: ' + Msg,
    Pos('Hidden', Msg) >= 0);
end;

procedure TGenericFuncTests.TestSemantic_Instance_CallerStaticMemberNotVisible;
var
  Msg: string;
begin
  Msg := SemanticError('''
    program P;
    type
      TFoo = class
      public
        static procedure Helper();
        static procedure Go();
      end;
    procedure Apply<T>(X: T); begin Helper() end;
    static procedure TFoo.Helper(); begin end;
    static procedure TFoo.Go(); begin Apply<Int>(1) end;
    begin
      TFoo.Go()
    end.
    ''');
  AssertTrue('the caller''s static member is not in scope: ' + Msg,
    Pos('Helper', Msg) >= 0);
end;

procedure TGenericFuncTests.TestSemantic_Instance_CallerLoopDoesNotAllowBreak;
var
  Msg: string;
begin
  Msg := SemanticError('''
    program P;
    procedure Stop<T>(X: T); begin Break end;
    var I: Int;
    begin
      for I := 0 to 2 do
        Stop<Int>(I)
    end.
    ''');
  AssertTrue('the caller''s loop does not enclose the body: ' + Msg,
    Pos('''break'' is not inside a loop', Msg) >= 0);
end;

procedure TGenericFuncTests.TestSemantic_Instance_CallerLocalTypeAsArgument;
var
  Prog: TProgram;
begin
  Prog := Analyse('''
    program P;
    function Id<T>(X: T): T;
    var V: T;
    begin
      V := X;
      Result := V
    end;
    procedure Caller();
    type
      TLoc = record
        A: Int;
      end;
    var R: TLoc;
    begin
      R.A := 5;
      R := Id<TLoc>(R)
    end;
    begin
      Caller()
    end.
    ''');
  try
    AssertEquals('one generic instance made', 1, Prog.GenericFuncInstances.Count);
  finally
    Prog.Free();
  end;
end;

procedure TGenericFuncTests.TestSemantic_NestedGenericRoutine_Rejected;
var
  Msg: string;
begin
  Msg := SemanticError('''
    program P;
    procedure Outer();
      procedure Inner<T>(X: T); begin WriteLn(X) end;
    begin
      Inner<Int>(1)
    end;
    begin
      Outer()
    end.
    ''');
  AssertTrue('inside a routine: ' + Msg,
    Pos('A generic routine declared inside a routine is not supported: ' +
      'declare ''Inner'' at program or unit level', Msg) >= 0);
  Msg := SemanticError('''
    program P;
    type
      TFoo = class
      public
        procedure Run();
      end;
    procedure TFoo.Run();
      procedure Inner<T>(X: T); begin WriteLn(X) end;
    begin
      Inner<Int>(1)
    end;
    begin
      TFoo.Create().Run()
    end.
    ''');
  AssertTrue('inside a method: ' + Msg,
    Pos('A generic routine declared inside a routine', Msg) >= 0);
end;

initialization
  RegisterTest(TGenericFuncTests);
end.
