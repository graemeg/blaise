{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.stringops;

{ E2E tests for string operations, Int64 formatting, and string subscripting. }

interface

uses
  blaise.testing, cp.test.e2e.base;

type
  [Threaded]
  TE2EStringOpsTests = class(TE2ETestCase)
  protected
    procedure SetUp; override;
  published
    { S[N] := B through every string l-value: array elements, record, object,
      chained and var-param fields, Self fields (bare and qualified), a
      field-backed property and a static variable -- each copy-on-write, so
      a string shared with another variable keeps its own bytes }
    procedure TestRun_ByteWriteIntoStringFieldsAndElements;
    { BUG-20261217-const-string-byte-addr: @S[I] on a const string
      parameter (direct, from a nested routine, from a closure that captured
      the argument) and on a field of a const record parameter leaves the
      caller's reference count alone; it released a reference the parameter
      never owned ("_StringRelease corrupted header").  A by-value parameter
      and a variable are still made unique: a write through the pointer
      leaves the string's other holder alone. }
    procedure TestRun_ConstParamByteAddr_KeepsCallerReference;
    { S[N] := B on a string a nested routine or a closure captures, and on a
      var parameter a nested routine captures -- copy-on-write, so the copy
      taken before the write keeps its bytes (arm64 refused the captured
      forms: "address of variable 'S'") }
    procedure TestRun_ByteWriteIntoCapturedString;
    { @S[N] points at one byte of the string, made unique first: a literal-backed
      local, a shared string (the other holder keeps its value), an object field,
      a record field, a var parameter and a captured variable.  Neither backend
      lowered it ("address-of on this expression" / "unsupported TAddrOfExpr
      form"), and the semantic pass typed it ^Integer. }
    procedure TestRun_AddrOfStringByte_CopyOnWrite;
    { GH #280: the string a built-in returns has one owner once stored.  The
      float conversions and the platform functions (ParamStr, ReadFile,
      GetCurrentDir, GetEnvironmentVariable, ListDir, ...) handed back a
      reference of their own that nothing released, so each call leaked. }
    procedure TestRun_StringBuiltinResults_HaveOneOwner;
    { CurrentExceptionMessage had a symbol and a lowering but no type: every
      use was "Cannot find declaration for function" }
    { BUG-20261223-arm64-ord-of-string: Ord of a string is the code of its
      first character, 0 when empty, whatever the string expression; arm64
      gave the string's address unless it was a literal.  A string made for
      the call is released, as UpCase's is: both leaked it. }
    procedure TestRun_OrdOfString_FirstCharacter;
    { BUG-20261223-ord-char-constant: Ord('a') is a constant: in const
      declarations, set ranges, array bounds and case labels }
    procedure TestRun_OrdOfCharacter_IsConstant;
    { BUG-20261224-negated-constant: a minus sign before a named constant, a
      call or brackets, in constants of a program, a routine and a type;
      only a literal could follow it }
    procedure TestRun_NegatedConstantExpressions;
    { BUG-20261224-array-constant-expressions: an element of an array
      constant is any constant expression, with operator precedence; only a
      literal, a name and a chain of bit operators, folded from left to
      right, were read.  -not N is a constant too }
    procedure TestRun_ArrayConstantElementExpressions;
    { BUG-20261224-constant-value-kinds: a typed constant holds what a
      variable of its type would, cut to its width; and an integer part of a
      real constant expression is computed as an integer }
    procedure TestRun_TypedConstantsFitTheirType;
    { BUG-20261224-unsigned-constant-operators: not and minus of an unsigned
      constant, and arithmetic on a literal above High(Int64), give in a
      constant what they give at run time, in value and in type }
    procedure TestRun_UnsignedConstantOperators;
    { BUG-20261224-sar-constant: sar in a constant keeps the sign, as at run
      time; it folded as shr after a name and did not parse after a
      literal }
    procedure TestRun_SarInConstants;
    procedure TestRun_CurrentExceptionMessage;
    procedure TestRun_StringBuiltins_Combined;
    procedure TestRun_StringOps_Length;
    procedure TestRun_StringOps_Pos;
    procedure TestRun_StringOps_Copy;
    procedure TestRun_StringOps_UpperCase;
    procedure TestRun_StringOps_SameText;
    procedure TestRun_StringOps_IntToStr;
    procedure TestRun_StringOps_StrToInt;
    procedure TestRun_StringOps_StrToInt_Hex;
    procedure TestRun_StringOps_Copy_MaxIntCount;
    procedure TestRun_Int64_PositiveAboveInt32_FormatsCorrectly;
    procedure TestRun_StringOps_Format_IntArg;
    procedure TestRun_StringOps_Format_StrArg;
    procedure TestRun_StringOps_Format_MixedArgs;
    procedure TestRun_StringOps_Format_FloatDefault;
    procedure TestRun_StringOps_Format_FloatPrecision;
    procedure TestRun_StringOps_Format_FloatWidth;
    procedure TestRun_StringOps_Format_FloatExp;
    procedure TestRun_StringOps_Format_FloatGeneral;
    { %x and %X: upper-case hex, two's complement for a negative argument,
      the precision as the least number of digits and the width
      space-padded, as FPC's Format }
    procedure TestRun_StringOps_Format_Hex;
    procedure TestRun_StringOps_Format_PrecisionOnIntegersAndStrings;
    { A conversion letter in upper case (%D, %S, %U) is the same conversion,
      and consumes its argument }
    procedure TestRun_StringOps_Format_UpperCaseConversions;
    procedure TestRun_StringOps_Format_FloatMixedWithIntStr;
    procedure TestRun_StringSubscript_ReadByte;
    procedure TestRun_StringSubscript_Write;
    { A named one-character string constant stored into a string or PChar
      element writes its character: it wrote the low byte of the constant's
      string pointer.  Chr(N) and a literal alongside, for contrast. }
    procedure TestRun_ByteElementWrite_NamedCharConst;
    procedure TestRun_StringSubscript_WriteCOW;
    { S := S + X appended in place keeps every holder's value: a copy taken
      before the append, a literal, S + S, an empty tail, Result, a var
      argument and a nested routine that change S while X is evaluated, a
      closure's capture and a global }
    procedure TestRun_SelfAppend_KeepsEveryHoldersValue;
    { for-in over a string iterates the value the string had when the loop
      began, by byte and by code point, while the body appends to it or
      replaces it: it read the variable afresh every pass, so appending in
      the body never ended }
    procedure TestRun_ForInString_IteratesItsStartingValue;
    procedure TestRun_StringSubscript_WriteVarParam;
    { BUG-20260726-arm64-field-characcess-dropped — a subscript on a STRING
      FIELD is folded into the field access (IsCharAccess), not a
      TStringSubscriptExpr, and arm64 had no arm for it: the read yielded the
      data pointer and dropped the subscript. }
    procedure TestRun_StringFieldSubscript_Read;
    procedure TestRun_StringConcat_TwoStrings;
    procedure TestRun_StringConcat_WithInt;
    procedure TestRun_StringDelete_Modifies;
    { Delete() on a non-local string receiver — class field, field-array
      element, implicit-Self field, var-param.  The native store-back was
      guarded by a bare `is TIdentExpr`, so every field receiver dropped the
      result: the field was left unchanged and the new string leaked
      (BUG-20260723-native-delete-string-field-noop). }
    procedure TestRun_StringDelete_FieldReceivers;
    procedure TestRun_StringSetLength_Truncates;
    { Relational order operators on strings (< > <= >=): QBE used to abort
      (selcmp k != Kw) and native silently compared pointers; both now route
      through _StringCompare. }
    procedure TestRun_StringRelational_Order;
    procedure TestRun_Int64_ArithmeticOverInt32;
    procedure TestRun_Int64_Comparison;
    procedure TestRun_Int64_ForLoop;
    procedure TestRun_StringLiteral_HighByteSurvives;
    { a PChar that does not point into a Blaise string (no length header in
      front of it) writes exactly up to its NUL, to stdout and stderr: arm64
      wrote nothing and x86-64 wrote on past the NUL through whatever memory
      followed (a getenv result printed the whole environment) }
    procedure TestRun_WritePChar_StopsAtNul;
  end;

implementation

procedure TE2EStringOpsTests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test-e2e-stringops');
end;

const
  LE = #10;

  SrcStringLength =
    '''
        program P;
        var s: string;
        var n: Int;
        begin
          s := 'hello';
          n := Length(s);
          WriteLn(n)
        end.
        ''';

  SrcStringPos =
    '''
        program P;
        var s, sub: string;
        var n: Int;
        begin
          s   := 'hello world';
          sub := 'world';
          n   := Pos(sub, s);
          WriteLn(n)
        end.
        ''';

  SrcStringCopy =
    '''
        program P;
        var s, t: string;
        begin
          s := 'hello';
          t := Copy(s, 1, 3);
          WriteLn(t)
        end.
        ''';

  SrcStringUpperCase =
    '''
        program P;
        var s, t: string;
        begin
          s := 'hello';
          t := UpperCase(s);
          WriteLn(t)
        end.
        ''';

  SrcStringSameText =
    '''
        program P;
        var s, t: string;
        var b: Boolean;
        begin
          s := 'Hello';
          t := 'hello';
          b := SameText(s, t);
          WriteLn(b)
        end.
        ''';

  SrcStringIntToStr =
    '''
        program P;
        var n: Int;
        var s: string;
        begin
          n := 42;
          s := IntToStr(n);
          WriteLn(s)
        end.
        ''';

  SrcStringStrToInt =
    '''
        program P;
        var s: string;
        var n: Int;
        begin
          s := '123';
          n := StrToInt(s);
          WriteLn(n)
        end.
        ''';

  SrcStringStrToIntHex =
    '''
        program P;
        var n: Int;
        begin
          n := StrToInt('$FF');
          WriteLn(n)
        end.
        ''';

  SrcStringCopyMaxIntCount =
    '''
        program P;
        var s: string;
        begin
          s := Copy('^Integer', 1, MaxInt);
          WriteLn(s)
        end.
        ''';

  SrcInt64PositiveAboveInt32 =
    '''
        program P;
        var v: Int64;
        begin
          v := 1000000000;
          v := v + v + 166136261;
          if v < 0 then WriteLn('neg')
                  else WriteLn('pos');
          WriteLn(IntToStr(v))
        end.
        ''';

  SrcFormatIntArg =
    '''
        program P;
        var n: Int;
        var s: string;
        begin
          n := 42;
          s := Format('val=%d', n);
          WriteLn(s)
        end.
        ''';

  SrcFormatStrArg =
    '''
        program P;
        var t: string;
        var s: string;
        begin
          t := 'world';
          s := Format('hello %s', t);
          WriteLn(s)
        end.
        ''';

  SrcFormatMixedArgs =
    '''
        program P;
        var name: string;
        var age: Int;
        var s: string;
        begin
          name := 'Alice';
          age  := 30;
          s := Format('%s=%d', name, age);
          WriteLn(s)
        end.
        ''';

  { %f with explicit precision }
  SrcFormatFloatPrecision =
    '''
        program P;
        var x: Float64;
        begin
          x := 3.14159;
          WriteLn(Format('v=%.2f', x))
        end.
        ''';

  { %f with no precision → default 2 decimal places (Delphi semantics) }
  SrcFormatFloatDefault =
    '''
        program P;
        var x: Float64;
        begin
          x := 3.5;
          WriteLn(Format('v=%f', x))
        end.
        ''';

  { %f with width + precision, right-justified padding }
  SrcFormatFloatWidth =
    '''
        program P;
        var x: Float64;
        begin
          x := 2.5;
          WriteLn(Format('[%8.2f]', x))
        end.
        ''';

  { %e exponential notation }
  SrcFormatFloatExp =
    '''
        program P;
        var x: Float64;
        begin
          x := 12345.678;
          WriteLn(Format('%.2e', x))
        end.
        ''';

  { %g general notation }
  SrcFormatFloatGeneral =
    '''
        program P;
        var x: Float64;
        begin
          x := 0.0001;
          WriteLn(Format('%g', x))
        end.
        ''';

  { float interleaved with int and string args }
  SrcFormatFloatMixed =
    '''
        program P;
        var x: Float64;
        var n: Int;
        var nm: string;
        begin
          x  := 1.5;
          n  := 7;
          nm := 'ok';
          WriteLn(Format('%s %d %.1f', nm, n, x))
        end.
        ''';

  { %x / %X in every form FPC code uses }
  SrcFormatHex =
    '''
        program P;
        uses SysUtils;
        var V, Z, M, B: Int64;
        var U: UInt64;
        begin
          V := 255;
          Z := 0;
          M := -1;
          B := $123456789ABC;
          U := $FFFFFFFFFFFFFFFF;
          WriteLn(Format('[%x] [%X] [%.2x] [%.8x] [%.16x] [%08X] [%4x] [%-4x] [%x]',
            [V, V, V, V, V, V, V, V, Z]));
          WriteLn(Format('[%x] [%x] [%x]', [U, M, B]))
        end.
        ''';

  { upper-case conversion letters }
  SrcFormatUpperCase =
    '''
        program P;
        uses SysUtils;
        var V, W: Int64;
        begin
          V := 255;
          W := 7;
          WriteLn(Format('[%D] [%S] [%U] [%d]', [V, 'ab', V, W]))
        end.
        ''';

  SrcStringSubscript = '''
    program P;
    var S: string;
    begin
      S := 'ABC';
      WriteLn(S[0]);
      WriteLn(S[1]);
      WriteLn(S[2])
    end.
    ''';

  { Writable string subscript: S[I] := <byte>.  Copy-on-write must replace
    the literal-backed buffer before writing so this does not fault on the
    read-only literal.  Accepts a numeric ordinal, Chr(n), and a single-char
    literal as the RHS. }
  SrcStringSubscriptWrite = '''
    program P;
    var S: string;
    begin
      S := 'AAAAA';
      S[0] := Chr(90);
      S[2] := 67;
      S[4] := 'E';
      WriteLn(S)
    end.
    ''';

  { Copy-on-write correctness: mutating an aliased string must not disturb
    the other reference, and a reused literal must stay pristine. }
  SrcStringSubscriptCOW = '''
    program P;
    var A, B: string;
    begin
      A := 'HELLO';
      B := A;
      A[0] := Chr(74);
      WriteLn(A);
      WriteLn(B);
      B := 'WORLD';
      WriteLn(B)
    end.
    ''';

  { Writable subscript through a var-string parameter. }
  SrcStringSubscriptVarParam = '''
    program P;
    procedure PutByte(var ABuf: string; AOff: Int; AVal: Int);
    begin
      ABuf[AOff] := Chr(AVal)
    end;
    var S: string;
    begin
      S := 'AAAA';
      PutByte(S, 1, 66);
      WriteLn(S)
    end.
    ''';

  SrcStringConcatStr = '''
    program P;
    var A, B, C: string;
    begin
      A := 'foo';
      B := 'bar';
      C := A + B;
      WriteLn(C)
    end.
    ''';

  SrcStringDelete = '''
    program P;
    var S: string;
    begin
      S := 'Hello World';
      Delete(S, 5, 6);
      WriteLn(S)
    end.
    ''';

  SrcStringSetLength = '''
    program P;
    var S: string;
    begin
      S := 'Hello';
      SetLength(S, 3);
      WriteLn(S)
    end.
    ''';

  SrcInt64Arith = '''
    program P;
    var A, B: Int64;
    begin
      A := 3000000000;
      B := A * 2;
      WriteLn(B)
    end.
    ''';

  SrcInt64Compare = '''
    program P;
    var A: Int64;
    begin
      A := 5000000000;
      if A > 4000000000 then WriteLn('big');
      if A < 6000000000 then WriteLn('small')
    end.
    ''';

  SrcInt64ForLoop = '''
    program P;
    var I: Int64; S: Int64;
    begin
      S := 0;
      for I := 1 to 5 do
        S := S + I;
      WriteLn(S)
    end.
    ''';

procedure TE2EStringOpsTests.TestRun_StringOps_Length;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcStringLength, Output, RCode));
  AssertEquals('Length(''hello'') = 5', '5', Trim(Output));
end;

procedure TE2EStringOpsTests.TestRun_StringOps_Pos;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcStringPos, Output, RCode));
  AssertEquals('Pos(''world'', ''hello world'') = 6', '6', Trim(Output));
end;

procedure TE2EStringOpsTests.TestRun_StringOps_Copy;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcStringCopy, Output, RCode));
  AssertEquals('Copy(''hello'', 1, 3) = ''ell''', 'ell', Trim(Output));
end;

procedure TE2EStringOpsTests.TestRun_StringOps_UpperCase;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcStringUpperCase, Output, RCode));
  AssertEquals('UpperCase(''hello'') = ''HELLO''', 'HELLO', Trim(Output));
end;

procedure TE2EStringOpsTests.TestRun_StringOps_SameText;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcStringSameText, Output, RCode));
  AssertEquals('SameText(''Hello'', ''hello'') = True', 'True', Trim(Output));
end;

procedure TE2EStringOpsTests.TestRun_StringOps_IntToStr;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcStringIntToStr, Output, RCode));
  AssertEquals('IntToStr(42) = ''42''', '42', Trim(Output));
end;

procedure TE2EStringOpsTests.TestRun_StringOps_StrToInt;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcStringStrToInt, Output, RCode));
  AssertEquals('StrToInt(''123'') = 123', '123', Trim(Output));
end;

procedure TE2EStringOpsTests.TestRun_StringOps_StrToInt_Hex;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcStringStrToIntHex, Output, RCode));
  AssertEquals('StrToInt(''$FF'') = 255', '255', Trim(Output));
end;

procedure TE2EStringOpsTests.TestRun_StringOps_Copy_MaxIntCount;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcStringCopyMaxIntCount, Output, RCode));
  AssertEquals('Copy(''^Integer'', 1, MaxInt) = ''Integer''', 'Integer', Trim(Output));
end;

procedure TE2EStringOpsTests.TestRun_Int64_PositiveAboveInt32_FormatsCorrectly;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcInt64PositiveAboveInt32, Output, RCode));
  AssertEquals('Int64=2166136261 compares as positive and formats correctly',
    'pos' + LE + '2166136261', Trim(Output));
end;

procedure TE2EStringOpsTests.TestRun_StringOps_Format_IntArg;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcFormatIntArg, Output, RCode));
  AssertEquals('Format int arg', 'val=42', Trim(Output));
end;

procedure TE2EStringOpsTests.TestRun_StringOps_Format_StrArg;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcFormatStrArg, Output, RCode));
  AssertEquals('Format str arg', 'hello world', Trim(Output));
end;

procedure TE2EStringOpsTests.TestRun_StringOps_Format_MixedArgs;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcFormatMixedArgs, Output, RCode));
  AssertEquals('Format mixed args', 'Alice=30', Trim(Output));
end;

procedure TE2EStringOpsTests.TestRun_StringOps_Format_FloatDefault;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { %f with no precision → 2 decimals (Delphi default). }
  AssertRunsOnAll(SrcFormatFloatDefault, 'v=3.50' + LE, 0);
end;

procedure TE2EStringOpsTests.TestRun_StringOps_Format_FloatPrecision;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcFormatFloatPrecision, 'v=3.14' + LE, 0);
end;

procedure TE2EStringOpsTests.TestRun_StringOps_Format_FloatWidth;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { width 8, precision 2 → "    2.50" (right-justified in 8 columns). }
  AssertRunsOnAll(SrcFormatFloatWidth, '[    2.50]' + LE, 0);
end;

procedure TE2EStringOpsTests.TestRun_StringOps_Format_FloatExp;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { 12345.678 in %.2e → 1.23e+04. }
  AssertRunsOnAll(SrcFormatFloatExp, '1.23e+04' + LE, 0);
end;

procedure TE2EStringOpsTests.TestRun_StringOps_Format_FloatGeneral;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { 0.0001 in %g → 0.0001 (shortest round-trippable form). }
  AssertRunsOnAll(SrcFormatFloatGeneral, '0.0001' + LE, 0);
end;

procedure TE2EStringOpsTests.TestRun_StringOps_Format_Hex;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { Expected output is FPC 3.2.2's for the same program. }
  AssertRunsOnAll(SrcFormatHex,
    '[FF] [FF] [FF] [000000FF] [00000000000000FF] [      FF] [  FF] [FF  ] [0]' + LE +
    '[FFFFFFFFFFFFFFFF] [FFFFFFFFFFFFFFFF] [123456789ABC]' + LE, 0);
end;

procedure TE2EStringOpsTests.TestRun_StringOps_Format_PrecisionOnIntegersAndStrings;
const
  { A precision on d and u is the least number of digits, zero-filled after
    any sign; on s, the most characters taken.  Expected output is FPC
    3.2.2's for the same program, and Delphi documents the same. }
  Src = '''
    program P;
    uses SysUtils;
    begin
      WriteLn(Format('[%.3d|%.3d|%.3d|%5.3d|%.2s|%-6.2s|%.0d|%.3u]',
        [7, -7, 12345, 7, 'abcdef', 'xyz', 0, 7]));
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '[007|-007|12345|  007|ab|xy    |0|007]' + LE, 0);
end;

procedure TE2EStringOpsTests.TestRun_StringOps_Format_UpperCaseConversions;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcFormatUpperCase, '[255] [ab] [255] [7]' + LE, 0);
end;

procedure TE2EStringOpsTests.TestRun_StringOps_Format_FloatMixedWithIntStr;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcFormatFloatMixed, 'ok 7 1.5' + LE, 0);
end;

procedure TE2EStringOpsTests.TestRun_StringSubscript_ReadByte;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcStringSubscript, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('65 66 67', '65' + LE + '66' + LE + '67' + LE, Output);
end;

procedure TE2EStringOpsTests.TestRun_ByteElementWrite_NamedCharConst;
const
  Src = '''
    program Q;
    const C = 'x'; D = 'Q';
    var S: string; P: PChar;
    procedure Loc(var V: string);
    begin
      V[2] := D
    end;
    begin
      S := 'abcd';
      S[0] := C;
      S[1] := Chr(89);
      Loc(S);
      P := PChar(S);
      P[3] := C;
      WriteLn(S)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, 'xYQx' + LineEnding, 0);
end;

procedure TE2EStringOpsTests.TestRun_StringSubscript_Write;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { Both backends: writing into a literal-backed string must copy-on-write
    rather than fault on read-only memory. }
  AssertRunsOnAll(SrcStringSubscriptWrite, 'ZACAE' + LE, 0);
end;

procedure TE2EStringOpsTests.TestRun_StringSubscript_WriteCOW;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcStringSubscriptCOW, 'JELLO' + LE + 'HELLO' + LE + 'WORLD' + LE, 0);
end;

const
  SrcSelfAppend = '''
    program P;
    type
      TProc = reference to procedure;
    var
      G: string;

    function Bumped(var A: string): string;
    begin
      A := 'changed';
      Result := 'r';
    end;

    function Joined(N: Int): string;
    var
      I: Int;
    begin
      Result := '';
      for I := 0 to N - 1 do
        Result := Result + IntToStr(I mod 10);
    end;

    procedure VarArg();
    var
      S: string;
    begin
      S := 'a';
      S := S + Bumped(S);
      WriteLn(S);
    end;

    procedure Nested();
    var
      S: string;
      function Bump(): string;
      begin
        S := 'zz';
        Result := '!';
      end;
    begin
      S := 'a';
      S := S + Bump();
      WriteLn(S);
    end;

    procedure Captured();
    var
      S: string;
      Show: TProc;
    begin
      S := 'c';
      Show := procedure begin WriteLn(S) end;
      S := S + 'd';
      Show();
    end;

    procedure Main();
    var
      S, T: string;
      I: Int;
    begin
      S := '';
      for I := 0 to 99999 do
        S := S + 'x';
      WriteLn(Length(S));
      T := S;
      S := S + 'y';
      WriteLn(Length(T), ' ', Length(S), ' ', T[Length(T) - 1], ' ', S[Length(S) - 1]);
      S := 'lit';
      S := S + '!';
      WriteLn(S);
      S := S + S;
      WriteLn(S);
      S := S + '';
      WriteLn(S);
      WriteLn(Length(Joined(1000)), ' ', Copy(Joined(12), 8, 4));
      VarArg();
      Nested();
      Captured();
      G := 'g';
      G := G + 'h';
      WriteLn(G);
    end;

    begin
      Main();
    end.
    ''';

const
  SrcForInSnapshot = '''
    program P;
    var
      G: string;

    procedure Bytes();
    var
      S: string;
      B: Byte;
      N: Int;
    begin
      S := Copy('ab', 0, 2);
      N := 0;
      for B in S do
      begin
        S := S + 'c';
        N := N + 1;
      end;
      WriteLn(S, ' ', N);
    end;

    procedure Replaced();
    var
      S, Seen: string;
      B: Byte;
    begin
      S := Copy('xyz', 0, 3);
      Seen := '';
      for B in S do
      begin
        S := IntToStr(B);
        Seen := Seen + Chr(B);
      end;
      WriteLn(Seen, ' ', S);
    end;

    procedure CodePoints();
    var
      S: string;
      C: Int32;
      N: Int;
    begin
      S := Copy('h' + #$C3#$A9, 0, 3);
      N := 0;
      for C in S do
      begin
        S := S + 'q';
        N := N + 1;
      end;
      WriteLn(N, ' ', Length(S));
    end;

    function FirstDigit(): Int;
    var
      S: string;
      B: Byte;
    begin
      Result := -1;
      S := Copy('ab7c', 0, 4);
      for B in S do
      begin
        S := '';
        if (B >= 48) and (B <= 57) then
          Exit(B - 48);
      end;
    end;

    procedure Main();
    var
      B: Byte;
      N: Int;
    begin
      Bytes();
      Replaced();
      CodePoints();
      WriteLn(FirstDigit());
      G := Copy('gh', 0, 2);
      N := 0;
      for B in G do
      begin
        G := G + 'i';
        N := N + 1;
      end;
      WriteLn(G, ' ', N);
    end;

    begin
      Main();
    end.
    ''';

procedure TE2EStringOpsTests.TestRun_ForInString_IteratesItsStartingValue;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcForInSnapshot,
    'abcc 2' + LE + 'xyz 122' + LE + '2 5' + LE + '7' + LE + 'ghii 2' + LE, 0);
end;

procedure TE2EStringOpsTests.TestRun_SelfAppend_KeepsEveryHoldersValue;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcSelfAppend,
    '100000' + LE + '100000 100001 120 121' + LE + 'lit!' + LE +
    'lit!lit!' + LE + 'lit!lit!' + LE + '1000 8901' + LE + 'ar' + LE +
    'a!' + LE + 'cd' + LE + 'gh' + LE, 0);
end;

procedure TE2EStringOpsTests.TestRun_StringSubscript_WriteVarParam;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcStringSubscriptVarParam, 'ABAA' + LE, 0);
end;

const
  { Every base form the IsCharAccess arm has to reach: a class field via a
    variable, via a two-level chain, through implicit Self, and a record field
    of a var parameter.  Tag/N sit before the string so a dropped subscript
    cannot coincidentally land on it. }
  SrcStringFieldSubscript = '''
    program P;
    type
      TRec = record
        N: Int;
        S: string;
      end;
      TBox = class
        Tag: Int;
        Data: string;
        constructor Create;
        function First: Int;
      end;
      TOuter = class
        Pad: Int;
        Box: TBox;
        constructor Create;
      end;
    constructor TBox.Create;
    begin inherited Create(); Tag := 7; Data := 'ABC' end;
    function TBox.First: Int;
    begin Result := Ord(Data[0]) end;
    constructor TOuter.Create;
    begin inherited Create(); Pad := 9; Box := TBox.Create() end;
    procedure ShowVar(var R: TRec);
    begin WriteLn(Ord(R.S[1])) end;
    var
      O: TOuter;
      R: TRec;
      I: Int;
    begin
      O := TOuter.Create();
      WriteLn(Ord(O.Box.Data[0]));
      I := 2;
      WriteLn(Ord(O.Box.Data[I]));
      WriteLn(O.Box.First());
      R.N := 1;
      R.S := 'XYZ';
      ShowVar(R);
      O := nil
    end.
    ''';

procedure TE2EStringOpsTests.TestRun_StringFieldSubscript_Read;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { 'A', 'C', 'A', 'Y' }
  AssertRunsOnAll(SrcStringFieldSubscript,
    '65' + LE + '67' + LE + '65' + LE + '89' + LE, 0);
end;

procedure TE2EStringOpsTests.TestRun_StringConcat_TwoStrings;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcStringConcatStr, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('foobar', 'foobar' + LE, Output);
end;

procedure TE2EStringOpsTests.TestRun_StringConcat_WithInt;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run',
    CompileAndRun('program P; begin WriteLn(''x='' + IntToStr(7)) end.',
                  Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('x=7', 'x=7' + LE, Output);
end;

procedure TE2EStringOpsTests.TestRun_StringDelete_Modifies;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcStringDelete, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('Hello', 'Hello' + LE, Output);
end;

procedure TE2EStringOpsTests.TestRun_StringDelete_FieldReceivers;
const Src =
  '''
  program P;
  type
    TBox = class
    public
      FS: string;
      FStrs: array[0..1] of string;
      procedure TrimTwo;
    end;
  procedure TBox.TrimTwo;
  begin
    Delete(FS, 0, 2);        { implicit-Self field }
  end;
  procedure DelVar(var S: string);
  begin
    Delete(S, 0, 1);         { var-param }
  end;
  var
    B: TBox;
    V: string;
  begin
    B := TBox.Create();
    B.FS := 'hello';
    Delete(B.FS, 0, 2);      { class field: 'llo' }
    B.FStrs[0] := 'world';
    B.FStrs[1] := 'abcdef';
    Delete(B.FStrs[1], 0, 3);{ field-array element: 'def' }
    B.TrimTwo();             { implicit-Self on B.FS: 'o' }
    V := 'xyz';
    DelVar(V);               { var-param: 'yz' }
    WriteLn(B.FS, ' ', B.FStrs[0], ' ', B.FStrs[1], ' ', V)
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'o world def yz' + LE, 0);
end;

procedure TE2EStringOpsTests.TestRun_StringSetLength_Truncates;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcStringSetLength, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('Hel', 'Hel' + LE, Output);
end;

procedure TE2EStringOpsTests.TestRun_Int64_ArithmeticOverInt32;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcInt64Arith, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('6000000000', '6000000000' + LE, Output);
end;

procedure TE2EStringOpsTests.TestRun_Int64_Comparison;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcInt64Compare, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('big small', 'big' + LE + 'small' + LE, Output);
end;

procedure TE2EStringOpsTests.TestRun_Int64_ForLoop;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcInt64ForLoop, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('15', '15' + LE, Output);
end;

const
  SrcStringRelational = '''
    program Prog;
    procedure Chk(b: Boolean; const nm: string);
    begin if b then WriteLn(nm + ':T') else WriteLn(nm + ':F') end;
    begin
      Chk('abc' < 'abd', 'lt');
      Chk('abd' < 'abc', 'lt2');
      Chk('b' > 'a', 'gt');
      Chk('a' > 'b', 'gt2');
      Chk('abc' <= 'abc', 'le');
      Chk('abc' >= 'abc', 'ge');
      Chk('' < 'a', 'empty')
    end.
    ''';

procedure TE2EStringOpsTests.TestRun_StringRelational_Order;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcStringRelational,
    'lt:T' + LE + 'lt2:F' + LE + 'gt:T' + LE + 'gt2:F' + LE +
    'le:T' + LE + 'ge:T' + LE + 'empty:T' + LE, 0);
end;

procedure TE2EStringOpsTests.TestRun_WritePChar_StopsAtNul;
const
  Src = '''
    program P;
    var B: array[0..7] of Byte; Q, N: PChar; S: string;
    begin
      B[0] := 104; B[1] := 105; B[2] := 0; B[3] := 120; B[4] := 120; B[5] := 0;
      Q := PChar(@B[0]);
      N := nil;
      WriteLn('[', Q, ']');
      Write('[', Q, '|', N, ']');
      WriteLn();
      S := 'str';
      WriteLn('[', PChar(S), ']');
      WriteLn(StdErr, Q)
    end.
    ''';
begin
  { the harness captures stdout and stderr together }
  AssertRunsOnAll(Src, '[hi]' + LineEnding + '[hi|]' + LineEnding +
    '[str]' + LineEnding + 'hi' + LineEnding, 0);
end;

procedure TE2EStringOpsTests.TestRun_StringLiteral_HighByteSurvives;
var
  Src: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { A string literal carrying a byte outside printable ASCII must reach the
    data section intact.  The QBE backend used to render such bytes as the
    four characters '\xNN' -- QBE's data strings have no numeric escape, so
    the literal text was copied through and BOTH the bytes and the length in
    the ARC header were wrong (byte 233 read back as 205).  The native
    backend was always correct, so only the QBE arm regressed; this is an
    AssertRunsOnAll so the two stay pinned together.

    The byte is spliced into the LITERAL with Chr(233) here, at test-build
    time -- writing 'ab' + Chr(233) + 'cd' as program text instead would
    emit two plain ASCII literals and a run-time concat, exercising nothing.
    It has to be inside the quotes to reach the data section. }
  Src :=
    'program P;' + LE +
    'var S: string;' + LE +
    'begin' + LE +
    '  S := ''ab' + Chr(233) + 'cd'';' + LE +
    '  WriteLn(Length(S));' + LE +
    '  WriteLn(Ord(S[2]))' + LE +
    'end.';
  AssertRunsOnAll(Src, '5' + LE + '233' + LE, 0);
end;

procedure TE2EStringOpsTests.TestRun_StringBuiltins_Combined;
const
  {
    The string built-ins, 0-based: Length, Pos, Copy, Upper/LowerCase, SameText,
    IntToStr / StrToInt, Format with an Integer, a string and a Double argument,
    character subscripts compared against a char literal and a #nn literal,
    Delete, SetLength, Low / High, and assignment through a var string
    parameter (retain the new value, release the old one -- leak-checked). }
  Src = '''
    program P;
    procedure Put(var S: string; const A, B: string);
    begin
      S := A + B
    end;
    var S, T, U, X: string; N: Int; D: Float64;
    begin
      S := 'Hello' + ' World';
      WriteLn(Length(S), ' ', Pos('World', S), ' ', Pos('xyz', S), ' ', Copy(S, 6, 5));
      WriteLn(UpperCase(S), ' ', LowerCase(S));
      WriteLn(SameText('ABC', 'abc'), ' ', SameText('abc', 'abd'));
      N := StrToInt('123');
      WriteLn(IntToStr(-42), ' ', N + 1);
      T := 'hi';
      D := 3.5;
      WriteLn(Format('value=%d', 42), ' ', Format('say %s', T), ' ', Format('v=%.1f', D));
      N := Ord(S[0]);
      Write(N);
      if S[0] = 'H' then Write(' H');
      if S[5] = #32 then Write(' space');
      WriteLn();
      T := 'hel' + 'lo';
      Delete(T, 2, 3);
      U := 'hel' + 'lo';
      SetLength(U, 3);
      WriteLn(T, ' ', U, ' ', Low(S), ' ', High(S), ' ', High(X));
      Put(X, 'first', '-call');
      Put(X, 'second', '-call');
      WriteLn(X)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '11 6 -1 World' + LE +
    'HELLO WORLD hello world' + LE +
    'True False' + LE +
    '-42 124' + LE +
    'value=42 say hi v=3.5' + LE +
    '72 H space' + LE +
    'he hel 0 10 -1' + LE +
    'second-call' + LE, 0);
  AssertLeakFreeOnAll(Src, 'second-call');
end;

procedure TE2EStringOpsTests.TestRun_AddrOfStringByte_CopyOnWrite;
const
  Src = '''
    program SB1;
    type
      TObj = class public S: string; end;
      TRec = record S: string; end;
    var G: string;
    procedure ViaVar(var V: string); var P: ^Byte; begin P := @V[1]; P^ := 90; end;
    procedure Run;
    var S, T: string; P: ^Byte; O: TObj; R: TRec; F: reference to procedure;
    begin
      S := 'hello';                 { literal-backed }
      P := @S[0]; P^ := 72;         { 'H' }
      WriteLn(S);
      S := 'ab' + IntToStr(12); T := S;
      P := @S[1]; P^ := 66;         { copy-on-write: T unchanged }
      WriteLn(S, ' ', T, ' ', P^);
      O := TObj.Create(); O.S := 'xyz';
      P := @O.S[2]; P^ := 90; WriteLn(O.S);
      R.S := 'pqr'; P := @R.S[0]; P^ := 80; WriteLn(R.S);
      G := 'glob'; ViaVar(G); WriteLn(G);
      F := procedure begin P := @S[0]; P^ := 97; end;
      F(); WriteLn(S);
      O.Free();
    end;
    begin
      Run();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'Hello' + LineEnding +
    'aB12 ab12 66' + LineEnding +
    'xyZ' + LineEnding +
    'Pqr' + LineEnding +
    'gZob' + LineEnding +
    'aB12' + LineEnding, 0);
end;

procedure TE2EStringOpsTests.TestRun_ByteWriteIntoStringFieldsAndElements;
const
  Src = '''
    program P;
    type
      TR = record S: string; end;
      TObj = class
        S: string;
        R: TR;
        FP: string;
        property P: string read FP write FP;
        static var SV: string;
        procedure Go();
      end;
      TBox = class
        O: TObj;
      end;
    procedure TObj.Go();
    begin
      S[1] := 66;
      Self.S[2] := 67;
      P[0] := 80;
      R.S[0] := 82
    end;
    procedure PR(var X: TR);
    begin
      X.S[1] := 86
    end;
    var
      SA: array[0..1] of string;
      DA: array of string;
      R: TR;
      O: TObj;
      B: TBox;
      Keep: string;
    begin
      SA[1] := 'hello';
      SetLength(DA, 1);
      DA[0] := 'world';
      R.S := 'rec';
      O := TObj.Create();
      O.S := 'obj';
      O.R.S := 'orec';
      O.FP := 'prop';
      B := TBox.Create();
      B.O := O;
      Keep := SA[1];
      SA[1][0] := 72;
      DA[0][0] := 87;
      B.O.S[0] := 79;
      O.R.S[1] := 82;
      O.P[1] := 81;
      TObj.SV := 'stat';
      TObj.SV[0] := 83;
      WriteLn(SA[1], ' ', Keep, ' ', DA[0], ' ', O.S, ' ', O.R.S, ' ', O.FP,
        ' ', TObj.SV);
      O.Go();
      WriteLn(O.S, ' ', O.FP, ' ', O.R.S);
      PR(R);
      WriteLn(R.S)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'Hello hello World Obj oRec pQop Stat' + LE + 'OBC PQop RRec' + LE +
    'rVc' + LE, 0);
end;

procedure TE2EStringOpsTests.TestRun_ByteWriteIntoCapturedString;
const
  Src = '''
    program P;
    procedure ByVar(var V: string);
      procedure Poke;
      begin
        V[1] := 113
      end;
    begin
      Poke()
    end;
    procedure Outer;
    var
      S, T, U: string;
      Cl: reference to procedure;
      procedure Inner;
      begin
        S[0] := 122
      end;
    begin
      S := 'ab';
      T := S;
      Inner();
      U := 'cd';
      Cl := procedure begin U[1] := 119 end;
      Cl();
      WriteLn(S, ' ', T, ' ', U);
      ByVar(T);
      WriteLn(S, ' ', T, ' ', U)
    end;
    begin
      Outer()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'zb ab cw' + LE + 'zb aq cw' + LE, 0);
end;

procedure TE2EStringOpsTests.TestRun_ConstParamByteAddr_KeepsCallerReference;
const
  Src =
    '''
    program P;
    type
      TProc = reference to procedure;
      TR = record S: string; N: Int; end;
      TW = record R: TR; end;

    function RC(const S: string): Int32;
    begin
      Result := PInt32(Pointer(PByte(Pointer(S)) - 12))^;
    end;

    function ConstByte(const S: string): Byte;
    begin
      Result := PByte(@S[1])^;
    end;

    function ValueByte(S: string): Byte;
    begin
      Result := PByte(@S[1])^;
    end;

    function FieldByte(const R: TR): Byte;
    begin
      Result := PByte(@R.S[1])^;
    end;

    function DeepByte(const W: TW): Byte;
    begin
      Result := PByte(@W.R.S[0])^;
    end;

    function NestedByte(const S: string): Byte;
      function Inner: Byte;
      begin
        Result := PByte(@S[0])^;
      end;
    begin
      Result := Inner();
    end;

    procedure Run(AProc: TProc);
    begin
      AProc();
    end;

    procedure Use(const S: string);
    begin
      Run(procedure begin ConstByte(S); end);
    end;

    var
      A, B: string;
      R: TR;
      W: TW;
      Q: PByte;
      K0, K: Int32;
      X: Byte;
    begin
      A := Copy('xyz', 0, 2);
      B := A;
      K0 := RC(A);
      X := ConstByte(A); K := RC(A); WriteLn('const ', X, ' ', K - K0);
      X := ValueByte(A); K := RC(A); WriteLn('value ', X, ' ', K - K0);
      X := NestedByte(A); K := RC(A); WriteLn('nested ', X, ' ', K - K0);
      R.S := A;
      W.R.S := A;
      K0 := RC(A);
      X := FieldByte(R); K := RC(A); WriteLn('field ', X, ' ', K - K0);
      X := DeepByte(W); K := RC(A); WriteLn('deep ', X, ' ', K - K0);
      W.R.S := '';
      R.S := '';
      K0 := RC(A);
      Use(A);
      Use(A);
      K := RC(A);
      WriteLn('closure ', A, ' ', K - K0);
      Q := @A[0];
      Q^ := 65;
      WriteLn(A, ' ', B);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'const 121 0' + LE + 'value 121 0' + LE + 'nested 120 0' + LE +
    'field 121 0' + LE + 'deep 120 0' + LE + 'closure xy 0' + LE +
    'Ay xy' + LE, 0);
end;

procedure TE2EStringOpsTests.TestRun_StringBuiltinResults_HaveOneOwner;
const
  Src = '''
    program P;
    uses SysUtils;
    type
      PInt32 = ^Int32;
    var
      S: string;
      D: Float64;
      F: Float32;
    { the reference count sits 12 bytes before the first character }
    procedure Check(const AName: string);
    begin
      if Pointer(S) = nil then
        WriteLn(AName, ' is empty')
      else if PInt32(Pointer(S) - 12)^ <> 1 then
        WriteLn(AName, ' has count ', PInt32(Pointer(S) - 12)^);
    end;
    begin
      D := 1.5;
      F := 2.5;
      S := DoubleToStr(D); Check('DoubleToStr');
      S := SingleToStr(F); Check('SingleToStr');
      D := 0.0;
      S := DoubleToStr(D); Check('DoubleToStr(0)');
      S := ParamStr(0); Check('ParamStr');
      S := GetCurrentDir(); Check('GetCurrentDir');
      S := GetTempDir(); Check('GetTempDir');
      S := GetEnvVar('PATH'); Check('GetEnvVar');
      S := GetEnvironmentVariable('PATH'); Check('GetEnvironmentVariable');
      S := GetTempFileName(GetTempDir(), 'gh280'); Check('GetTempFileName');
      WriteFile(S, 'some text');
      S := ReadFile(S); Check('ReadFile');
      WriteLn(S);
      S := ListDir(GetTempDir()); Check('ListDir');
      S := IntToStr(7); Check('IntToStr');
      S := S + 'x'; Check('concatenation');
      S := Format('%g', [2.5]); Check('Format');
      WriteLn(S, ' ', F, ' ', DoubleToStr(0.25) + '!');
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'some text' + LE + '2.5 2.5 0.25!' + LE, 0);
end;

procedure TE2EStringOpsTests.TestRun_CurrentExceptionMessage;
const
  Src = '''
    program P;
    uses SysUtils;
    var
      S: string;
    begin
      try
        raise Exception.Create('first ' + IntToStr(1));
      except
        S := CurrentExceptionMessage();
        WriteLn(CurrentExceptionMessage());
      end;
      WriteLn(S);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'first 1' + LE + 'first 1' + LE, 0);
end;

procedure TE2EStringOpsTests.TestRun_OrdOfString_FirstCharacter;
const
  Src = '''
    program P;
    const
      C = 'xyz';
      T: string = 'typed';
      A: array[0..1] of string = ('p', 'q');
    type
      TK = class
        const M = 'mem';
        var FS: string;
        property P: string read FS;
      end;
    var
      S, E: string;
      K: TK;
      B: Byte;
      N: Int;
    function F(): string;
    begin
      Result := 'func' + S;
    end;
    procedure Par(const X: string; Y: string; var Z: string);
    begin
      WriteLn(Ord(X), ' ', Ord(Y), ' ', Ord(Z));
    end;
    begin
      S := 'var';
      K := TK.Create();
      K.FS := 'cls';
      WriteLn(Ord(C), ' ', Ord(T), ' ', Ord(A[1]), ' ', Ord(S), ' ', Ord(E));
      WriteLn(Ord(K.FS), ' ', Ord(K.P), ' ', Ord(TK.M));
      WriteLn(Ord(F()), ' ', Ord(S + 'x'), ' ', Ord(C + S), ' ', Ord(Chr(65)),
        ' ', Ord(Copy(S, 1, 1)), ' ', Ord(S[1]));
      Par('a', 'b', S);
      B := Ord(C);
      WriteLn(B, ' ', UpCase(F()), UpCase(S + 'y'), UpCase(C));
      N := 120;
      case N of
        Ord(C): WriteLn('case');
      end;
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '120 116 113 118 0' + LE +
    '99 99 109' + LE +
    '102 118 120 65 97 97' + LE +
    '97 98 118' + LE +
    '120 FVX' + LE +
    'case' + LE, 0);
  AssertLeakFreeOnAll(Src, 'case');
end;

procedure TE2EStringOpsTests.TestRun_OrdOfCharacter_IsConstant;
const
  Src = '''
    program P;
    const
      A = Ord('a');
      X = 'x';
      D = Ord('z') - A + 1;
      O = Ord(X);
      M = Ord('m' + 'n');
    type
      TR = record
        const K = Ord('k');
      end;
    var
      V: array[A..Ord('c')] of Int;
      W: array[Ord('[') .. Ord(']') + 1, 0..1] of Byte;
      B: Int;
    procedure Loc();
    const
      L = Ord('l');
    begin
      WriteLn(L);
    end;
    begin
      WriteLn(A, ' ', D, ' ', O, ' ', M, ' ', TR.K);
      Loc();
      WriteLn(Low(V), ' ', High(V), ' ', Low(W), ' ', High(W));
      B := 98;
      WriteLn(B in [Ord('a')..Ord('z')], ' ', B in [Ord('A')..Ord('Z'), Ord('_')]);
      case B of
        Ord('a')..Ord('z'): WriteLn('range');
      end;
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '97 26 120 109 107' + LE +
    '108' + LE +
    '97 99 91 94' + LE +
    'True False' + LE +
    'range' + LE, 0);
end;

procedure TE2EStringOpsTests.TestRun_NegatedConstantExpressions;
const
  Src = '''
    program P;
    const
      N = 4;
      F = 2.5;
      A = -N;
      B = -N + 1;
      C = -Ord('a');
      D = -(N + 1) * 2;
      E = -Low(Int8);
      G = -F;
      H = -(-3);
      J = - -N;
      T: Int = -N;
    type
      TR = record
        const K = -SizeOf(Int64);
      end;
    procedure Loc();
    const
      L = -N * N;
    begin
      WriteLn(L);
    end;
    begin
      WriteLn(A, ' ', B, ' ', C, ' ', D, ' ', E);
      WriteLn(G, ' ', H, ' ', J, ' ', T, ' ', TR.K);
      Loc();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '-4 -3 -97 -10 128' + LE +
    '-2.5 3 4 -4 -8' + LE +
    '-16' + LE, 0);
end;

procedure TE2EStringOpsTests.TestRun_SarInConstants;
const
  Src = '''
    program P;
    const
      N = -8;
      A = N sar 1;
      B = -8 sar 2;
      C = 8 sar 1;
      D = -N sar 1;
      E = (N - 1) sar 1 + 1;
      F: Int8 = N sar 3;
      G = N shr 60;
      T: array[0..2] of Int = (-8 sar 1, N sar 2, 9 sar 1);
    type
      TR = record
        const K = N sar 1;
      end;
    var
      X: array[N sar 1..0] of Byte;
      V: Int;
    begin
      V := N;
      WriteLn(A, ' ', B, ' ', C, ' ', D, ' ', E, ' ', F, ' ', G, ' ', TR.K);
      WriteLn(T[0], ' ', T[1], ' ', T[2], ' ', Low(X), ' ', V sar 1 = A);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '-4 -2 4 4 -4 -1 15 -4' + LE +
    '-4 -2 4 -4 True' + LE, 0);
end;

procedure TE2EStringOpsTests.TestRun_UnsignedConstantOperators;
const
  Src = '''
    program P;
    const
      One: UInt64 = 1;
      B: Byte = 200;
      W: UInt16 = 200;
      U: UInt32 = 200;
      Q: UInt64 = 200;
      S: Int8 = 100;
      N = 5;
      NegOne = -One;
      NegSum = -(One + 1);
      NotB = not B;
      NotCast = not Byte(200);
      NotW = not W;
      NotU = not U;
      NotQ = not Q;
      NotS = not S;
      NotN = not N;
      Masked = 1000 and not B;
      NotHigh = not High(UInt64);
      Half = 18446744073709551615 div 2;
      Big = 18446744073709551615;
    var
      I: Int32;
    begin
      I := 5;
      WriteLn(NegOne, ' ', -One, ' ', NegOne = -One, ' ', NegSum, ' ', -(One + 1));
      WriteLn(NotB, ' ', not B, ' ', NotCast, ' ', NotW, ' ', not W);
      WriteLn(NotU, ' ', not U, ' ', NotQ, ' ', not Q);
      WriteLn(NotS, ' ', not S, ' ', NotN, ' ', not N, ' ', Masked, ' ', NotHigh);
      WriteLn(Half, ' ', 18446744073709551615 div 2);
      WriteLn(I < Big div 2, ' ', I < Big mod 10);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '18446744073709551615 18446744073709551615 True 18446744073709551614 18446744073709551614' + LE +
    '55 55 55 65335 65335' + LE +
    '4294967095 4294967095 18446744073709551415 18446744073709551415' + LE +
    '-101 -101 -6 -6 32 0' + LE +
    '9223372036854775807 9223372036854775807' + LE +
    'True False' + LE, 0);
end;

procedure TE2EStringOpsTests.TestRun_TypedConstantsFitTheirType;
const
  Src = '''
    program P;
    type
      TE = (eA, eB, eC);
      TS = set of TE;
      TB = Boolean;
      TR = record
        const K: Byte = 257;
        const F = 2.5;
        const T: TB = True;
      end;
    const
      A: Byte = 300;
      B: Byte = 299 + 1;
      C: Int8 = 200;
      D: UInt16 = -1;
      S: TS = [eA, eB];
      S2: TS = S;
      None: TE = TE(-1);
      None2: TE = None;
      Yes: TB = True;
      No: Boolean = not Yes;
      M = 7 div 2 + 0.5;
      H = 7 div 2 / 2;
      N = TR.F * 2;
      Q = 18446744073709551615 * 1.0;
    begin
      WriteLn(A, ' ', A + 1, ' ', B, ' ', C, ' ', D, ' ', TR.K);
      WriteLn(eB in S2, ' ', eC in S2, ' ', Yes, ' ', No, ' ', TR.T);
      WriteLn(M, ' ', H, ' ', N, ' ', Q > 1.0, ' ', Ord(None), ' ', Ord(None2));
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '44 45 44 -56 65535 1' + LE +
    'True False True False True' + LE +
    '3.5 1.5 5 True -1 -1' + LE, 0);
end;

procedure TE2EStringOpsTests.TestRun_ArrayConstantElementExpressions;
const
  Src = '''
    program P;
    type
      TE = (eA, eB, eC);
      TR = record
        const K = 4;
        const A: array[0..1] of Int = (-K, TR.K + 1);
      end;
      TRef = reference to function: Int;
    const
      N = 2;
      F = 2.5;
      T = True;
      S = 'x';
      A: array[0..5] of Int = (-N, N + 1, not N, N or 1 shl 3, -N * 3, -not N);
      B: array[0..3] of Boolean = (not T, T, True, not False);
      D: array[0..3] of Float64 = (-F, F, -N, F * 2);
      G: array[0..2] of string = (S + 'y', 'S', S);
      H: array[0..1, 0..1] of Int = ((-N, Ord('a')), (3, Ord(eC) + 1));
      Y: array[0..2] of Byte = (not 1, Byte(300), -1 and 255);
      U: array[0..1] of UInt64 = (UInt64(-1), not 0);
      R: array[0..2] of Int = (-TR.K, TR.K shl 1, TR.K);
      X = -not N;
    var
      V: array[0..1] of Int = (-N, N * 5);
      C: TRef;
      I: Int;
    procedure Local();
    const
      M = 3;
      L: array[0..1] of Int = (-M, M + N);
    var
      F2: TRef;
    begin
      F2 := function: Int
        begin
          Result := L[0] * 10 + L[1];
        end;
      WriteLn(L[0], ' ', L[1], ' ', F2());
    end;
    begin
      for I := 0 to High(A) do
        Write(A[I], ' ');
      WriteLn(X, ' ', -not N);
      WriteLn(B[0], ' ', B[1], ' ', B[2], ' ', B[3]);
      WriteLn(D[0], ' ', D[1], ' ', D[2], ' ', D[3]);
      WriteLn(G[0], ' ', G[1], ' ', G[2]);
      WriteLn(H[0, 0], ' ', H[0, 1], ' ', H[1, 0], ' ', H[1, 1]);
      WriteLn(Y[0], ' ', Y[1], ' ', Y[2], ' ', U[0] = U[1], ' ', U[0]);
      WriteLn(TR.A[0], ' ', TR.A[1], ' ', R[0], ' ', R[1], ' ', R[2]);
      WriteLn(V[0], ' ', V[1]);
      Local();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '-2 3 -3 10 -6 3 3 3' + LE +
    'False True True True' + LE +
    '-2.5 2.5 -2 5' + LE +
    'xy S x' + LE +
    '-2 97 3 3' + LE +
    '254 44 255 True 18446744073709551615' + LE +
    '-4 5 -4 8 4' + LE +
    '-2 10' + LE +
    '-3 5 -25' + LE, 0);
end;

initialization
  RegisterTest(TE2EStringOpsTests);

end.
