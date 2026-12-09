# frozen_string_literal: true
#
# Blaise — An Object Pascal Compiler
# Copyright (c) 2026 Graeme Geldenhuys
# SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
# Licensed under the Apache License v2.0 with Runtime Library Exception.
# See LICENSE file in the project root for full license terms.
#
# A Rouge lexer for Blaise, used by pasbuild-docs to highlight
# [source,blaise] blocks.  Rouge's own Pascal lexer does not know Blaise's
# text blocks ('''), its '->' lambdas, or the keywords Blaise adds and drops.
#
# The reserved words below must include every keyword of the compiler's
# lexer (uLexer.pas, TLexer.MapKeyword); plugins/tests/test-pasbuild-docs.sh
# checks that they do.

require 'set'
require 'rouge'

module Rouge
  module Lexers
    class Blaise < RegexLexer
      title 'Blaise'
      desc 'Blaise, a modern Object Pascal'
      tag 'blaise'
      mimetypes 'text/x-blaise'

      # Reserved by the compiler's lexer (TLexer.MapKeyword).
      RESERVED = Set.new(%w(
        program uses var threadvar begin end asm type record packed class
        procedure function div mod if then else while do for to downto
        repeat until try finally except raise nil unit interface
        implementation virtual override is as and or not exit break continue
        case of array set in shl shr sar xor const out constructor
        destructor inherited initialization finalization
      ))

      # Words that are keywords where they appear (directives, visibility,
      # property specifiers and the like), though the lexer reads them as
      # identifiers.
      CONTEXTUAL = Set.new(%w(
        abstract cdecl default deprecated external forward index inline
        message on operator overload private property protected public
        published read reference reintroduce sealed static strict varargs
        write
      ))

      TYPES = Set.new(%w(
        boolean byte double float32 float64 int int8 int16 int32 int64
        pchar pointer string uint uint8 uint16 uint32 uint64
      ))

      CONSTANTS = Set.new(%w(true false self result))

      state :root do
        rule %r/\s+/, Text
        rule %r(//.*?$), Comment::Single
        rule %r/\{\$.*?\}/m, Comment::Preproc
        # A brace comment ends at the first closing brace, as in Blaise.
        rule %r/\{.*?\}/m, Comment::Multiline
        rule %r/\(\*.*?\*\)/m, Comment::Multiline

        # A text block: ''' then a newline, ended by ''' on a line of its own.
        rule %r/'''(?=[ \t]*\r?\n).*?^[ \t]*'''/m, Str::Heredoc
        rule %r/'(?:[^'\n]|'')*'/, Str::Single
        rule %r/#\$[0-9a-fA-F]+|#\d+/, Str::Char

        rule %r/\$[0-9a-fA-F_]+/, Num::Hex
        rule %r/%[01_]+/, Num::Bin
        rule %r/&[0-7_]+/, Num::Oct
        rule %r/\d[\d_]*\.\d[\d_]*(?:[eE][+-]?\d+)?|\d[\d_]*[eE][+-]?\d+/, Num::Float
        rule %r/\d[\d_]*/, Num::Integer

        rule %r/:=|->|<=|>=|<>|\.\.|[-+*\/=<>@^]/, Operator
        rule %r/[.,:;()\[\]]/, Punctuation

        rule %r/[A-Za-z_][A-Za-z0-9_]*/ do |m|
          word = m[0].downcase
          if word == 'asm'
            token Keyword
            push :asm
          elsif RESERVED.include?(word)
            token Keyword
          elsif TYPES.include?(word)
            token Keyword::Type
          elsif CONSTANTS.include?(word)
            token Keyword::Constant
          elsif CONTEXTUAL.include?(word)
            token Keyword::Reserved
          else
            token Name
          end
        end
      end

      # An asm body is assembly, not Blaise: shown as it is, up to 'end'.
      state :asm do
        rule %r/\bend\b/i, Keyword, :pop!
        rule %r(//.*?$), Comment::Single
        rule %r/[^e\/]+|./m, Text
      end
    end
  end
end
