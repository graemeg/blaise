# frozen_string_literal: true
#
# Blaise — An Object Pascal Compiler
# Copyright (c) 2026 Graeme Geldenhuys
# SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
# Licensed under the Apache License v2.0 with Runtime Library Exception.
# See LICENSE file in the project root for full license terms.
#
# Marks the code the compiler rejects, so a reader scanning a book for an
# example to copy can tell it from code that works.  A listing with the
# role "rejected" ([source,blaise,role=rejected]) is captioned "Rejected by
# Blaise" (unless it has a title of its own) and drawn with a red bar down
# its left edge on a light red background: in HTML by a style sheet, in a
# PDF by the converter below.  The caption carries the meaning on its own,
# so a black-and-white print and a screen reader lose nothing.
#
# pasbuild-docs-check makes sure every example marked
# "// doc-example: rejected" is shown with the role, and no other.

require 'asciidoctor'
require 'asciidoctor/extensions'

module BlaiseDocs
  ROLE = 'rejected'
  CAPTION = 'Rejected by Blaise'
  BAR = 'C0392B'
  BACKGROUND = 'FDF1F0'

  # Gives each rejected listing its caption.
  class RejectedCaption < Asciidoctor::Extensions::TreeProcessor
    def process(document)
      document.find_by(context: :listing) { |b| b.has_role?(ROLE) }.each do |block|
        block.title = CAPTION unless block.title?
      end
      nil
    end
  end

  # The HTML style for a rejected listing.
  class RejectedStyle < Asciidoctor::Extensions::DocinfoProcessor
    use_dsl
    at_location :head

    def process(document)
      return unless document.backend == 'html5'

      <<~HTML
        <style>
        .listingblock.rejected > .title { color: ##{BAR}; }
        .listingblock.rejected > .content { border-left: 4px solid ##{BAR}; }
        .listingblock.rejected > .content > pre,
        .listingblock.rejected > .content > pre .w { background-color: ##{BACKGROUND}; }
        </style>
      HTML
    end
  end
end

Asciidoctor::Extensions.register do
  tree_processor BlaiseDocs::RejectedCaption
  docinfo_processor BlaiseDocs::RejectedStyle
end

# The PDF: the same bar and background, drawn on each page the listing
# spans.  Loaded only when asciidoctor-pdf is (asciidoctor-pdf loads it
# before the -r files).
if defined?(Asciidoctor::PDF::Converter)
  module BlaiseDocs
    module RejectedPdf
      def convert_code(node)
        return super unless node.has_role?(ROLE)

        @blaise_rejected = true
        begin
          super
        ensure
          @blaise_rejected = false
        end
      end

      # The background: Rouge's style passes its own, which this replaces.
      def theme_fill_and_stroke_block(category, extent, opts = {})
        opts = opts.merge(background_color: BACKGROUND) if @blaise_rejected && category == :code
        super(category, extent, opts)
      end

      def theme_fill_and_stroke_bounds(category, opts = {})
        super
        return unless @blaise_rejected && category == :code

        save_graphics_state do
          fill_color BAR
          fill_rectangle [bounds.left, bounds.top], 3, bounds.height
        end
      end

      # Asciidoctor calls convert_listing, an alias made before this module
      # was prepended, so it is sent here too.
      def convert_listing(node)
        convert_code(node)
      end
    end
  end
  Asciidoctor::PDF::Converter.prepend BlaiseDocs::RejectedPdf
end
