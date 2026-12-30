{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit blaise.frontend.opts;

{ Front-end-only command-line state.

  This is the front-end counterpart to TBackendOpts (blaise.codegen.driver).
  TBackendOpts carries the cross-cutting knobs a backend driver actually
  reads (target, debug mode, OPDF, internal-assembler).  TFrontEndOpts
  carries everything the front-end consumes BEFORE or INDEPENDENTLY of any
  resolved driver: input/output paths, search paths, separate-compilation
  flags, and the output-mode policy flags that drive driver SELECTION
  (EmitAsm) and the Backend kind that is the INPUT to selection.

  The split keeps TBackendOpts from becoming a god-object: no driver method
  should ever see SourceFile / SearchPaths / EmitIfaceDir.  It lives in its
  own unit (not blaise.codegen.driver) precisely because that unit is the
  backend-facing abstraction and front-end state is not a backend concern.

  Backend kind is referenced via the driver registry's TBackendKind so the
  front-end and the drivers share one enum. }

interface

uses
  Classes,
  blaise.codegen.driver,   { TBackendKind }
  blaise.codegen.target;   { TTargetDesc }

type
  { Built once by the Blaise.pas flag parser; read by the front-end driver
    body.  Owns its SearchPaths list (freed by the destructor). }
  TFrontEndOpts = class
  public
    SourceFile: string;
    OutputFile: string;
    SearchPaths: TStringList;   { owned }
    Defines: TStringList;       { owned — conditional-compilation symbols from -d }
    EmitIfaceDir: string;
    { --emit-xref FILE: each name use (a member after a dot too) and the declaration it
      resolves to, one tab-separated line each (an IDE's resolver oracle). }
    EmitXrefFile: string;
    { --emit-tokens FILE: the source's tokens from the lexer, one per line
      (an IDE's lexer oracle). }
    EmitTokensFile: string;
    { --emit-deps: what the compilation read, looked for and wrote. }
    EmitDepsFile: string;
    { --print-unit-paths: print the unit search directories, one per line,
      and stop (no --source needed). }
    PrintUnitPaths: Boolean;
    Incremental: Boolean;
    UnitCacheDir: string;
    DumpAST: Boolean;
    { --check: parse and analyse only; no code, no output file. }
    Check: Boolean;
    { --diagnostics=json: errors and warnings as JSON objects, one per line
      on stdout, for IDEs. }
    DiagnosticsJson: Boolean;
    { --no-link: write the units' objects, but no program object or
      executable (a library's build). }
    NoLink: Boolean;
    SkipDepCodegen: Boolean;

    { Output-mode policy + selection input. EmitAsm picks the top driver (see
      PickTopDriver) and governs stdout dispatch; Backend is the requested
      backend kind, consumed by PickTopDriver before any driver exists. }
    EmitAsm: Boolean;
    Backend: TBackendKind;
    { True only when --backend was given explicitly; an explicit flag
      outranks the BLAISE_BACKEND environment variable. }
    BackendExplicit: Boolean;

    constructor Create;
    destructor Destroy; override;
  end;

implementation

constructor TFrontEndOpts.Create;
begin
  Self.SearchPaths := TStringList.Create();
  Self.Defines := TStringList.Create();
end;

destructor TFrontEndOpts.Destroy;
begin
  Self.Defines.Free();
  Self.SearchPaths.Free();
  inherited Destroy();
end;

end.
