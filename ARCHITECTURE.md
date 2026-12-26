# Architecture

The reusable verifier and compiler API lives in `src/lib.zig`. Native
and WASM builds instantiate it for their respective targets. Additional
modules provide LSP protocol types, transport compatibility, and diagnostic
conversion; this is not a single build-module graph for every product.

- native verifier: `mm0-zig`
- native compiler and stdio language server: `abc`, `abc lsp`
- WASM verifier, compiler, and language server
- JS packages and embeddable editor under `web/packages/`

Proof semantics and elaboration live in the library. CLI entrypoints mostly
handle I/O and arguments. The language server is the exception: its handler
(`src/bin/compiler/lsp.zig`, with the modules of `src/bin/compiler/lsp/`)
owns application state: documents, joined units, request routing, and
publication. Both native and WASM language servers use that handler.

## High-level shape

There are three closely related subsystems:

1. MMB parsing
2. MMB verification
3. MM0 + Aufbau-script compilation to MMB

The verifier and compiler are intentionally not separate codebases. The
compiler leans on the verifier's data model and on MMB's operational
model so that generated files are checked by the same machinery we
already trust.

## Build products and top-level wiring

`build.zig` defines five application executables, plus the search benchmark.
The default install builds the two native applications; WASM artifacts are
installed by the web build steps.

- `src/bin/verifier/main.zig` → native `mm0-zig`
- `src/bin/compiler/main.zig` → native `abc`
- `src/bin/verifier/wasm.zig` → web verifier wasm
- `src/bin/compiler/wasm.zig` → web compiler wasm
- `src/bin/compiler/lsp_wasm.zig` → web language-server wasm
- `src/bin/strip_wasm.zig` → build tool that takes the debug info out of the
  three web modules

`web-packages` installs the compiler, verifier, LSP, and editor packages under
`zig-out/npm/@aufbau/`. `web-demo` installs the WASM packages alongside demo
assets and a generated example manifest under `zig-out/web-demo/`.
The three WASM executables use an explicit 8 MiB shadow stack.

`src/lib.zig` is the public surface for the reusable module. It exports:

- trusted types such as `Mmb`, `CrossChecker`, and `Verifier`
- `MM0Parser`, which is the compiler's parser, not the trusted one that
  `CrossChecker` uses
- the `Compiler` frontend
- `VerificationSession` and `verifyPair` convenience helpers
- a few grouped frontend helper namespaces used by tests and tools

The native CLIs are thin wrappers:

- `src/bin/verifier/cli.zig` reads an aligned `.mmb` file, reads MM0
  source from stdin, and runs `VerificationSession`
- `src/bin/compiler/cli.zig` reads `.mm0` and `.auf`, joins any
  `import`s (`frontend/imports.zig`), runs the frontend, and writes the
  resulting `.mmb`; `abc join` emits the joined `.mm0` for other verifiers

The WASM entrypoints export C-style functions for allocation and result
retrieval. Compiler/verifier calls return JSON metadata through result
buffers; the LSP entry accepts JSON-RPC messages and returns newline-separated
JSON messages through lsp-kit's own server loop, built for wasm.

## Documentation map

Most project-specific docs now live under `docs/`:

- `docs/proof.md` for the Aufbau proof-script format
- `docs/rewrite_system.md` for rewrite metadata and normalization
- `docs/transparent_defs.md` for transparent def handling
- `docs/view_recover.md` for `@view`, `@recover`, and `@abstract`
- `docs/fresh_binders.md` for `@vars`, `@fresh`, and `@freshen`
- `docs/holes.md` for proof-side holes (`@hole`)
- `docs/proof_search.md` for search tactics and budgets

`docs/design_notes/` contains rationale and historical investigations.
Those notes are supporting evidence, not a substitute for the current maps.

The user-facing manual is an mdbook under `manual/`:

- `manual/src/` holds the chapters; `manual/preprocessor/aufbau-cells.mjs`
  turns fenced `aufbau-*` blocks into live editor web components, inlining
  shared theories from `manual/preludes/`
- `manual/scripts/check-cells.mjs` compiles every live cell with the native
  compiler (a cell holding search placeholders goes through
  `abc search --fill` first) and reports one line per document; CI diffs the
  report against the `manual/cells.expected` baseline. To regenerate it:

  ```bash
  node manual/scripts/check-cells.mjs --abc zig-out/bin/abc \
    > manual/cells.expected
  ```
- CI wiring: `.github/workflows/test.yml` runs the cell check;
  `.github/workflows/web-demo-pages.yml` builds and deploys the book
  once the Test workflow passes on `main`

Subsystem-level architecture notes live next to their code:

- `src/frontend/tactic/ARCHITECTURE.md` for backward and conversion
  search: pipelines, ACUI matching, COW ownership, and regression contracts

The canonical language and binary specifications are maintained upstream:

- [MM0 language specification][mm0-spec]
- [MMB binary specification][mmb-spec]

[mm0-spec]: https://github.com/digama0/mm0/blob/master/mm0.md
[mmb-spec]: https://github.com/digama0/mm0/blob/master/mm0-c/mmb.md

## Directory layout

The shared library is organized into three groups.

### Trusted code: `src/trusted/`

This directory contains code that the verifier depends on to decide
whether an MMB file is valid.

Current trusted files are:

- `args.zig`
- `check.zig`
- `constants.zig`
- `conversion.zig`
- `entry.zig`
- `expressions.zig`
- `headers.zig`
- `heap.zig`
- `hypothesis.zig`
- `mmb.zig`
- `parse.zig`
- `proof.zig`
- `sorts.zig`
- `stack.zig`
- `terms.zig`
- `theorems.zig`
- `uheap.zig`
- `unify_replay.zig`
- `ustack.zig`
- `verifier.zig`

`tests.zig` and `tests/` hold the kernel's unit tests; nothing else
imports them.

This is the auditable core. Changes here need a high bar.

In particular, shared code is still trusted if the verifier imports it.
`unify_replay.zig` is the main example: it is reused by frontend code,
but it remains trusted because verifier behavior depends on it.

### Untrusted frontend code: `src/frontend/`

This directory contains source-facing logic whose bugs should at worst
produce bad diagnostics, failed compilation, or invalid output that the
verifier rejects.

The current frontend is split by concern rather than by one file per
phase.

Compiler API and orchestration:

- `compiler.zig`
- `compiler/pipeline.zig`
- `compiler/context.zig`
- `compiler/theory_state.zig`
- `compiler/diagnostic_sink.zig`
- `compiler/rule_catalog.zig`
- `compiler/lints.zig`
- `diag.zig` and `diag_strings.zig`
- `diag_scratch.zig`
- `debug.zig`

`compiler/context.zig` holds `CompilerContext`, the per-run state the
pipeline, checker and search share. `compiler/theory_state.zig` holds
`TheoryState`, the theory a statement walk has built (parser, environment,
rewrite registry, rule catalog, `@fresh`/`@freshen`/`@view` declarations
and `@vars` pools); the compile walk, the analysis and the search fixture
each own one and pass it to the shared steps and the checker.
`compiler/diagnostic_sink.zig`
collects a run's primary diagnostics and warnings and reports them.
`compiler/rule_catalog.zig` indexes the `.mm0`'s assertions on first
lookup, so a proof citing a name the environment lacks is told whether
the rule is declared later or not at all. `compiler/lints.zig` warns on
unused theorem and definition parameters. `diag_scratch.zig` records
diagnostic details that code deep in normalization or matching captures,
for the checker to attach to the diagnostic it reports.

Compiler data models and theorem-local state:

- `env.zig`
- `expr.zig`
- `rules.zig`
- `surface_expr.zig`
- `checked_ir.zig`
- `compiler/vars.zig`

`surface_expr.zig` provides helpers for the surface `Expr` tree
(`parsed_expr.zig`) that sits between the compiler's parser and the
theorem-local interner. The surface `Expr` includes a `.hole` leaf used by
proof-side holes; helpers here detect holes, recover the source span of the first occurrence, and
lower structural ACUI holes to unit terms when an enclosing combiner is
in scope.

`compiler/vars.zig` tracks sort-scoped `@vars` pools. Those pools feed
proof-math token expansion, `@fresh`, recover-hole seeding, and the
last-resort materialization path for bound hidden-dummy witnesses.

Theorem checking and emission:

- `compiler/check.zig` (facade; submodules under `compiler/check/`)
- `compiler/check/matching.zig`
- `compiler/inference.zig` (facade; submodules under `compiler/inference/`)
- `compiler/normalize.zig`
- `compiler/emit.zig`
- `compiler/metadata.zig`
- `compiler/fresh_select.zig`
- `compiler/alpha_rewrite.zig`
- `compiler/holes.zig`

`compiler/inference/` holds omitted-binder inference: `context.zig` is
the exact unify-replay context, `dispatch.zig` runs the inference ladder,
`strategies.zig` holds its def-aware and view-seeded tiers,
`validation.zig` checks resolved bindings against the rule's dependency
conditions, and `diagnostics.zig` builds inference-failure diagnostics
and notes. `open_terms.zig` (placeholder factories, the search leaf
kinds and partial template instantiation) serves search and the
checker's probes. The search metavariable store that interprets those
leaves is `tactic/meta_store.zig`.

`compiler/alpha_rewrite.zig` repairs `@freshen` alpha capture: it
renames bound variables through `@alpha` rules and transports a ref
along the resulting relation proof.

`compiler/holes.zig` owns proof-side hole elaboration: parsing a
holey assertion via the trusted hole-aware parser entry point,
matching visible structure against rule templates while deferring hole
positions, materializing filled surface lines from selected candidates,
and validating them against the candidate's concrete conclusion (with
sort checks at every hole). Holes never reach the checked IR or the MMB
emitter. For matching, a holey line is interned once (`HoleyLine`), with a
line hole for each hole: a meta wildcard that spends no dependency slot.
Fills and diagnostics work on the written surface.

View, recover, and derived-binding vocabulary (shared by the compiler
pipeline and the standalone inference solver, so it lives at frontend
level next to `view_trace.zig` and `binding_validation.zig`):

- `views.zig`
- `derived_bindings.zig`
- `idents.zig`

Definition-aware matching and normalization support:

- `def_ops.zig`
- `def_ops/types.zig`
- `def_ops/shared_context.zig`
- `def_ops/match_state.zig`
- `def_ops/symbolic_engine.zig`
- `def_ops/symbolic_engine/`
- `def_ops/normalized_match.zig`
- `def_ops/mirror_support.zig`
- `def_ops/tests/`
- `head_class.zig`
- `inference_solver.zig`
- `acui_bag.zig`
- `acui_support.zig`
- `rewrite_registry.zig`
- `relation_frame.zig`
- `normalized_compare.zig`
- `normalizer.zig`
- `normalizer/`

Parsing, output, and debug helpers:

- `parse.zig`, `math_reader.zig` and `parsed_expr.zig`
- `parse_recovery.zig`
- `parse_agreement.zig`
- `proof_script.zig`
- `compiler/mmb_writer.zig`
- `view_trace.zig`
- `containers.zig`, `text_util.zig`, `arena_allocator.zig` and
  `reclaiming_allocator.zig`

`containers.zig` clones hash maps; `text_util.zig` truncates text without
splitting a UTF-8 character. `arena_allocator.zig` is the single-threaded
arena every frontend arena uses; Zig 0.17's `std.heap.ArenaAllocator` pays
for atomics on each allocation, which the compiler, on one thread, does not
need. It can also rewind to a mark, forgetting what was allocated since, for
allocations that die in stack order. `src/trusted` keeps the std arena.
`reclaiming_allocator.zig` backs one search call (`tactic/source.zig`):
power-of-two size classes with free lists over that arena, so a long search
reuses what it frees, and `deinit` releases whatever is still live. A free
must name the allocator, length and alignment the block was allocated with;
safe builds check this.

`parse.zig` is the compiler's MM0 parser (see "Two MM0 parsers").
`parse_recovery.zig` is its facade for the rest of the frontend: it
re-exports the core statement types, collects annotations,
carries diagnostic span/name overrides, and adds the wrapper-level
parse errors (fillers, local defs) that the diagnostic catalog is
checked to cover at compile time.

Editor indexing and source rendering:

- `lsp/index.zig` and `lsp/builder.zig` build navigation snapshots;
  `lsp/builder_names.zig` indexes the names outside math strings
  (signature sorts and dependencies, annotation arguments), and
  `lsp/builder_body.zig` one proof block's body, on demand
- `lsp/references.zig` finds the uses of a declaration;
  `lsp/rename.zig` provides rename and document highlights over them
- `lsp/completion.zig` provides completion logic
- `pretty_print.zig` renders expressions using MM0 notation
- `interner_view.zig` adapts theorem DAGs to the shared printer
- `statement_sink.zig` captures statements before compilation arenas die
- `unpack.zig` expands inline applications into source proof lines
- `search_driver.zig` runs every search placeholder of a unit in checking
  order for `abc search`, putting each find in place for the ones after it;
  one walk of the analysis (`Analyze.visitBlocks`) gives every block with a
  placeholder its theory, which each search there borrows

### Wiring: `src/lib.zig` and `src/bin/`

`src/lib.zig` re-exports the shared module API and provides the
`VerificationSession` convenience wrapper.

`src/bin/` contains the native and wasm entrypoints for the compiler and
verifier.

## Trust boundary

The trust boundary is intentionally narrower than the full user-facing
feature set.

### Trusted claim

The trusted core accepts or rejects an MMB file according to the MMB
proof format and verification rules implemented in `src/trusted/`.

When verifying an MM0/MMB pair, the trusted core also checks that the
binary contents match the source declarations and unify streams from the
MM0 file.

Admissions are not successful verification. Source `by sorry!` can compile
to MMB `Sorry`, but the verifier records admitted statements and returns
`error.SorryUsed` after checking the stream. Compiler success alone is not
a claim of a complete proof.

### Untrusted layers

The following layers are intentionally outside the kernel trust
boundary:

- Aufbau script parsing
- theorem argument inference
- rewrite automation and normalization
- view recovery and derived bindings
- MMB generation from Aufbau scripts

These layers are still useful and heavily tested, but they are not part
of the small auditable core.

One practical consequence is that `src/trusted/verifier.zig` does not
import the checker type directly. The proof-stream entrypoint accepts any
checker object with the expected interface, which keeps the verifier
module boundary simple without changing the trust story.

## Core trusted components

### Trusted MMB parser and verifier

`src/trusted/mmb.zig` parses the binary file structure.

`src/trusted/verifier.zig` executes proof streams and unify streams as a
stack-machine program over arena-allocated expression nodes. This is the
implementation of MMB semantics proper.

Unify streams are read in three contexts, mirroring mm0-c's `UDef`,
`UThm`, and `UThmEnd` modes: checking a definition header or an `Unfold`
step, applying a theorem with `Thm`, and checking an axiom or theorem
statement once its proof stream has run. In the last context `UHyp`
consumes the hypotheses introduced by `Hyp` in reverse order, and the
stream must leave both the unify stack and the hypothesis list empty.
This statement-end pass is what ties a proof result to the declaration
in the theorem table; without it any statement would be provable.

A useful way to think about the trusted core is:

- `mmb.zig` checks file layout
- `verifier.zig` checks proof semantics

#### Alignment of loaded MMB bytes

The MMB spec gives alignment guarantees for several binary tables,
including `term`, `thm`, `arg`, and index data. Those guarantees are
properties of offsets within the file format.

The native verifier and file-based integration tests preserve these
properties at load time by allocating the `.mmb` byte buffer with `Arg`
alignment. That lets the parser and verifier recover natural alignment
internally for ordinary file-backed verification.

The public library API still accepts MMB input as `[]const u8`, though,
so callers that bypass those loaders are not forced by the type system to
provide an aligned backing buffer.

If we later want to make this uniform, the right place to do it is at the
file-loading boundary or in a stronger byte-slice API, not by silently
assuming that an arbitrary `[]u8` already has the required base
alignment.

### Trusted MM0 parser

`src/trusted/parse.zig` parses `.mm0` files, math strings included, for
the cross-checker, its only user. It keeps no more than that needs: no
source positions, no binder names beyond the statement being parsed, no
notation lookups, and a bare error code when it fails. Its expression
trees (`src/trusted/expressions.zig`) are built of `.variable` and `.term`
nodes.

### Two MM0 parsers

The compiler has a parser of its own, `src/frontend/parse.zig`, outside
the trust boundary. It reads `.mm0` files as the trusted one does, and
also:

- proof-line assertions and explicit bindings
- metadata that reuses MM0 syntax, such as view signatures

It carries what only the compiler needs: error positions, binder names,
notation lookups for printing, and holes. Its trees
(`src/frontend/parsed_expr.zig`) add a `.hole` leaf, which only the
proof-side entry points produce, for the tokens of `@hole` and `@unknown`.

It is also built for speed on proofs, whose lines repeat each other. A
`MathReader` (`math_reader.zig`) cuts a text into tokens, and may be kept
for all texts of a proof block. What a token means is then looked up once,
and a parenthesized group without holes is parsed, and interned, once.

A proof is compiled against what the compiler's parser reads and verified
against what the trusted one does. If they differed the verifier would
reject the proof, so a difference is a bug but no soundness hole.
`parse_agreement.zig` steps both through one file and compares every
statement and the first error; the trusted parser's unit tests and the
`parsers` fuzz target read their input that way. The two share only plain
data types and `trusted/parse.zig`'s error set. A change to the MM0
language is made in both.

### Trusted MM0 / MMB cross-checker

`src/trusted/check.zig` streams through the MM0 source and ensures that
binary MMB contents match the source declarations: sorts, terms,
assertions, argument metadata, and unify streams.

This split is still important:

- `mmb.zig` and `verifier.zig` check internal MMB validity
- `check.zig` checks that the MMB matches the MM0 source

All of that is part of the trusted story for pair verification.
`lib.verifyPair` wires these pieces together in one session for
convenience.

## Compiler frontend

### Statement-order lockstep

The compiler processes the `.mm0` file and the Aufbau script in
statement order. It does not build a separate global proof database.
Instead, it streams through declarations and proof-side items together.
When it encounters a theorem, it reads the next proof block and compiles
it right away. Before a public theorem or public bodyless def, it drains
any earlier local proof items from the `.auf` stream.

That statement-order lockstep model is a major simplifying choice. It is
also required for proof-side local definitions: local defs append to the
MMB term table, so later public MM0 declarations must be parsed and
emitted with term IDs that include those earlier local entries.

### Imports

`import "file";` is not MM0 (mm0-c never sees it); mm0-rs resolves it by
textual inclusion. Aufbau does the same, in the frontend, before parsing:
`frontend/imports.zig` scans a file for `import` statements, resolves each
one relative to the importing file through an injected resolver (the
filesystem for the CLI, an in-memory file table for the browser compiler,
the open documents for the language server), and splices the
imported text in place of the statement, depth first, deduplicated (a
diamond `A -> {B, C} -> D` includes D once), cycles rejected. The trusted
parser still receives one source string. A source map carries joined
offsets back to (file, offset) so diagnostics name the file they belong
to; the compiler and its spans work in joined coordinates throughout.

The `.auf` side needs no import syntax for theory dependencies: `<name>.auf`
pairs with `<name>.mm0` by name (optional per file), and the paired proof
files are joined in the same post-order as the theory, so the lockstep
above is unchanged. A proof file may `include "other.auf";` (line-level,
same module, no deduplication): the included text replaces the statement,
so its proof-local items are anchored by position like any other item.
Both joins share the source map. A theory's `<name>.lua` is found the same
way, but not joined. The MMB stays flat. `abc join` writes
the joined `.mm0` so mm0-c remains the oracle for multi-file inputs.

The language server builds the same joins as *units*
(`bin/compiler/lsp/unit.zig`): its resolver looks a spec up (lexically,
relative to the importing file's path) among the open documents first, then
on disk (on wasm, among the files the page gives with `setFiles`).
The compiler and the navigation index run over the joined texts; the unit
maps editor positions forward through the source map's inverse and index
ranges and diagnostic spans back to (file, span), so diagnostics publish
per file and navigation crosses files. A join that fails degrades to the
root alone with its statements blanked (positions unchanged) plus a
diagnostic on the failing statement. A unit lists every file its join
looked up, also those it did not find (`Unit.lookups`). The handler keeps
one unit per root, shared by the root's checks and its requests, until one
of those files changes: opening, editing or closing a document drops the
units that looked it up, and a file read from disk is compared by its
mtime when the unit is next asked for. Units take their files' texts from
one store (`bin/compiler/lsp_texts.zig`): an open document's text is
shared while its version stands, a file's on disk while its mtime does,
and a unit holds the texts it read until it is dropped, so roots that
import the same library keep one copy of each file and a unit joined again
reads only what changed. The joined texts stay each unit's own. Open
`.mm0` files and `.auf` files with a sibling theory report on
themselves; other files receive the root's view.

`Compiler.check` and `Compiler.compileMmb` both run
`compiler/pipeline.zig`. One path stops after validation; the other also
accumulates MMB records and serializes them with `mmb_writer.zig`.

### Global declarations

`src/frontend/env.zig` stores compiler-side declarations for sorts,
terms, and rules.

Terms and rules are stored as binder-indexed templates, not as raw parser
nodes. `src/frontend/rules.zig` defines `TemplateExpr`, which is the
common shape used by:

- rule hypotheses and conclusions
- def bodies
- view signatures
- rewrite metadata and normalization machinery

This keeps explicit instantiation, inference, view recovery, and rewrite
machinery tied to the same source of truth.

### Theorem-local DAG

`src/frontend/expr.zig` provides the theorem-local expression interner
and `TheoremContext`.

Parsed expressions from proof lines are converted into `ExprId`s in a
local, hash-consed DAG. This matters because MMB equality in important
places is identity-based, not structural.

The surprising consequence is that sharing is not an optimization
detail. It is part of correctness.

If two occurrences are supposed to be the same node for `URef` or
`Refl`, the compiler must preserve that sharing. The theorem-local
interner is the mechanism that makes this possible.

The theorem-local DAG now has three leaf shapes:

- theorem or dummy variables through `.variable`
- frontend-only placeholders through `.placeholder`
- applications through `.app`

That explicit split matters in the frontend. Real theorem dummies are
ordinary theorem-local variables that may reach emission. Placeholders
are temporary frontend leaves used by matching and normalization logic;
they must be eliminated before checked IR or MMB emission.

`TheoremContext` also owns theorem-local dummy allocation,
placeholder allocation, parser-variable mapping, hypothesis interning,
and template instantiation / matching. That makes it the main bridge
between parsed trees and frontend proof elaboration.

### Pipeline orchestration

`src/frontend/compiler/pipeline.zig` is a facade over separate drivers:

- `compiler/pipeline/run.zig`: strict checking and optional emission
- `compiler/pipeline/analyze.zig`: recoverable MM0/proof analysis
- `compiler/pipeline/common.zig`: the shared statement walk
  (`prepareNextPublicStatement` / `nextPublicStatement`, which also mirror
  coercions, warn about dropped annotations, and reject `.mm0` notation on
  proof-local terms), per-kind declaration registration
  (`registerSort` / `registerTerm` / `registerAssertion`: env entry, lints,
  annotations), dependency availability checks, and the local-item
  operations
- `compiler/pipeline/recovery.zig`: analysis snapshots and rollback. A
  failed assertion's @fresh, @freshen and @view entries are removed by its
  rule id; the rewrite registry is copied only for a declaration with
  directives, since without any, registration writes to it only after
  every check has passed
- `compiler/check_memo.zig`: the proof-block check memo the editor hosts
  attach (`CompilerContext.check_memo`; the compile path never does).
  Block checks are ~95% of an analysis, so re-analysis is made
  incremental by memoizing them rather than by snapshotting the compiler
  state: the analyze walk keeps a running fingerprint of what a check
  can observe (the theory's statements and directives up to the parser's
  position, without the comments and whitespace between statements, and the
  proof text up to the block without the earlier blocks' bodies), keys a
  check by that fingerprint plus the block body, and on a
  hit replays the recorded diagnostics, hole inferences and error with
  proof spans relocated to the block's new position, without building the
  theorem (`analyzeBlock` in `pipeline/common.zig`). Nor are the block's
  lines parsed: the memo also tells the proof parser the body it last saw
  after each header (`ProofScript.KnownBodies`), and the parser passes over
  one whose text is unchanged and that still ends where it did. Only a
  body whose lines all parsed is known this way, since a broken line may
  read into what follows it. Only runs that
  collect holes, and nothing an entry does not record (filled lines, named
  unknowns' values, solver stats), use it, so every entry records the same
  output. Rule-catalog lookups, the one thing a
  check reads beyond that prefix, are recorded and re-verified. An entry
  holds every diagnostic its check added, also those past the sink's
  per-run limits (`CheckMemo.noteDiagnostic`): a replay hands them to the
  sink, which keeps or counts them as after a fresh check.
  `src/tests/check_memo_corpus.zig` is the guard: on
  every fixture, a warm analysis must equal a cold one under body edits
  that shift or break later blocks, their undo, comments that shift the
  whole theory, and a theory edit every check can see.

The drivers maintain the parser, frontend environment, and metadata
registries. A search prepares its theory with the analysis walk itself:
`analyzeToBlock` runs it up to the target theorem's statement or the
target lemma's block, skipping the proofs before it unchecked and keeping
every declared theorem and lemma in scope (`tactic/fixture.zig`
calls it). It is `visitBlocks` stopped at its one block: that walk goes
through the whole unit and hands each block it is given its theory as it
passes, so a caller with many blocks walks once (`abc search`). A search
in a theory it is lent (`SourceSuggestionOptions.point`) has the parser
allocate its proof math on the search's own memory meanwhile, as a
compile's per-theorem arena does, and leaves the theory as it was. It reads no proof line, so its parser passes over every body the
caller says it knows (`ProofScript.KnownBodies`; the editor passes its
snapshot's). `unpack.zig` walks the same way, then checks only the target's
proof, before and after its rewrite. A loop chooses only its error policy
and whether to check proofs; what a statement step *is* lives in
`common.zig` once.

The analysis also checks a theorem past a failed line
(`CompilerContext.keep_checking`): `LineWalk.step` reports the failure and
takes the line's statement as written, so later lines are checked against
it and every failed line is reported; the theorem still fails. The search
replays its target's lines without it, so a rejected line still blocks a
search. A failed compile reruns the unit as an analysis to report every
failure, in the CLI and the wasm compile alike
(`Compiler.analyzeCompileFailure`): the compile's own error is added when
only it saw the failure (emission, a warning promoted to an error). The
editor admits search placeholders there and lists them itself; `abc
compile` leaves each one an error.

A theorem or lemma whose proof fails stays in scope, as if proved: later proofs that cite it are checked against its statement. So
an earlier proof's outcome is invisible to every later check, and an edit
inside one proof re-checks that proof alone. Only a statement that fails
to parse or register drops its rule.

The analysis reports a failure once and recovers so that what follows is
checked on its own: a `@vars` token a later term or notation claims is
dropped after its one report; a theorem whose statement fails is passed
over with its proof block; and a block no later theorem claims is taken
as an extra block when the theorem's own block follows it, and as that
theorem's block under a wrong name otherwise, not offered to every later
theorem.

At a high level it does this:

1. parse the next MM0 statement
2. drain proof-side local items that precede the next public anchor
3. update the global environment
4. process metadata annotations attached to that statement
5. if the statement is a bodyless public def, consume its `.auf` body
   filler and emit a public `.TermDef`
6. if the statement is a theorem, fetch the next proof block and check it
7. if emission is enabled, append the corresponding MMB records
8. reject leftover proof items after the MM0 stream finishes

Start with `compiler/pipeline/run.zig` for batch control flow, then compare
`compiler/pipeline/analyze.zig` for recovery policy.

### Aufbau-script parsing

`src/frontend/proof_script.zig` parses the textual Aufbau script
format.

A top-level proof item is one of:

- a theorem block, named to match an MM0 theorem
- a local lemma block, which carries a theorem-like header and becomes a
  local MMB theorem during emission
- a headerless `def name = $ body $` item, which fills a public bodyless
  MM0 definition of the same name
- a full-header `def name ... : sort = $ body $` item, which becomes a
  proof-local MMB `LocalDef`
- a `prefix`, `infixl`, `infixr`, or general `notation` declaration for a
  proof-local term; these affect parsing, not MMB proof commands

The proof-script parser also carries leading `--|` annotation comments
on an item. Public theorem metadata still comes from the `.mm0` theorem
declaration, but local lemma annotations are attached to the lemma
`ProofBlock`. After the pipeline checks and registers the local rule, it
runs the normal assertion-metadata path for those annotations.
Proof-side def annotations are rejected. Separate proof-side notation
items are supported for local terms; notation on public terms is rejected
with `LocalNotationOnPublicTerm`. Local notation processing lives in
`compiler/pipeline/common.zig`.

The parser has two modes. `Parser.init` is strict — the first line it
cannot read fails the whole item. `Parser.initLenient` recovers per
proof line instead, retaining the label and goal of a line whose rule
application did not parse and marking it `ProofLine.incomplete`. Only
the batch compile path (`compiler/pipeline/run.zig`) still parses
strictly; every interactive path is lenient — the LSP indexer
(`lsp/builder.zig`), the pipeline's analyze entry
(`compiler/pipeline/analyze.zig`), and the search-tactic sources
(`tactic/source.zig`, `tactic/fixture.zig`). A
half-typed line is the normal state of a file being edited, and under
the strict parser it costs the reader every completion, hover, and
outline entry in the surrounding block rather than just that line's.
Consumers that resolve a rule must skip `incomplete` lines; on the
lenient paths the incomplete-line syntax diagnostic comes from the gate
at the top of `checkTheoremBlock` (`compiler/check.zig`), not from the
parse itself. That gate ends the block at the line, as if the block ended
there, so the theorem stays usable while the line is typed.

Local defs are inserted into the live parser and `GlobalEnv` immediately
after they are checked, so later `.auf` math can resolve them. The shared
parser also sees them while reading later MM0 declarations, but the compiler
explicitly rejects references to local terms in those declarations with
`LocalTermInMm0`: an independent MM0 reader does not have the proof file.
Bodyless public def fillers may use local defs because their bodies live in
`.auf`. They use the public declaration's binder context and are emitted as
public term definitions, not `LocalDef` statements.

A proof line contains:

- a label
- an asserted formula
- a rule application

A rule application contains the cited rule name, optional explicit named
bindings, and optional refs. Refs are recursive: they may point to
theorem hypotheses, prior lines, or inline rule applications. A bare
identifier in a ref list remains a line ref; an identifier followed by
`(` or `[` is parsed as an inline application.

The explicit binding list is optional. If omitted, it means "infer all
binders that can be inferred".

## Theorem checking pipeline

`src/frontend/compiler/check.zig` is the center of theorem-block
checking. It is a facade: the block/line driver (`checkTheoremBlock`)
lives in `check.zig` itself, and the machinery lives in `compiler/check/`
submodules that it re-exports where they form the public checking API —
`types.zig` (shared context/assertion/probe types), `apply.zig` (the
rule-application core and ref elaboration, plus the conclusion/ref probes
used by the search frontends), `bindings.zig` (explicit-binding parsing,
binder inference, candidate elaboration/validation), `inline_hints.zig`
(expected-ref inference for inline minors, holey hint filling,
sibling/semantic refinement, ACUI-spine demotion),
`open_goals.zig` (admitting and reporting `?` open goals),
`suggest.zig` (diagnostic name suggestions and label lookup),
`checked_range.zig` (checked-IR ownership/leak validation), plus the
older `matching.zig`, `diag_notes.zig`, and `freshen_retry.zig`.

For each proof line it does roughly this:

1. parse the asserted expression, or a holey surface assertion
2. resolve the cited rule
3. check the cited rule's reference count
4. parse explicit bindings for the candidate rule
5. compute any expected reference expressions that can guide nested
   inline applications
6. recursively elaborate refs, including any inline rule applications
7. apply `@fresh` annotations and, when relevant, view annotations
8. infer omitted binders if needed
9. instantiate the rule's expected hypotheses and conclusion
10. insert transport or normalization lines when metadata permits a
    non-exact comparison; the comparison may first build a folded
    intermediate so normalization runs outside selected transparent defs
11. store a `CheckedLine` representation that later emission can lower to
    MMB

`compiler/check/matching.zig` holds `convertTo`, the one conversion ladder
used once a candidate binding list exists. It turns a proof of one statement
into a proof of another, trying in order: identity, transparent def
conversion, a fold-before-normalize intermediate, normalization to a common
target, normalization followed by unfolding, and unfolding to the other
side's normal form. Before the normalizing rungs, which write their proofs
as they go, the proof-free `Canonicalizer` checks that the two sides can
meet at all, so a doomed comparison costs no proof; it stands aside where a
definition is involved. It serves a cited hypothesis, a line's stated
conclusion, and the theorem's final line alike, so a comparison accepted in
one place is accepted in the others. It uses existing def conversion, ACUI
support, and normalizer transport rather than a separate equality subsystem.

After the last line of a public theorem block has been checked, the checker
runs the same ladder from that line to the theorem declaration. The result
is proof-producing, just like ordinary line reconciliation.

The checker does not adopt a general alpha-equivalence policy. Any extra
flexibility is consumed earlier by symbolic matching, by targeted
`@freshen` during rule application, or is turned into explicit transport
proof lines.

### Chained rule applications

Inline rule applications are frontend-only syntax for anonymous proof
steps inside a reference list. They are represented directly in the proof
script AST by the recursive `Ref.application` case, not by text-level
desugaring. Top-level proof lines and inline applications share the same
`RuleApplication` node shape.

`compiler/check/apply.zig` handles both forms through a shared
application entry point. Top-level lines pass a concrete or holey assertion
mode from the user-written formula. Inline applications pass
`implicit_whole_conclusion`, which accepts the selected candidate rule's
instantiated conclusion as the hidden line's assertion.

Child applications may receive an expected-conclusion hint from the
parent; `check/inline_hints.zig` computes it. See docs/proof.md, "Chained
rule applications", for what the hint contains and how a child uses it.
The parent does not backtrack across child choices. The resulting hidden line then becomes an ordinary checked-line
reference for the parent, which still validates the corresponding
hypothesis in the normal way.

Fallback remains candidate-local. A candidate attempt elaborates its
children inside the attempt. On failure, the checker rolls back checked
IR and theorem-local mutations before trying the fallback rule. That is
slightly repetitive when fallback chains share children, but it keeps the
snapshot and diagnostic model simple.

Hidden chained steps are ordinary checked lines. They are appended before
the line that uses them, are not entered into the user's label map, and
are lowered by the existing emitter as normal proof dependencies. The
MMB verifier never sees chained syntax.

### Proof-side holes

Aufbau proof lines may contain anonymous holes that stand for one
concrete subexpression each. Holes are opt-in per sort via `@hole`,
and they appear only in `.auf` line assertions. The user-facing
behavior is documented in `docs/holes.md`.

Internally, hole-aware checking is structured to keep the rest of the
pipeline concrete:

- the proof-line assertion is parsed once, before the candidate /
  fallback loop, into a surface `Expr` that may contain `.hole`
  leaves; hole identity therefore belongs to the user's line, not to
  any one candidate;
- if no hole is present, the existing concrete fast path runs
  unchanged, including strict unify replay where it already applies;
- if a hole is present, the line is routed through the hole-aware
  candidate path (`@view`, `@recover`, `@abstract`, automatic normalization,
  `@fallback`, and structural solving where needed); strict replay is
  not extended to solve holes;
- visible (non-hole) structure participates in matching as usual,
  while hole positions defer to the candidate's concrete conclusion;
- for normalized conclusions, a holey surface line can be materialized
  from the raw candidate first, and the ordinary normalized comparison
  then proves that concrete user-shaped line;
- hole filling is candidate-local and late: each candidate is
  instantiated, the filled line is compared against the surface
  assertion, and the first candidate whose elaboration succeeds
  end-to-end (refs match, view / recover / abstract / normalization
  succeed, and hole sorts agree) wins;
- whole-line holes can act as structural inference surfaces even when the
  hole sort is not itself structural, so an outer `_wff` can still let an
  inner ACUI context binder be recovered from the rule's hypotheses.

Checked lines stay concrete. A holey line enters the theorem DAG only as
something to match against, interned once with a line hole for each hole;
the checked IR and MMB emitter remain unchanged. Trust boundaries are unaffected: the verifier and
cross-checker do not know holes exist.

### Checked-line IR and emission boundary

`src/frontend/checked_ir.zig` defines the checked theorem IR.

The theorem checker records three kinds of checked lines:

- direct rule applications
- transport lines
- admitted lines (`.sorry`), lowered to MMB `Sorry`

Inline chained applications do not add another IR kind. They produce the
same checked lines as user-written proof lines, but without adding a
source label. A parent application stores a normal `.line` reference to
the hidden line that the child produced.

A transport line says that the source line proves an expression that can
be converted to the needed target expression. This is the bridge between
frontend elaboration and backend proof emission.

`checked_ir.zig` and `compiler/emit.zig` both enforce the theorem
boundary explicitly: placeholders are frontend-only and are rejected with
`PlaceholderLeakage` if they survive into checked lines, unify streams,
or proof bodies.

`src/frontend/compiler/emit.zig` later lowers this IR to ordinary MMB
commands. It uses the same theorem-local DAG, so emission is still
identity-sensitive.

## Omitted binder inference

### Exact replay fast path

`src/frontend/compiler/inference.zig` still has an exact replay path based
on the trusted unify-stream walker in `unify_replay.zig`.

`InferenceContext` behaves like verifier-style unify replay except for
one deliberate difference: the first encounter with an omitted binder
records its value.

This path is exact. It does not open defs. It is still the first path for
ordinary rules that do not request the heavier machinery. If exact replay
fails without producing a hard diagnostic, the checker may try a local
transparent rule-match fallback seeded by replay's partial result.

### Advanced rule matching for views and normalization

When exact replay is insufficient, omitted binder inference can use
`def_ops.zig` before it falls back to search.

`def_ops.zig` is mostly a façade. The main internal pieces are:

- `def_ops/shared_context.zig` for immutable theorem / environment
  services
- `def_ops/match_state.zig` for mutable per-match state and snapshots
- `def_ops/symbolic_engine.zig` plus `def_ops/symbolic_engine/` for
  def-aware symbolic matching and representative logic
- `def_ops/normalized_match.zig` for the mirrored-theorem normalization
  bridge
- `def_ops/mirror_support.zig` for mirrored-context setup helpers

The key abstraction exposed upward is `RuleMatchSession`.

A rule-match session can:

- match rule templates against concrete theorem expressions
- do def-aware matching when the caller asks for it, including hidden-
  dummy defs through witness-driven symbolic state rather than eager
  theorem-dummy creation
- keep hidden-dummy witnesses symbolic until the whole match succeeds
- compare normalized forms for conclusions and hypothesis references when
  the same normalized conversion is available to final validation
- match modulo `@rewrite` normal forms (`matchModuloRewrites`): the
  transparent walk with `MatchSession.rewrites = .all`, which takes normal
  forms only where the walk mismatches: two mismatching sides are compared
  again at their normal forms, every def body it opens is normalized, a
  repeated binder meets its value by normal forms
  (`concreteExprsMatchModuloRewrites`), and deferred rewrite-head template
  nodes are settled once their binders are bound

This is the current semantic center for binder-aware, def-aware
matching. It is intentionally stronger than exact unify replay, but it
is still not a global "open defs everywhere" policy.

#### Match-local symbolic state

All symbolic witness state is match-local.

Internally, the def-ops subsystem uses a `MatchSession` with:

- binder assignments
- symbolic hidden-dummy metadata
- provisional and materialized witness maps
- representative caches for transparent and normalized matching
- backtracking snapshots

That state does not live as ambient mutable context on the solver or on
`DefOps.Context`. Each matching problem owns its own witness identity.
The main theorem's dummy budget is not spent just because matching or
representative selection looked through a def.

#### Binding modes and representatives

A solved binder is not always stored as a bare `ExprId` during matching.

Internally, the symbolic engine distinguishes:

- exact bindings
- transparent bindings
- normalized bindings

The important split is between two stages:

- materialization, which asks what concrete expression the current match
  state already justifies
- representative projection, which asks what expression should count as
  the semantic representative for comparison

For semantic bindings, the session therefore keeps access to both the raw
matched expression and a chosen representative. The representative is
rebuilt from the representatives of its arguments, and a plain result is
canonicalized by the `Canonicalizer` (`normalizer.zig`). It never folds a
subterm into a def: a def the line does not mention would hide structure
from the rewrites and readers of the value, as when a view's `p` bound to
`k1 o (a o x) ~ f` reached its rule as `rr a x ~ f`, which no substitution
rewrite enters. Two normal forms that meet only through a def are compared
by the common-target search conversion uses
(`SharedContext.meetThroughDefs`). A bag needs it even when its members are
def-equal one by one: a def-headed member sorts apart from its unfolding.

That split matters because derived-binding logic such as `@recover` and
`@abstract` needs the materialized structure, while semantic comparison
paths still want representatives. Keeping those stages separate avoids
leaking comparison-oriented canonicalization into structural recovery.

For a binding read off the line, with no placeholders, the representative
is only a key for deciding when two values are the same binding. The
matchers and the normalized comparison get its matched expression,
canonicalized, with its ACUI members in the order they were matched in. A
value with placeholders still goes through its representative, which
carries their witnesses.

#### Finalization stays concrete

The symbolic layer is strictly internal.

After a successful rule match, finalization returns an ordinary concrete
`[]const ExprId` binding list. Only after that do the usual sort,
boundness, and dependency checks run. A binding read off the line
finalizes to the same value the matchers saw: the expression it was
matched at, canonicalized.

Hidden-dummy witnesses may materialize as main-theorem dummy vars at two
proof-producing seams: rule-match finalization and conclusion normalization
after semantic def matching has succeeded. Bound witnesses use a theorem-local
variable from the sort's `@vars` pool with the same dependency-aware policy as
`@fresh`. If no suitable pool entry exists, the match stays unresolved instead
of inventing an unnamed theorem dummy. Pure cached def queries never contain a
selected theorem-local witness.

Nothing symbolic escapes into proof emission or into the trusted kernel.

### Normalized comparison inside a rule match

For normalized hypothesis or conclusion comparison, a rule-match session can
create a mirrored theorem context using
`def_ops/normalized_match.zig` together with
`def_ops/mirror_support.zig`.

The mirrored theorem serves one narrow purpose: it lets the frontend
instantiate template placeholders, normalize both sides, and then map the
result back into the original theorem's binding session. The two sides are
compared by their proof-free normal forms. A comparison that succeeds
normalizes them again with proofs only where a step might have none (a
missing `@congr`), which the engine notes as it goes (`all_provable`), and
fails if one has none. The structural solver skips the comparison outright
when a template under a rigid head meets a variable or another rigid head,
which no normalization changes.

Those normalization placeholders are explicit `.placeholder` leaves in
the mirrored theorem, not disguised dummy vars in the main theorem.
Mirrored copies of real source dummies remain real dummies. So
normalized comparison can introduce temporary placeholder leaves without
consuming the main theorem's real dummy supply.

This is not a kernel feature. It is an internal frontend device used only
while solving omitted binders.

### Advanced search solver

`src/frontend/inference_solver.zig` is the last-resort search engine for
hard cases.

It is mainly responsible for cases where omitted-binder inference needs:

- ACUI remainder reasoning
- branching over multiple template matches
- view-derived bindings
- rewrite / canonicalization guidance beyond the direct rule-match
  session

The solver keeps branch-local binding arrays plus ACUI interval
constraints, and uses the `Canonicalizer` and `def_ops.zig` as helper
predicates: two bindings are compatible when they canonicalize alike or the
`Canonicalizer` finds them a common target, the same search the checker
runs with proofs. Two distinct normal forms with no def on either side are
never compatible, so the search runs only when a def could open one of
them. When several ACUI-compatible concrete solutions remain, it ranks them by minimal structural residual and emits an ambiguity warning
if more than one distinct solution survived.

## Definition-aware comparison and conversion

`src/frontend/def_ops.zig` is the public entry point for transparent
defs, with most of the implementation now living under
`src/frontend/def_ops/`.

The central design principles here are:

- there is no general frontend API that means "open this def body with no
  target"
- theorem-application boundary checks and view matching may be def-aware,
  but strict omitted-binder replay remains exact
- hidden-dummy defs are only exposed toward a concrete witness problem
- plain normalization does not unfold defs merely to create new rewrite
  redexes
- comparison is deterministic: of two different heads only the later def
  unfolds (`laterDef`), a mismatch at a determined argument is final, and
  rewriting enters only as normal forms (first rule wins), so no comparison
  searches over unfolding orders or rewrite steps. The
  normalizer's def unfolding (`unfoldDefToward`) compares at
  `MatchSession.rewrites = .unfoldings`: the opened body and the target are
  normalized, and nothing nested escalates to `.all`
- theorem-conclusion checking may fold selected raw def bodies before
  normalization, but the fold is still ordinary transparent conversion

In practice, the def-ops subsystem provides three related services:

- template matching through defs
- witness-directed instantiation of defs toward a concrete expression or
  ACUI item
- conversion planning between expressions that differ only by def
  unfolding and congruent sub-conversions

The conversion planner is proof-oriented rather than equality-oriented.
It does not just answer "are these equivalent?". It builds a plan of
steps that the MMB emitter lowers to ordinary conversion commands such
as:

- `Unfold`
- `Cong`
- `Symm`
- `Refl`
- `Conv`

Within one comparison the planner plans each pair of expressions once
(`SharedContext.transparent_plans`), so the plan is a DAG: a def that names
its argument twice (`dbl a := pr a a`) reaches the same sub-plan from both
places. The emitter proves a step reached more than once as a cut saved on
the heap (`ConvCut`, its proof, `ConvSave`) and discharges each later use
with a `Ref`, which matches because the emitter saves every expression and
so meets the same two sides as the same heap entries. Read as a tree, the
plan for `dbl^n x` against `dbl2^n x` has `2^n` leaves; planned and emitted
this way it is linear in `n`.

That keeps transparent unfolding outside the trusted frontend while still
reusing the verifier's native conversion machinery.

## Shared ACUI semantics

`src/frontend/acui_support.zig` holds the ACUI vocabulary: combiner
resolution (memoized per statement), the def-bearing test, canonical set
items, and canonical bag building and merging by `compareExprIds`. It decides
nothing about equality through defs; that is the normalizer's (below), in one
implementation for the checker and for inference.

Below it, `src/frontend/acui_bag.zig` is the one reading of a combiner
application as members. `Spine` reads a combiner's binary spine as its leaves,
left to right and unbounded; the normalizer, the checker's conversions and
inference use it. `Combiner.flatten` is the bounded bag (at most 64 members,
null on overflow) that the checker's hints and the search use. Whether the
unit is a member is the reader's choice, and there are three:

- `Combiner.flatten` drops the combiner's *own* unit (ring `+` and `*` on one
  sort do not share units).
- `Spine.provable` drops it only when both unit laws can remove it, so a proof
  can follow the reading.
- `Spine.raw` keeps it, for proof steps that move members but never remove
  the unit.

The file also rebuilds bags and reports the declared laws as one `Law` (set,
multiset, sequence, or idempotent sequence), which inference's structural
solver dispatches on too.

## Rewrite metadata, normalization, and transport

`src/frontend/rewrite_registry.zig` parses `--|` annotations and records
metadata for:

- relation bundles, keyed by sort and frame. A frame
  (`src/frontend/relation_frame.zig`) is what surrounds the relation term
  in a law, `G ⊢ □` in `G ⊢ a = b`; the bare relations the normalizer uses
  have the empty one. Framed relations and framed `@congr` rules are kept
  apart from the bare ones and serve `conversion?` only
- oriented rewrite rules, indexed by LHS head term
- congruence rules, indexed by head term
- structural ACUI combiner metadata, indexed by head term
- normalization specs for theorem applications
- fallback and alpha rules

Annotations only the search tactics read are not here. `@auto`,
`@conversion` and `@compute` are directives their tactic providers register
(`tactic/api.zig`, `tactics/search/auto_rules.zig`,
`tactics/conversion/rules.zig`); what they record is kept per theory in `TheoryState.provider_states`.

### Normalizer

`src/frontend/normalizer.zig` is the façade for the normalizer, with most
implementation split across the `src/frontend/normalizer/` directory. One
engine runs in two modes:

- `Normalizer` appends a checked line for every step it takes
- `Canonicalizer` takes the same steps with no proof sink: each step
  reports a placeholder line, so it reaches the same normal forms and
  common targets. It decides the laws rather than whether their proof can
  be stated, so it also runs where the proof-producing mode needs a
  registered relation or `@congr` rule and has none. Inference, search and
  representative selection use it. A commutative bag whose combiner heads
  no rewrite rule, and none of whose members folds into a def member, it
  normalizes member by member and sorts once (`normalizeCommutativeBag`),
  where the proof-producing mode normalizes every prefix of the spine and
  merges member by member. A fold depends on which defs each prefix holds,
  so a bag with one takes the prefix path in both modes; a test enumerates
  small bags to keep the two modes' normal forms equal

Before normalizing, a conversion between two expressions that differ only
in the order, grouping and repeats of their bags' members is proved by
moving the members out of place (`normalizer/acui/rearrange.zig`), at a cost
that follows how far they move rather than the square of the bag's size.
`AcuiSupport.Context.isRearrangement` decides when that applies, as
written, then with the defs standing in bags opened, then with each bag
member normalized where it stands, so a member that rewrites costs its own
rewrite and the moves rather than a sort of both bags. When the attempt
fails, its lines are rolled back and the normalizer's cache, which may hold
proofs among them, is cleared before the normal forms are built. def_ops
finalization uses it too, for a binding that holds placeholders, keeping
its matched spelling over its sorted representative when the two differ
only that way. Where the rule
states a binding under a term with no `@congr`, the checker then takes the
spelling the line has there (`pinUncongruentBindings` in
`compiler/check/bindings.zig`), since no conversion reaches inside.

Besides normal forms, the engine finds common targets of two expressions:
transparent def comparison, witness-directed def instantiation, and for two
bags of one ACUI combiner exact cancellation of members, members that meet
through defs or by congruence, concrete members folded into equal def
members, and def members opened into the surrounding bag. Two bags of a
commutative combiner are compared as bags only, not again position by
position down their spines. Each bag is also canonicalized
with same-side absorption, where a concrete member folds into an equal def
member of its own bag. The engine may instantiate a def toward a witness for
member coverage, but it does not open every def.

It emits ordinary proof lines that justify normalization using:

- rewrite theorems
- structural assoc / comm / unit / idem theorems
- congruence theorems
- reflexivity
- transitivity
- symmetry when a reverse step is needed
- transport when a relation proof must become a proof of a provable
  formula

The recent ACUI fixes matter here:

- wrapped def-bearing leaves can be paired through a non-ACUI common
  target search
- rewritten ACUI children are normalized again before the final exact
  structural pass
- same-side def-bearing detection sees through wrappers such as
  `hyp (...)`

### Checker-facing normalization helpers

`src/frontend/compiler/normalize.zig` is the thin layer between theorem
checking and `normalizer.zig`.

It packages the common checker operations:

- build a normalized conversion between two concrete expressions
- normalize an expected theorem expression and transport an existing ref
  to it
- normalize a rule conclusion and then transport the emitted theorem line
  back to the user-written line

`compiler/check/matching.zig` composes these helpers with transparent
conversion, and can construct a folded intermediate first. That intermediate is
then handed back to the normalizer, so proof construction still uses the
existing conversion and normalization emitters.

This keeps `compiler/check.zig` smaller and avoids mixing proof
construction details directly into the line checker.

## Views, fresh binders, and derived bindings

`src/frontend/views.zig`, `src/frontend/compiler/fresh_select.zig`, and
`src/frontend/derived_bindings.zig` handle source-level annotations that
sit on top of ordinary theorem application. `views.zig` and
`derived_bindings.zig` live at frontend level (not under `compiler/`)
because the standalone inference solver consumes the same `ViewDecl` /
`DerivedBinding` vocabulary and derived-binding replay.

Views are stored as their own binder-indexed templates, together with a
map from view binders back to rule binders and any `@recover` or
`@abstract` derived-binding instructions.

Operationally, the view pipeline now has a few important invariants:

- view matching runs in a def-aware rule-match session before the general
  omitted-binder solver
- after the first full view match, the compiler replays only the cited
  refs, not the conclusion, so repeated def exposure does not destabilize
  hidden-dummy witness identity
- `@recover` and `@abstract` consume an immutable snapshot of the current
  resolved view state, including hidden-dummy witness information when it
  exists
- derived bindings first try raw structural recovery, then get one narrow
  retry that unfolds concrete defs without hidden dummy args and
  canonicalizes
- none of this is allowed to force theorem-local dummy creation early;
  bound witness escape occurs only at a proof-producing finalization seam and
  goes through the same `@vars` pool machinery used by `@fresh`

`view_trace.zig` is the debug-oriented formatter used when view tracing is
turned on.

This is all frontend elaboration only. Successful elaboration still has
to reduce to an ordinary theorem application plus any needed transport or
normalization proof lines.

## Backend emission

`src/frontend/compiler/emit.zig` lowers checked frontend IR to actual MMB
bytes. `src/frontend/compiler/mmb_writer.zig` then serializes the final file
layout.

Important pieces are:

- `UnifyEmitter` for theorem, term and rule unify streams
- `ProofEmitter` for proof bodies: a theorem's from its checked lines, a
  def's or axiom's from its expressions alone

Theorem proof emission is recursive over checked-line dependencies.
Transport lines become `Conv` proofs, and the conversion subproof is
recovered from `def_ops.zig` as a concrete plan. A statement is proved once:
every line of a theorem has the theorem's hypotheses, so each use of a line
is written as a use of the first proof of its statement, a hypothesis or the
earliest line (`ProofEmitter.first_proofs`), and the other proofs are left
out. Lines that are admitted (`sorry!`), or rest on one that is, do not count
as proofs, so the stream still marks them.

Both emitters record their stream as a `Stream` of commands, saving every
term and line as they go; the stream hands out each heap slot. Once the
stream is complete, `toBytes` writes each save that nothing reads back as
`Term`, `Thm` or `UTerm`, or drops it if it is a `Save`, and renumbers the
heap slots after it. The verifier's heap then holds only what the stream
reads back. An expression used more than once is still built once and
referred to, which keeps the identity checks of `URef` and `Refl` intact.

This is the main architectural invariant of the frontend / backend split:

- the frontend may search, normalize, and elaborate
- the backend still emits only ordinary MMB proof commands

## Shared reuse points

### Shared unify-stream walker

`src/trusted/unify_replay.zig` is a small but important abstraction.

It owns only opcode decoding and traversal order for unify streams. The
actual opcode meaning is provided by the context object.

It is used by:

- `verifier.zig` for real MMB unification
- `check.zig` for trusted MM0 / MMB cross-checking
- `compiler/inference.zig` for exact omitted-binder replay

This reuse is deliberate. The traversal order is subtle enough that
having multiple handwritten opcode loops would be a maintenance hazard.
Because the verifier depends on it, it remains part of the trusted set.

## Proof search and conversion search

The search is in two parts. `src/frontend/tactic/` is the framework: the
tactic API (`tactic/api.zig`), the call at a source offset and the landing
of what a tactic returns, an open goal's rule probe, and matching and
indexing support. `src/frontend/tactics/` holds the tactic providers, one
file and one directory each: `tactics/search.zig` (`exact?`, `auto?`,
`ref?`, `@auto`) and `tactics/conversion.zig` (`conversion?`, `@conversion`,
`@compute`). The framework imports no provider; `src/frontend/tactics.zig`
lists the providers of the build. `zig build -Dproviders=search` compiles
only the named ones (default: all; an empty list: none): a provider left
out is not compiled, its markers are unknown tactics, its annotations are
unknown annotations, and its tests do not run.

A third provider, `tactics/lua.zig`, runs tactics a theory defines in Lua,
in `<name>.lua` beside its `<name>.mm0`. `imports.loadUnit` finds the scripts
of all joined theories, and `tactics.ofTheory` makes the registry a host
hands to the compiler, the searches and the completions: the built-in
tactics and the scripts'. Scripts that do not load give no tactics; the
command line and the browser compiler stop there, and the language server
reports the error in the script and goes on. A script builds terms and
returns a proof made of rule applications; the provider hands it to the
framework as any tactic does, so it knows no logic and trusts no script.
An annotation the scripts declare (`annotations "simp"`) is registered as a
directive that records nothing: a rule keeps its annotations as written
(`RuleDecl.annotations`), and a script reads them there. With scripts that do
not load, no annotation of an assertion is reported as unknown.
`tactics/lua/host.zig` is one run of Lua. The scripts run once, when they are
loaded, and every call starts from the state they left: its memory is put
back first (`tactics/lua/image.zig`), so that a call depends on nothing but
its site. A script cannot reach the theory outside its tactics, so the state
is the same for all calls. It is kept after each script, and a call starts
from the one its proof's own theory left (`Script.from`): what a script
changes is for its theory and those that import it, not for the proofs of
what it imports. A call made while another runs (through `try`)
gets a state of its own, which goes with the outer call. The host counts
instructions and bytes, and what one instruction may do at length (long
strings, the table library), ends the run at a limit, and keeps from scripts
what would differ between two runs (addresses, the clock, the order of tables
keyed by tables, when garbage is collected). What is to last longer than a
call goes in an index (`rule_index`, `fact_index` in a script;
`tactic/indexes.zig`), which holds only the key a script gives each rule or
fact. An index of rules is a provider state of the theory; one of facts
belongs to the line walk, forks with it and is cut back when the walk
rewinds. The function that gives the keys sees one rule or fact, can make no
terms, and has a work limit of its own, so an entry does not depend on the
call that makes it. An error gets the line the script had come to from a
message handler, which runs where it was raised; what a script prints goes
with the reason a call failed, and to stderr with `--debug tactics`. When the
proof of a call does not check, the diagnostic shows the line of it that
failed, which no source has (`LineWalk.noteFound`; for a marker, `refusal` in
`tactic/source/land.zig`).

A script can have a proof checked while it runs, and go on when it does not
hold (`try`): `check` in `land.zig` steps the line through the call's own
walk, running the tactic calls in it, and hands back the lines this came to
with each call's proof in its place (`LineWalk.ran`), so the last check runs
none of them again. The call's walk is wound back when the script ends.
Checks can thus nest in runs, and runs in checks. What a call's tries start
shares one work budget (`CompilerContext.work_budget`, handed down to each
nested run) and one stack limit (`CompilerContext.stack_base`): a run starts
only with room left for it (`checkStack` in `call.zig`). Running out of either
ends the outermost tactic, never just the try: what a script finds is not to
depend on the machine. In wasm the stack limit is low, because of the
engine's own stack, of which a Chromium worker has 500 KB
(`check_stack_guard_bytes` in `check/apply.zig`). There some 200 inline steps
can nest, or 60 runs. A script's proof may nest 200 steps everywhere, so that
one that works in `abc` works in the editor.

Lua itself is a dependency in `build.zig.zon`, built as a static library
(`linkLua` in `build.zig`), which only code that calls it takes anything
from. In wasm it gets the few C functions it needs from
`tactics/lua/libc/`, and raises errors as wasm exceptions.

`src/frontend/tactic.zig` exposes the search facade. Within `tactic/`,
`root.zig` assembles the public API and `source.zig` is the
source-offset adapter used by editor requests. `fixture.zig` builds the
theory at a proof point through the analysis walk. Source queries use a per-call work arena
and copy returned suggestions into the caller's allocator.

A tactic call, `auto!`, runs the tactic of the marker `auto?` during a
compile. When the line walk (`compiler/check.zig`) reaches a line with calls,
`tactic/call.zig` proves each on a walk of its own over a fork of the theorem
(`TheoremContext.fork`), left to right, with the proofs of the calls before it
in place and those after it standing as markers, and hands back proof source. The line is then checked with that proof in place of
its calls. Terms, variables and diagnostics of the search never reach the
theorem, and the checker's application code knows nothing of tactics. The
walk's checked lines and labels are forks too (`CheckedLines`,
`LabelIndexMap`): they borrow the proof's and hold only what is added, so a
call costs the same at the end of a long proof as at its start. A tactic's
only proof is not checked before the line is (`land.zig` `first`), so what
is wrong with it is reported as if it had been written there. The lines a
proof puts in front get labels no source can have (`l1_1!3`), since a line
may hold several calls and a call's proof further ones; those nest up to a
fixed depth, which stops a tactic that calls itself for ever.

In the editor, what the calls of a proof came to is kept from check to check
(`compiler/kept_calls.zig`, part of the check memo). The proof kept for a
call, found by its goal and arguments, stands in for the call, and the line's
check judges it as any proof; only when that fails does the tactic run. So
the editor can accept a proof the tactic would not find now, and a compile,
which keeps nothing, may differ there. A line whose calls failed is known by
all it can see (the theory, the facts before it, its text), and its error is
reported again without a run. Once a proof holds, what its check did not use
is dropped. A compile that fails is walked again by the analysis that
reports every error; it takes what the compile's calls came to by their place
(`FoundCalls`) and runs only those the compile did not get to.

There are distinct engines with different contracts:

- `tactics/search/core/` is the search core behind `auto?` and `exact?`
  (one step): a goal-directed prover over witness variables, with iterative
  deepening, a per-call budget and failure/success memos. `tactics/search/entry.zig` sets a
  call up: the `@vars` pool and forward saturation.
  `apply.zig` probes each rule against the goal, for the completion filter
  and for the actions on an open goal `?`, which
  `tactic/source/open_goal.zig` turns into edits: a fact cites each
  premise the goal and the written references fix and some fact states, and
  every other premise becomes a new `?`.
- `tactics/conversion/driver.zig` drives a separate e-graph. `egraph.zig` records justified
  equality unions; `tactics/conversion/egraph/explain.zig` extracts explanations, each
  equality from ones recorded before it, as `tactics/conversion/egraph/history.zig` dates them;
  `tactics/conversion/lowerer.zig` renders proof-script steps. Between
  `@compute` fold rounds the graph is brought forward from what changed
  rather than recomputed: `tactics/conversion/egraph/bag_index.zig` keeps
  the bag indexes and `tactics/conversion/egraph/scan_cache.zig` skips
  node scans whose inputs did not change, replaying their costs, so
  outputs and budget trips match a full recomputation. A call runs
  at one relation frame and one value of its parameters, read from the goal
  (the goal's context); the graph holds no context, and the lowerer states
  each line at the context of its position.
- `src/frontend/inference_solver.zig` solves omitted binders within one
  application; it is not the recursive proof-search driver.

Search output goes back through frontend checking, and complete proofs still
require trusted MM0/MMB verification. A checker-accepted search candidate is
not itself a kernel certificate. The detailed phase, ACUI-subset, extraction,
and regression contracts are in the search subsystem architecture document.

## Ownership and speculative state

The important lifetimes are:

- A `Compiler` borrows source text. Each check/analyze/compile call owns a
  temporary arena. MMB output uses the explicitly supplied output allocator;
  attached sinks must copy data that survives the call. A check, compile or
  analysis also gives each theorem and lemma an arena of its own
  (`CompilerContext.theorem_scratch`), reset once its MMB records are copied
  to the call's arena (or, in an analysis, once its outcome is recorded), so
  memory follows the largest proof, not their sum; the parser allocates
  there while the block is checked. These arenas take their memory from the
  `Compiler`'s allocator, which must be able to take it back: the language
  server passes its own allocator, not a request's arena.
- `TheoremContext.clone()` uses a COW interner. A scratch clone borrows a
  stable base prefix; the base must outlive it and stay at a stable address.
  `flatten()` makes the clone independent before it replaces its parent or
  escapes that parent's lifetime.
- Checked-line rollback, theorem/name-map replacement, and diagnostic
  restoration are coordinated by candidate callers. They are not one
  universal transaction abstraction today.
- Def matching has its own `MatchSession` undo trail and snapshot protocol.
  This match-local state must not allocate theorem dummies merely to compare.
- Persistent generation caches use scope-stable expression content, not raw
  `ExprId`s minted inside discardable child scopes.
- The search core keeps what a run remembers (memos, answer tables, naming
  pools, witness-variable constraint lists) in one arena for the run, and the
  records of the proof attempt it is on in a second arena that each step
  rewinds as it returns. A record that outlives its step is copied out: a
  remembered proof to the run's arena, an answer to its goal's frame until
  the goal's table copies it.
- `SearchCounters` is a value-only statistics sink. The generation call's
  memos and pruning switches travel separately as a `SearchRuntime`, so an
  observer block can be reused across calls or omitted without affecting
  what the search does.
- Diagnostic language is module-global state in `diag.zig`; configure it
  before compilation, not concurrently with rendering.

## Language server and browser editor

The handler (`src/bin/compiler/lsp.zig`, `Handler`) keeps the request
handlers and four pieces of state:

- the open documents and the file-text store (`lsp_texts.zig`);
- `units`, one `UnitState` per root (`lsp/unit_state.zig`): the joined
  unit and, with it, everything found in its texts: the navigation
  snapshot, built when a request first asks for it; the hole inferences of
  the last analysis; the last search's results; and how each search marker's
  search ended. Dropping the unit drops them all, so nothing computed from
  one text is read against another, and no cache has its own invalidation;
- `reports`, what each root's last analysis read and published on
  (`lsp/publish.zig`), so an edit to an imported document re-analyses the
  roots that import it and a file that leaves a unit has its diagnostics
  cleared;
- `pending`, the roots waiting for an analysis (`lsp/analysis.zig`).

The modules beside the handler each take one job: `lsp/uris.zig` (URIs,
paths and a file's root pair), `lsp/unit.zig` (joining and position
mapping), `lsp/unit_state.zig`, `lsp/analysis.zig` (scheduling and running
checks, search-marker status), `lsp/publish.zig` (diagnostic ownership and
publication), `lsp/protocol.zig` (compiler diagnostics as LSP records),
`lsp/offsets.zig` (byte offsets to LSP positions and back for any bytes,
since lsp_kit's conversions assume valid UTF-8 and character boundaries),
and `lsp/client.zig` (what the client said it supports).

The handler is made for a named host (`Host`). A `queued` host (the native
server) reads its input ahead into a queue (`lsp_input.zig`) and is asked,
through `AnalysisInterrupt`, whether anything waits. A `serial` host (the
browser worker) handles each message to its end. `lsp.serve` is the native
server loop, over `lsp_kit`'s; the stdio tests run it too.

Under a queued host an edit only marks its root pending; the analysis runs
once nothing is queued, and no request waits for it. A running analysis
asks the queue, after each proof it checked and the memo kept, whether to
stop: for an edit or for a request. Stopping after a check the memo cannot
keep would lose it, and the next run would check it again. A stopped run
publishes nothing and drops no memo entry, and the next one replays what
it checked. A request whose `$/cancelRequest` is already queued is
answered `RequestCancelled` without running. A root's first run checks
only the proofs of the files on screen, the root and the open library
files that report through it (`CheckScope`), and publishes on those. A
proof it leaves out leaves its theorem in scope, as a failed one does, so
what it finds in those files is what a full run finds there. Every pending
root gets that run before any root's full run. A file the first run leaves
out keeps its diagnostics until the full run replaces them. With a client
that shows work-done progress, a check that has run a second shows
`$/progress`: the file being checked and the share of the proof text done,
ended when the check is done, its document closed, or an edit starts it
over. Under a serial host each edit is analysed at once and whole, and an
in-flight search is not interrupted by a queued cancellation message.

The compiler takes what an editor adds to a run as one group
(`EditorHooks` on `Compiler.editor`: the check memo, the interrupt, the
check scope, and progress). Every analysis the handler runs shares one
proof-block check memo (`check_memo.zig`), so an edit re-checks only the
blocks it can affect and a root that imports a library replays the
library's blocks instead of re-checking them. Two roots share the blocks
up to where their joined texts differ in something a check can see: roots
that import the same files in another order share only those before the
first difference. The memo keeps what each root's latest run used, so its
size follows the open roots, not a cap, and it needs no invalidation,
being keyed by content; the key of a proof with tactic calls takes in the
theory's scripts, so an edit of one checks those proofs again and no others.
A replayed block must give every collector what a
check would have: the memo's `collectors` table classes each sink of the
compiler context, at compile time, as recorded with the block or as one
whose presence makes the run check afresh.

Requests that need one proof checked (a hover on a hole whose inferences
are of other texts, the fill-holes and unpack actions, a search at a
marker) walk to its block once and check it alone
(`Analyze.blockPoint`, `BlockPoint.checkAlone`), in a per-theorem arena
the check frees as it returns; the walk passes over the
bodies the snapshot knows. The fill-holes action offers a fill only if the
filled line checks as written, a check per holey line that the analysis
leaves out (`HoleInferenceSink.fills`).

`src/frontend/lsp/index.zig` owns arena-backed navigation snapshots; its
builder uses lenient proof parsing rather than requiring a successful proof.
A snapshot holds the `.mm0` side and the proof headers. It is built in a
scratch arena, and what it keeps is copied out into its own
(`lsp/compact.zig`), so the parses behind it are freed; a block keeps no
lines (`ProofBlock.withoutLines`). A proof body is parsed and indexed when a
request looks into it, and the last one is kept. Names
resolve in it as they stood at its block (`NameTable.seenBy`). A search for
the uses of a declaration indexes, one at a time, the bodies of the blocks
whose text spells it. With the check memo, the parse behind a snapshot also
passes over the bodies the memo knows. In turn a snapshot tells a parser of
its own proof text where each cleanly parsed body ends
(`Snapshot.knownBodies`), so a request's walk to its block parses no line.
A snapshot borrows its unit's texts and answers in ranges of them; the
handler maps those to files.

The freestanding WASM entry (`lsp_wasm.zig`) feeds the handler through
lsp-kit's server loop; it and the browser compiler (`wasm.zig`) share
their host glue (`wasm_host.zig`). It hands each message the handler
writes to the host as it is written (`env.lsp_write`), and reads the
host's clock (`env.lsp_clock_ms`), so a long check's progress reaches the
page while the check runs. `web/packages/lsp/` offers a directly called
server and a browser Web Worker transport. Requests execute synchronously
inside the worker, so the page remains responsive.

The files no editor has open are read through `Files` (`src/bin/compiler/lsp/files.zig`):
the disk for the native server, and for the browser's the files the page
holds (`LspServer.setFiles`, through `env.lsp_file_version` and
`env.lsp_file_read`). Each file has a stamp, its mtime or the page's
version, and a unit stands while every file it read keeps its stamp.

The handler's tests (`src/bin/compiler/tests/`) drive it through a
`Session` (`lsp_support.zig`) that opens, changes and closes documents and
settles pending analyses as the native server would, one file per area:
protocol, units, navigation, actions, holes, offsets, and the stdio loop.

The compiler, verifier, and direct LSP packages share one hosting module,
`web/packages/shared/host.js`, which `build.zig` copies into each package as
a private `host.js` so the packages stay independently installable. It loads
package-relative WASM URLs in browsers and Node (file URLs use Node's
filesystem API), copies call inputs into the instance and frees every input
it acquired on any exit from the call, and reads results from the current
memory buffer since a call may grow it. The worker transport is browser-only.
Result buffers belong to the WASM instance and are replaced by subsequent
calls; JS wrappers copy output they return. `tests/wasm_host_mock.mjs` pins
the failure paths against scripted instances.

`web/packages/editor/index.js` implements custom elements for theories,
proof cells, and declaration indexes. A document (the cells sharing a
theory) is a virtual directory: a prelude file, one `<cell>.mm0`/`<cell>.auf`
pair per cell whose `.mm0` imports the previous cell's, and any library
the sources `import`/`include`, fetched once over HTTP. The compiler
(`compile_files`, an in-memory file table with file-labelled diagnostics)
compiles the last cell's file, so the whole chain is joined by the
frontend's own import machinery and each cell takes the diagnostics on its
two files; the language server sees the same files as documents, every
cell's `.mm0` a root of its own, with the check memo sharing block results
across the chain. The manual and demo consume these same packages.

## Tests and maintenance checks

`build.zig` is the source of truth for test-step dependencies:

- `test-unit`: trusted, root, frontend, compiler, binary, and fuzz test
  roots, plus native CLI smoke tests. The root (`src/tests.zig`) is the
  only one that reaches `src/lib.zig` by relative path, so it also owns
  the search and LSP-index suites and every library file's inline tests;
  the others use the library as the `mm0` module, whose tests Zig does not
  collect.
  File-based proof cases run through the root tests here, not only through
  integration tests. The proof-search scenarios of
  `tests/search_scenarios.zig` (one marker per small fixture, with the
  suggestion it must return) run here as one frontend test, which reports
  every failing scenario; `bench-search` times the same table.
  The proof-case driver joins imports like the CLI: shared preludes live
  in `tests/proof_cases/lib/` (a `wff` base, `iff` and `ctx` over it,
  `nd` and `seq` importing both), and most small fixtures import one of
  them. Fixtures that other test roots or the web demo
  read as raw text stay single-file, because those readers do not join.
  `-Dtest-filter=<substring>` (repeatable) keeps only the unit tests
  whose names contain one of the substrings, in every root, and the
  proof cases whose stems do. Zig applies the filter at compile time,
  so a new filter rebuilds the roots, but they compile far faster.
- `test-integration`: upstream example pairs generated with `mm0-rs` and
  checked by the verifier. `MM0_ZIG_EXAMPLE_FILTER` narrows selection.
- `test-frontier-smoke`: selected search frontiers and whole-fixture guards,
  one `search-bench` run per entry in `tests/frontier_guards.zig` (dated
  floor measurements live in `docs/frontier_guard_history.md`).
- `test-node-wasm`: packed-package compiler/verifier/LSP smoke tests in Node.
- `test-wasm-host`: the packages' wasm hosting against mock instances.
- `test`: all five steps above.
- `fuzz`: the fuzz targets of `tests/fuzz/` (`docs/fuzzing.md`). Alone it
  runs each target once, as `test-unit` does; with `--fuzz` it fuzzes
  them. A shared harness adds a per-input time limit and memory cap to
  the fuzzer's own panic, leak, and use-after-free checks, seeds from the
  joined proof cases, and replays a saved crash into source files.
- `test-editor-browser` and `test-lsp-cross-origin`: separate Chromium gates;
  CI runs them explicitly, but they are not dependencies of `test`.

CI additionally checks versions, architecture paths, test-import wiring,
Zig formatting, native builds, and manual cells. Everything above runs at
ReleaseSafe; a second job reruns the four package tests at ReleaseFast,
the mode npm and Pages ship. The npm canary and the Pages deploy wait for
the Test workflow to pass on the commit they build. The scripts are
`scripts/check-version.mjs`, `scripts/check-doc-paths.mjs`, and
`scripts/check-test-wiring.mjs`. Path/import checks are structural aids, not
proof that architectural claims or every colocated test are covered.

In the sandbox, give every Zig build command a local cache and point the
global cache into the tree (`zig build` has no `--global-cache-dir` flag):

```text
ZIG_GLOBAL_CACHE_DIR=.cache/zig-global zig build ... --cache-dir .cache/zig-local
```

Use ReleaseFast for expensive corpus runs. For COW/ownership changes, also
exercise Debug or ReleaseSafe tests: ReleaseFast omits safety checks. Native
builds and WASM/package gates matter independently because Zig analyzes only
instantiated paths. Check logs for skipped external-tool tests; CI explicitly
requires `mm0-rs`, `mm0-c`, and the upstream examples before testing.
