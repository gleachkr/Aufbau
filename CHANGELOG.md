# Changelog

This file records notable user-facing changes to Aufbau. The project follows
[Semantic Versioning](https://semver.org/).

## [0.0.23] - 2026-12-28

### Added

- Tactic calls. A tactic written with `!` instead of `?` (`auto!`, `exact!`,
  `ref!`, `conversion!`) runs in the compile, on a line or in a reference
  slot (`mp [#1, auto!]`), and the line is checked with the proof it finds.
  A call that finds none is an error that gives its goal and how the search
  ended, also as data (`tactic_failure`).

- Tactics written by a theory, in Lua (experimental: the functions a script can
  use may change). A file `x.lua` beside `x.mm0` defines them, with
  `tactic("rw", function(goal, ...) .. end)`, and `x.auf` and every file that
  imports `x.mm0` can use them, as `rw! [fact, l1]` in a proof or as `rw?` in
  the editor. A script can use and change what those of imported theories
  define, but not for the proofs of these. A tactic returns a proof made of
  rule applications, which is checked like any other, so a script need not be
  trusted. `abc`, the language server and the browser packages all load
  scripts; in the editor component a theory names its own with
  `tactics="x.lua"`, or a cell holds a script the reader can edit. A script can
  read what the theory's rules state and how they are annotated, look up rules
  and facts, and try a proof, other tactics included, and go on when it does
  not hold. An annotation of its own, such as `--| @simp`, it declares with
  `annotations "simp"` and reads with `annotation(rule, "simp")`. What a call
  may do is limited (`work:`, in millions of Lua instructions, and `budget:`,
  in seconds, for all it tries), so a script that never ends does not stop the
  editor. An error in a script is reported with its line and the calls that led
  to it, and one in the proof it returns with the line of that proof. What a
  tactic prints is shown when it fails, or always with `abc --debug tactics`.
  After an edit the editor runs again only the tactic calls, `auto!` among
  them, that the edit affects.

### Changed

- In the browser an inline proof may nest some 200 steps, one written as well
  as one `auto?` finds; deeper ones are an error. In Chromium proofs of some
  500 nested steps used to crash the editor's language server.
- Compiling a large development takes much less time and memory. The Lean0
  library (964,000 proof lines) compiles in about 50 s instead of 131 s and
  in 2.6 GB instead of 4.7 GB. Part of that undoes a slowdown of 0.0.22,
  which counted the members of every context again for each way of reading a
  line that inference had not settled.
- Proofs with many inline steps check faster, about twice as fast where the
  statements are long.
- `exact?` and `auto?` in a slot offer a proof for the slot alone wherever it
  checks in the line as written. Where they had searched the whole line, the
  offer rewrote all of it.
- An inline `?` offers the rules that fit its goal also where the rest of the
  line fixes only part of it, as in `and_r [?]` or `mp [?, ?]`. It offered
  none there. A rule the line would refuse is left out.
- What an inline proof states also fixes the goal of an inline `?` to its left:
  in `mp [?, r []]` the `?` shows `R -> Q` where it showed `_ -> Q`.
- **Fill in available unknowns** also writes a named unknown the proof has
  fixed only in part: `?f` becomes `?f1 ∧ q` once a line needs its right side
  to be `q`. Each open part gets a new name, the same one wherever the part
  occurs, or the name of the unknown it is known to equal.
- `exact?` and `auto?` in a slot whose goal the rule leaves open search the
  line whole also when it holds another marker, a tactic call or a `?`. They
  searched the slot alone there, one step deep, with a guess for what the line
  leaves open, and on a long line `exact?` could spend its whole budget on
  proofs of the wrong statement.
- `exact?` answers faster where many proofs fit: it checks those it offers,
  not every one it finds.
- The compiler and the verifier no longer share an MM0 parser. The
  verifier's is two fifths smaller, with only what checking a file against
  its proof needs, and the compiler's reads what a proof repeats once.
- Compiled proofs are smaller, the Lean0 library's by 13%. A context joined
  to a copy of itself is merged in one step rather than member by member,
  each use of a statement refers to its first proof even where a later proof
  goes through that one, and the index writes each name, and each list of
  names, once.
- The npm packages' wasm files are about a quarter of their size or less: they
  no longer carry debug information. `compiler.wasm` goes from 16.5 to 4.0 MB,
  `lsp.wasm` from 20.2 to 5.0 MB and `verifier.wasm` from 1.3 to 0.1 MB.
  Stack traces still name functions.

### Fixed

- The language server follows the unsaved text of a theory or a library also
  when the editor escapes a character of its path in another way than the
  server does, such as `+` or `(`. It used the file on disk, and reported some
  files under two names.
- A long file with many errors, or a proof whose check tries a lot, no longer
  gives messages that say only `<diagnostic string truncated>`. A very long
  term in a message is cut instead.
- `conversion?` finds more goals over an idempotent `+`, among them some as
  plain as `a = a + a + a + a + (a + a) * 1`. It proved the equation but
  could not write out a step `p + p = p` that left other members of the sum
  over, and then searched on in vain.
- The language server shows a library file's errors when the file is opened
  while a file that imports it is open. They were cleared at once, until the
  first edit.
- The language server says that a proof file has no theory as soon as the
  theory is closed, or the last file that includes it stops doing so. Beside
  an open importer it said nothing until the next edit.
- The language server notices a `.mm0`, `.auf` or `.lua` file that changes on
  disk while no editor has it open, in editors that report such changes. Only
  the next edit of a proof showed it before.
- In the editor component, the cells of an `<aufbau-theory>` that has left
  the page still resolve the imports of its theory. And a web page that a host
  sends for a file it does not have counts as no file. It was read as the
  `.auf` of an imported theory.
- `exact?`, `auto?` and `ref?` offer only proofs that check in the whole
  proof when their line has a hole. They could offer one that gave a named
  unknown two values on one line or in explicit bindings, or one of another
  statement for a last line such as `$ _ $`, and they did not read a value
  earlier lines give the `?x` of `mp (a := $ ?x $) [exact?, #2]`. Where the
  first reference that fits a slot does not fit the proof, they now go on to
  the next.
- `auto?` and `exact?` deep in an inline proof find proofs they missed, and
  no longer take seconds to miss. Where a step further out left a variable
  open, they took a proof for any choice of it, which the steps beside the
  slot then refused. Nor does it matter any more in which order a context's
  members are written: `not_not_left [exact?]` was filled on
  `A , ¬ ¬ B ⊢ B` but not on `¬ ¬ B , A ⊢ B`.
  And where contexts are sets, a step written on the line can now divide
  the part of the context a step further out leaves it, instead of taking
  all of it or only what no other step has; and so can a step inside that
  one, however deep.
  Two steps of a line can also use a rule such as `∀`- or `∃`-elimination
  with the same bound variable: the second was refused every formula that
  binds it.
  And a step may write a context that holds a formula its rule names as
  well, such as `contra_left (g := $ B , A $, a := $ A $)`.
- Where nothing says which of two formulas of a context a step uses, and
  they differ in a `@vars` variable, the checker takes the variable declared
  first in `@vars`. It took the one that came up first in the proof, so the
  same line could check in one proof and not in another, and a proof that
  `auto?` found could fail once it was filled in.
- `abc search --fill` and **Fill in the holes** keep the named unknowns of a
  line and fill only its anonymous holes. They wrote a name's value on that one
  line, and another line that used the name could then no longer be checked.
  **Fill in available unknowns** writes a name's value everywhere. Nor do they
  write the empty context any more where a hover leaves it out, as in
  `_ , p ⊢ p`.
- Two crashes: on a proof whose lines have holes and use a term the theory
  declares wrongly (with a malformed `@acui`, say), and on listing the rules
  that fit a goal, where a rule's conclusion had to be rewritten to the goal
  and no annotation allows it.
- A line admitted with `sorry!` is reported, and `abc compile` exits with
  status 3, however many other warnings there are. After 32 of them the
  command line exited with status 0 and did not mention the line, and the
  editor component could show its cell as verified.
- When a compile fails, `abc compile` reports the errors of each theorem once
  it is checked, not all of them at the end: a run that is stopped has shown
  what it found.
- A compile, or the check in an editor, could run for ever on a proof with a
  hole for a context (an `@acui` sum) that must hold a definition with a
  hidden variable.
- `mm0-zig` agrees with `mm0-c` and the MMB specification in four more places.
  It accepts a file whose debugging index is damaged, and leaves the damaged
  tables out; and one with its tables in another order. It refuses a file
  with fewer than 5 bytes from the `END` of the statements, or of a unify
  stream, to the end of the file, and a proof that refers to a saved
  conversion where there is nothing to convert.

## [0.0.22] - 2026-12-22

### Added

- The language server offers a **Fill in available unknowns** code action
  anywhere in a proof that names an unknown. It writes every named unknown
  the proof has fixed as its value, on every line and explicit binding that
  names it, in one edit, and leaves the open ones as they are: after `ax`
  fixes `?φp` on one line, `$ ?Γh , ?φp ⊢ ⊥ $` on another becomes
  `$ ?Γh , ¬ P x ⊢ ⊥ $`. Before, **Fill in the holes** wrote a value only
  into the line under the cursor, and only once that line checked. Values
  are written, by this action and by **Apply** on an open goal, and shown
  on hover, without empty-context members their
  theory's unit laws remove: a context fixed by `ax` as `_ , ∃ x ¬ P x`
  reads `∃ x ¬ P x`.
- A rule's bound variable that only named unknowns face on a line, and that
  no premise mentions and no argument of the rule may depend on, is named
  from its sort's `@vars` pool, as for `@fresh`.
  `$ g ⊢ ∃ ?x ?φp $ by le_unfold [#1]` used to fail with "missing binder:
  k" until `k` was given by hand; it now checks, fixing `?x` as `k` and
  `?φp` as `a + k = b`.
- The browser language server reads imports and includes that no open
  document answers from files the page gives it (`setFiles` on
  `LspServer` and `WorkerLspServer`), as the native server reads them from
  disk. A page can open only the files being edited: opening one theory
  file deep in Lean0's library takes 191 MB this way, where opening it
  with the 77 files it imports went past 4 GB.
- A named unknown may stand where a term takes a bound variable
  (`∃ ?x ?p`); the proof fixes it as a variable, like any other name. The
  open-goal actions write one for a bound variable only a rule's premises
  mention, instead of leaving the rule out or picking a name from
  `@vars`: on `∃ x ¬ P x , ∀ x P x ⊢ ⊥`, `ex_elim` now offers
  `?Γg ⊢ ∃ ?x ?φp`, and closing that line with `ax` fixes `?x` and `?φp`.
  Named unknowns are also solved through rules with `@freshen`, which
  used to contribute nothing.
- The language server treats a named unknown (`?b`) as a name local to
  its proof: highlighting it marks its occurrences there, renaming it
  renames them all, and find-references and go-to-definition (its first
  occurrence) work on it. A rename keeps it one token with the same prefix,
  and refuses a name the proof already uses. Hovering one that the check
  has not fixed says so.
- The language server gives each compiler diagnostic a code: the name of
  its error, as `compileFiles` reports it in `error`. An editor can tell
  an open goal (`OpenGoal`) from other warnings, to count the goals left
  or step between them.
- `compileFiles` in `@aufbau/compiler` returns the joined theory the MMB
  was built from (`joinedMm0`) on success, so a page can verify a
  multi-file MMB with `@aufbau/verifier`.
- The browser language server reports a long check's progress, as the
  native one does: with a client that shows work-done progress, a check
  that runs longer than a second reports the file it is in and how much of
  the proof text it has done. Each message the server writes reaches the
  page as it is written, not when the message that caused it is handled.
  `LspServer.send` hands each to the subscribers as it arrives; a message a
  subscriber sends back is handled once the current one is done. A host that
  instantiates `lsp.wasm` itself passes `new LspServer().imports` and
  `attach`es the instance; `loadLspServer` no longer takes `instance`.
- `lawvere`, a demo theory that proves Lawvere's fixed-point theorem: if
  an arrow `f : A × A → B` names every arrow `A → B`, every arrow
  `t : B → B` has a fixed point. Cantor's theorem follows: no
  `f : A × A → Ω` names every predicate on `A`, since negation on the
  truth values `Ω` has no fixed point. The category is written with arrows
  only, as in `mac_lane`. The theory ships in the web demo.
- `pelletier`, a demo theory with fifteen of Pelletier's problems for
  automatic theorem provers, from contraposition through Andrews' challenge
  to Schubert's steamroller and the murder of Aunt Agatha, in the natural
  deduction calculus of the search battery. Every proof of a problem was
  found by `auto?`. The theory ships in the web demo.

### Changed

- Forward saturation keeps up to ten facts in a row that state something
  new, where it kept three: `auto?`'s `new:` parameter defaults to 10.
  Pelletier 47 needs nine, and the Pelletier battery no longer sets
  `new:`. Nothing else in the benchmarks changes outcome; the depth
  benchmark does 0.002% more work.
- The `zermelo`, `hoare` and `pratt` web demos mark their theories for
  forward search: `ax` is an `@auto trigger`, a weakening rule marked
  `@auto bridge` is added, and zermelo's eliminations are `@auto forward`.
  A lone `auto?` now proves 138 of zermelo's theorems instead of 119, 14 of
  hoare's instead of 11 and 11 of pratt's instead of 8, and searches with
  fewer steps.
- The `tseitin` web demo is rewritten to show Tseitin's transformation. It
  used to convert one formula to CNF by distribution, by hand. It now
  proves that Tseitin's clauses entail the formula and are satisfied by
  it once each fresh variable is set to the subformula it names, beside
  the naive CNF for comparison. The CNF laws are enrolled for
  `conversion?`, which wrote the proofs of the gate lemma and the naive
  CNF.
- `conversion?` chooses among the routes between two terms by what each
  step writes, counting the premises a conditional rule needs and the
  sums a step spells out, where it counted steps. On the ring and field
  benchmarks (2,609 goals) it finds 1,889 proofs instead of 1,880 and
  loses none. The proofs both versions find have about the same total
  length; 18 of them differ, the most from 39 lines to 5 and from 23 to
  45.
- An anonymous hole that the proof's other lines fix only in part is
  filled with what its line's rule concludes there, as written; those
  lines only help infer the rule's variables. It used to be filled in an
  order of its own, which the proof then converted to. `smullyan`'s
  compiled proofs are 9% smaller, and those of Lean0's larger files up to
  1%.
- Hovers no longer repeat what the source already shows. A declaration's
  hover is its signature and doc comment, without the summary line that
  restated its name, hypothesis count and sort. A binder's hover is the
  binder as declared, with its dependencies (`(p: wff x)`), instead of
  "Binder `p` for axiom `use`. Expected sort: `wff`. Free variable." A
  proof line or hypothesis reference shows its formula; a hypothesis
  reference also shows the hypothesis's other name (`#2` for `#h2`, and
  the other way round). Inferred holes show only their value, and error
  hovers no longer repeat the token under the cursor.

### Fixed

- A line with a hole in its context may state the context in another order
  than its rule's conclusion and also differ from it by unfolding a
  definition, as a line without holes may: `$ ∃ y p , G , … ⇒ a ∊ ccnv S $`
  where the rule concludes `a ∊ {z | …}`, or a context that states one
  hypothesis both folded and unfolded. Such a line used to fail with "the
  visible parts of the statement do not match the rule's conclusion".
- `auto?` keeps to its time budget again on goals whose sums or contexts
  have many members. Since 0.0.21 it went back over every match of a rule
  it had already tried before reaching the next one, uncharged, so a miss
  on Cardano's longer sums took 9 to 19 seconds instead of 2.
- `conversion?` writes out steps it could find but not put into a proof,
  so that it missed the goal or took a detour: a step by a rule such as
  `x + 0 = x` where `x` stands for a sum or a product, a step by a rule
  whose variable repeats (`p + p = p`) over two different terms it has
  proved equal, and a chain that comes back to a sum it has passed. In a
  Kleene algebra `★p · ★p ≤ ★p` was missed after 2 seconds; with `+` an
  `@acui` sum it is now proved in 41 lines, and without `@acui` in 73. On
  1,086 random goals about small idempotent sums it finds 840 proofs
  instead of 761; it misses 6 that 0.0.21 found.
- `conversion?` writes a conditional `@conversion` rule's premise in the
  rule's own shape when its sides are sums. It was written grouped as the
  search held it, as `★p + (r + p · r) = r` for the rule's
  `(★p + p · r) + r = r`, which the checker rejects when `+` is
  associative and commutative only for `conversion?`.
- The language server no longer crashes, or garbles the file names in
  later diagnostics, after running out of memory partway through a
  message. The browser server now says when it could not handle a message
  (`window/showMessage`), so a document that failed to open for lack of
  memory is reported as that, not later as a missing import.
- The language server checks a file again when a file it imports or
  includes, and could not find, is opened. A theory opened before its
  imports kept its "unable to import" and "unknown sort" errors until it
  was edited.
- `auto?` no longer overflows the stack or hangs comparing two terms that
  share their parts and differ only in which definitions spell them, such
  as `dbl^40 x` and `dbl2^40 x`, with or without unknowns in them. Search
  compared such a pair as two trees; it now compares each pair of parts
  once.
- The rules offered on an open goal `?` include those that both split
  the goal's context and have a variable only their premises mention,
  such as transitivity `g ⊢ a = b > h ⊢ b = c > g , h ⊢ a = c`. The
  middle term is written as a named unknown (`?b`). This holds whether
  the goal fixes the split or leaves it open, as `not_elim` on
  `¬ b , b ⊢ ⊥` does. Such a rule was left out. The checker also
  reads the context split modulo order now, so an inline step under such
  a rule can leave out more of its bindings.
- The rules offered on an open goal `?` include those with a `@view`
  whose own conclusion waits on their premises, such as ∀E (`all_elim`,
  concluding `[x := t] p`): on `∀ x P x , Q a ⊢ P a` it offers
  `∀ x P x , Q a ⊢ ∀ ?x ?φp`, and closing that line with `ax` lets the
  check read `t` as `a`. Rules whose `@view` splits the context
  (`g , h ⊢ c`, as `ex_elim`'s does) are offered on a goal with a single
  assumption or a bare context variable too (`∀ x P x ⊢ ⊥`, `g ⊢ c`),
  with both shares named; their view used to meet only a context of the
  same shape.
- With no fact cited, a `@view` whose context splits into shares nothing
  else fixes (`weak`: `g , h ⊢ p`) no longer splits the goal's context by
  position: on `A , B ⊢ p` an inline step under `weak` used to be
  expected to prove `A ⊢ p`, and now gets no context from the view.
- Text after the statement in an `@view` annotation, other than a
  comment, is an error in the annotation. It used to be parsed as a
  further declaration, which corrupted the theory's own tables: the next
  theorem could fail with "out of memory".
- A rule's premise takes what another premise's proof fixes through a
  definition. With `#1 : good (rd a b)` and `rd a b` defined as
  `pr kr (pr a b)`, the open goal in `args [#1, ?]` for `args`'s premise
  `ok k` is now `ok kr`; it used to be `ok _`. `auto?` with another search
  marker beside it on such a line (`args [auto?, conversion?]`) used to
  miss, or offer its proof with bindings it did not need.

## [0.0.21] - 2026-12-12

### Added

- `ref?` fills a premise slot with a hypothesis or earlier line in reach
  that states what the slot needs, without applying a rule. Where the
  premise is always a line already written, such as a side condition, it
  fails as fast as it looks up the lines in reach, where `exact?` would also
  try every rule whose premises they discharge. The language server offers
  it only in a premise slot: a tactic can now say it fills only a slot.

- The language server's diagnostic for a searched placeholder carries
  `data` saying how the search ended, so a program can tell "no proof"
  from "gave up" without reading the message: `outcome` (`found`,
  `missed`, `cut_short` or `not_searched`) and, after a miss, `exhaustive`,
  true when larger limits would not help, and `stop`, the limit the
  search reached. A placeholder that an earlier failing line keeps from
  being searched now says so, and its `data` names that line in
  `blocked_by`. `abc search --json` reports `exhaustive` and `stop` too.

- `@auto cases` marks a rule that proves a goal by cases, such as `or_elim`
  or `ex_elim`. `auto?` applies it ahead of the ordinary rules, at no cost
  in depth, where it already has the disjunction or existential and at
  most one case is left to prove. A disjunction with a refuted side, or an
  existential, is then taken apart as soon as it turns up.
- `@auto trigger PATTERN` is back, with a new job. On a rule with no
  premises it names the parts of a goal the rule is stated for:
  `--| @auto trigger (hyp a)` above `axiom ax (g: ctx) (a: wff): $ g , a ⊢ a $;`
  gives `a ⊢ a` for each assumption `a` of a goal's context. In a theory
  with such a rule and `@auto forward` rules, `auto?` runs the forward
  rules at each goal from those statements as well as from the
  hypotheses, so what a context yields by eliminations alone is in hand
  as facts wherever the search stands. A goal with a part still unknown
  keeps the facts of the goal above it. Each set of assumptions is worked
  out once, starting from the set it adds to. The pattern is written in
  prefix form over term names, the rule's binder names and `_`; a binder
  it does not name takes the unit of its sort's `@acui` term.
- `@auto judgement` marks the term a theory states its theorems with
  under a context, and names the arguments that are the statement:
  `--| @auto judgement p` above `term nd (g: ctx) (p: wff): wff;`.
  `auto?` then reads a premise `g ⊢ a` with `a` unknown as stating
  nothing, as it reads the bare premise `a` of modus ponens. Forward
  saturation reads what a fact `g ⊢ p` states off the mark as well; it
  took any term with an `@acui` context argument for a judgement before,
  so a theory with contexts needs the mark to keep long forward chains.
- `auto?` proves a premise that states nothing after the sibling premise
  that fixes it, and applies a rule like modus ponens ahead of time to
  each rule and lemma whose conclusion fits its major premise. A lemma
  `A → B` is tried at goals of the form `B` and leaves `A` to prove. A
  lemma that eliminates (`∀ x p → [t/x] p`) is applied to the facts in
  hand before the search. The proofs found apply the theory's own
  rules. `docs/proof_search.md` has two new sections, *`@auto
  judgement`* and *Implications applied ahead of time*.
- `auto?` takes a `cuts` parameter. `auto? (cuts: 1)` starts the search
  without its limit on goals that hold an unchosen cut, which a search
  otherwise lifts only once it has run out of proofs to try under it.
- `conversion?` proves equalities stated under a context, such as
  `G ⊢ f = g`. A `@relation` may give its laws in that form
  (`G ⊢ a = a`, and so on), and `@congr`, `@conversion` and `@compute`
  rules may be stated the same way. A search runs at the goal's context
  and uses the lines stated there, in whatever order the context is
  written. `docs/rewrite_system.md` has a new section, *Relations in a
  frame*.
- `@conversion hypothesis` and `@conversion weaken` mark the rules
  `G , p ⊢ p` and `G ⊢ p > G , H ⊢ p`. With them `conversion?` uses the
  members of the goal's context as facts and cites lines stated at a
  smaller context. Under a binder it leaves out the members that mention
  the bound variable. The two rules may be declared before the `@relation`
  they serve. One with the shape in no relation's frame gets a warning.
- In a search under a context, rules that are both `@rewrite` and
  `@conversion` or `@compute` take part without lines of their own: the
  line check normalizes with them.
- `conversion?` reads a relation through its definition. When equality of
  sets is defined as `cv a = cv b`, a line about `cv a` and `cv b` serves
  where one about `a` and `b` is wanted, and the other way round, as the
  line check already allowed. `cv` needs no `@congr` rule, and nothing is
  annotated. In a search under a context, a line stating a bare relation
  that is defined as a statement at the empty context is used as that
  statement. `docs/rewrite_system.md` has a new section, *A relation that
  is a definition*.
- `auto?` in the slots of one rule application proves them together when
  they share an unknown. In `l: $ b $ by mp [auto?, auto?]` the two slots
  ask for `?a → b` and `?a`, and the proof of the first fixes `?a` for the
  second. The code action replaces the whole application after `by`, and
  `abc search` reports the slots in one record. When that search finds
  nothing, `abc search` gives the line's other markers written the same
  its result, at no cost, instead of searching the line again for each
  one. The search keeps to the rules and bindings written beside the
  slots. A slot the rule leaves open got only `exact?`'s direct matching
  before, one slot at a time. A slot whose goal mentions a bound variable
  that a definition hides is searched with its line too, as in
  `l: $ c ∈ {x | p} $ by cab_intro [auto?]` with the set written as a
  definition. Such a slot was not searched before.
- A relation's transport rule written on a line is applied by `auto?`:
  `mpbi [auto?, auto?]` is searched like any other rule's slots. The
  search still does not take a transport step of its own.
- `zig build -Dproviders=search,conversion` chooses the tactic providers
  compiled in (default: all). A provider left out is not built: its
  markers are unknown tactics and its annotations unknown annotations.

### Changed

- When the lines of a proof give named unknowns values that disagree, the
  line by which they first do is left out of solving them and the other
  lines are solved: each line is checked with the values the lines that
  agree force, so the error is reported on the line that clashes, with the
  note naming the clash. Before, none of the names was solved, and a line
  holding an unknown that only a later line fixes, such as a box's
  assumption `?k`, failed as "could not be determined" in place of the wrong
  line.
- The compiler writes each statement a theorem proves once. A line whose
  statement a hypothesis or an earlier line already proves refers to that
  proof in the MMB instead of carrying its own. Lean0's library compiles to
  an MMB 36% smaller (71.9 MB to 46.0 MB) in the same time.
- A conversion between terms that name a subterm twice, such as
  `dbl a := pr a a` nested 40 deep, is planned and written once per shared
  part. Checking it took time, and its proof took MMB space, that doubled
  with each level of nesting; a line converting `dbl^20 x` to `dbl2^20 x`
  wrote 9.4 MB, and now writes 1.3 KB. Each shared part of the proof is
  saved on the verifier's heap and referred to after.
- `exact?` in a premise slot whose goal the rest of its line leaves open
  searches the line whole, as `auto?` does, with one step at the slot. A
  proof must then fit what the line leaves the slot, such as the part of
  a context the rule's conclusion splits off for it, where `exact?` tried
  every one-step proof of the slot's goal and the line turned most of them
  down. A slot that took seconds to miss this way now takes milliseconds.
  A proof by a rule replaces the line's whole application; the references
  that fill the slot are still offered for the slot alone.
- `auto?` does not try an `@auto bridge` rule at a goal where no fact in
  hand could fill one of its premises. A bridge whose conclusion fits
  every goal, such as ex falso, was matched and set up at each one before
  its premise was found to have no fact; in a first-order natural
  deduction theory this brings Pelletier's problem 36 within the default
  budget.
- `auto?` opens two existentials that bind the same variable in one proof.
  It took a new variable for each, and the second could not have the name
  the first had, even where nothing in the proof kept them apart.
- `auto?` no longer finds proofs in which the fresh variable of a rule such
  as `ex_elim` occurs in the rule's own context. The checker rejected them
  one by one, and there could be thousands.
- `auto?`'s forward rules match a later premise of a rule only with the
  facts that can agree with what an earlier premise fixed, where they
  tried every fact before. The facts derived are the same, for less work.
- Forward saturation, the pass that runs a theory's `@auto forward` rules
  over the hypotheses and earlier lines before `auto?` searches, no longer
  stops after three layers or sixty-four facts. It runs until it derives
  nothing more, so `auto?` finds proofs that need a long chain of forward
  steps. From hypotheses `∀ x (q0 x → q1 x)`, …, `∀ x (q23 x → q24 x)`
  and `q0 c`, among sixteen more that lead nowhere, it now proves `q24 c`;
  it found such chains up to four steps. What ends it is a test on what each fact
  states. A fact is kept when its statement already occurs in the facts
  the pass started from (a subformula, what a definition there stands for,
  or a quantified subformula at a term written there), and at most three
  facts in a row may state something that does not; `auto?` takes that
  number as a new parameter, `auto? (new: 1)`. The pass is now
  charged to the search's work budget. A forward rule that builds a new
  statement from two unrelated facts, such as conjunction introduction,
  now runs until the budget stops it, where the fact limit stopped it at
  once; `docs/proof_search.md` says which rules to mark.
- A failed `auto?` that the work budget stopped before it lifted its limit
  on goals holding an unchosen cut now suggests `auto? (cuts: 1)` as its
  first retry, where it suggested a larger budget. The proofs the limit
  hides are mostly short: of 182 such misses in the search corpus, this
  retry finds 25, most in a fraction of the budget, and the larger budget
  after it finds 27 more. If the first retry fails, the next goes back
  under the limit with the larger budget (`auto? (budget: 6, cuts: 0)`),
  and the one after lifts the limit at that budget. **Retry with …** in
  editors and `abc search --retry N` follow that order. A search the
  nesting guard stopped gets the same first retry, where it got none.
- The call-stack guard of `auto?` is replaced by two guards. The search
  stops when one branch nests more than 512 goals deep, on every platform,
  or when it finds a proof nested deeper than the checker can check, and
  the report reads "stopped by the nesting guard". It stops when its open
  goals and remembered proofs take more than 256 MiB, and the report
  reads "stopped by the memory guard".
- `auto?` remembers a proved goal once. It kept a copy of each part of a
  proof for every goal above that part, which for a proof of tens of
  thousands of goals was most of the memory the search held.
- `auto?` searches take about 5% less time. When a rule or fact fits a
  goal in one way only, the search no longer matches it a second time to
  find that out.
- `auto?` no longer repeats a failed search for each order in which a
  goal's fresh variables can be introduced. A goal with six existential
  assumptions was opened in 720 orders and searched afresh after each. The
  search now knows the opened goal as one goal whichever assumption was
  opened first. On the Pelletier problems it takes about 6% less work.
- `auto?` and `exact?` on a line whose statement has a hole go on
  searching past a proof that fills the hole as a later line cannot take.
  Such a proof was dropped only after the search had ended, which could
  leave nothing to offer.
- `conversion?` on a line with a hole that no other line fixes says so, and
  asks for the hole's value to be written. It said "needs a concrete goal
  formula (no holes)".
- A `conversion?` miss with no rule and no equation to use says that both
  are missing, and that an equation stated on an earlier line would do. It
  named only the missing `@conversion` rules.
- References written on `?` are the rule's first premises, so a shorter list
  leaves the rest open: `? [l1]` offers `or_elim` with `l1` as its
  disjunction. A list had to name every premise before.
- The code action on `?` writes a context the goal does not fix as a named
  unknown. When `,` is idempotent, `ex_elim`'s case context may also hold
  the major premise's members, so `? [ma]` now writes `?Γh , ¬ P y ⊢ …`
  instead of picking the smallest context.
- Any name with a `?` straight after it is read as a search marker. One
  that names no tactic, such as `atuo?`, gets the error "no tactic named
  atuo? in this build" in place of a parse error. `exact?` takes
  `budget:`, which `abc search --budget` also sets; its other parameters
  are rejected.
- A duplicate rule name points at the earlier declaration too. That one may
  be a lemma in an imported file's proofs, which no `.mm0` shows. The
  manual now says that lemmas are in scope for every later proof of a
  development, not only their own file's.
- `conversion?` cites the reflexivity of an argument that does not change
  inside the congruence line, as `mem_bi [eq_refl [], l1]`. It wrote a
  line stating `a = a` for each such argument.
- `conversion?` no longer writes a line for a step through a definition. The
  line check reads a term through its definition, so the next line of the
  proof spans the step: from `a + a = b` and `b = c`, `dbl a = c` is one
  transitivity line. It wrote `dbl a = a + a` by reflexivity and a
  transitivity line to join it before.
- `conversion?` writes shorter proofs. A rule is applied to the terms the
  proof has at that point; they used to be rewritten to a fixed form of
  each of the rule's variables first. Adding one and one as Church numerals
  took 266 lines and takes 30.
- In a theory with `@rewrite` rules, every line of a proof `conversion?`
  finds states its two sides with those rewrites carried out, and a step the
  line check does by itself does not get a line of its own. Only some lines
  were stated that way before.
- `conversion?` cites a line of the proof that already states a step,
  where it used to derive the step again. With `c: g ∘ f ∘ x = g ∘ f ∘ y`
  written, a proof passing from one side to the other cites `c`; it wrote
  `g = g` and a congruence line from `f ∘ x = f ∘ y` before.
- `conversion?` writes one congruence line where several arguments of a
  term change. From `a = b` and `c = d` it proves `a + c = b + d` by the
  congruence of `+` alone; it used to change one argument at a time, with
  a reflexivity line for the other and a transitivity line to join the
  two.
- `conversion?` proves an equation by joining its two sides before it
  tries to carry a hypothesis over to it. A hypothesis that is itself an
  equation becomes one step of that proof. Proofs of equations that
  follow from equations are shorter: one in the ring tests went from 55
  lines to 4.
- The `mac lane` web demo is rewritten. It now presents categories with
  arrows only, as Mac Lane does, and proves Lambek's lemma: the structure
  map of an initial algebra is an isomorphism, and so monic. The earlier
  pullback theory had an axiom that made every arrow monic.
- `abc search` reads the theory before the proofs once per run. It used to
  read it from the top of the file twice for every marker, and to check
  the whole file again at the end when the theory has holes. A run over
  81 markers of a 150 KB Lean0 file takes 6.5 s instead of 25 s; the
  results are the same.

### Fixed

- `auto?` no longer stops with an error when one of the branches it tries
  gathers more than 64 assumptions. It gives up that branch alone.
- `auto?` finds proofs of many steps. The search kept every goal it had
  proved on the call stack, so a proof of a few hundred goals stopped at
  the call-stack guard with "search cut short", and in the browser at
  less than a hundred. It now keeps them on the heap, where a proof of
  thousands of goals has room. Pelletier 34 is found again.
- `conversion?` could take minutes to write out a proof, or to give up on
  one, when the terms in it held the same part many times over. It
  compared that part again in every place it stood.
- `conversion?` finds more proofs. It could see that two terms were equal
  and still report that "a proof chain could not be extracted", mostly when
  the terms came to equal larger terms that hold them, as happens in rings
  and groups with equations for hypotheses. A proof now uses each equation
  only after the ones it rests on, so that no proof is circular.
- `conversion?` could take several gigabytes on a goal in a theory with
  `@compute` rules, such as a ring, and miss it. It takes a few hundred
  megabytes.
- A line is checked with the `@rewrite` rules for a term even where the
  term's `@congr` rule keeps its arguments from being rewritten, and the
  rest of the line is still rewritten around such a term. Both were
  refused with a dependency error: `[w := a w] (S w)` when that rule
  keeps `a` apart from `w`, although the rule for `[x := a] (S e)`
  applies, and any line that held such a term anywhere. The error is
  still reported when the line cannot be proved without it.
- `conversion?` proves a goal from a hypothesis in a theory with no
  `@congr` rule for the relation the chain ends in, such as `↔`. The
  proof never cites that rule, but writing the chain's last line asked
  the checker for a conversion that needs it, so a goal that is not an
  equation was missed, and an equation was proved by a longer route. A
  rewrite beneath an operator with no `@congr` rule is still reported as
  such.
- A missed `auto?` that did not search at all, or searched only for proofs
  of one step, says so and why. It used to report "0 candidate rules
  considered" in every such case: a slot whose goal holds a bound variable
  that a definition hides, and a slot the rest of its line leaves open on a
  line that could not be searched as a whole.
- `auto?` and `exact?` no longer lose proofs in a theory with a large
  `@vars` pool. The search set aside a variable for every name in the pool
  before it began, and with fifty or so names it ran out of the bound
  variables it needs for its own work, so proofs it should have found were
  missed with no reason given. A pool name now becomes a variable only
  when a proof uses it.
- A context member with a hole in it may repeat a member written out beside
  it, as `P _ , P i , A` may stand for `P i , A`. The line failed when the
  rest of the context left nothing over for that member.
- An error in an annotation is reported at that annotation. It was
  reported at the first `--|` line of the declaration, which could be a
  documentation line or another annotation, and for some errors at the
  declaration's name.
- `conversion?` no longer misses a line because an earlier line makes two
  of its terms equal. In a proof of `x = y` by way of `(g ∘ f) ∘ x = x`
  and `(g ∘ f) ∘ y = y`, the second of those was reported as "a proof
  chain could not be extracted" once the first was written, and so was
  `x = y` itself.
- `conversion?` cites a line that states `f a = f b` when `f` has no
  `@congr` rule and `a = b` is also known. It reported that the proof
  "rewrites under 'f', which has no @congr rule", although the line alone
  proves the step.
- `conversion?` writes proofs of equations between bound variables.
- `conversion?` no longer misses a goal beneath a binder when a rule that
  returns its own variable, such as `p ∧ p ↔ p`, applies to terms that
  hypotheses about the bound variable already make equal. It reported that
  the proof "rewrites under" the binder using an assumption about the
  bound variable, although the rule alone proves the step.
- A found proof of an equation ends at the step that proves it. It used
  to add a reflexivity line and a transitivity line that restated the goal.
- The code action on `?` no longer offers a rule whose premise would need a
  hole where a bound variable goes. It used to write lines such as
  `∃ _obj ?p`, which do not parse.
- The manual's first-order prelude lets `ex_intro`'s context mention the
  bound variable, as ∃-introduction allows. `∃ y (¬ P y)` now follows from
  `¬ P y`, and `auto?` finds such steps.
- The code action on `?` offers a rule whose context mentions the bound
  variable when the rule's `@freshen` renames it away, as the line check
  does. `all_intro` is offered on `¬ ∃ y (¬ P y) ⊢ ∀ y P y`.
- A line whose context holds a hole or unknown inside a member no longer
  depends on the order of the members. `ax` on `⊥ , ¬ ?a ⊢ ⊥` used to fail
  with "the visible parts of the statement do not match" and was not
  offered by `?`, while `¬ ?a , ⊥ ⊢ ⊥` was. Both now report the context as
  undetermined, and `?` offers `ax` for both.
- A theorem's errors are reported in source order. A failed line used to be
  reported after the open goals on the lines below it.
- A line that does not check no longer hides the code actions on the `?`
  lines below it. The `?` used to offer nothing, not even `sorry!`; the
  failed line now stands as written, as it does for the rest of the check.
- The code action on `?` offers a rule that must fill the goal's context
  when an unknown sits inside a part of the goal. `?Γg ⊢ ¬ ?a` was offered
  neither `ax` nor `imp_elim`, while `?Γh ⊢ ?a` was offered both; now
  `imp_elim` writes `?Γg2 ⊢ ?a1 → ¬ ?a` and `?Γh4 ⊢ ?a1`.
- A context the proof fixes only in part is written into its lines with one
  hole for its open parts. After `or_elim [n1, …]` with `n1: ¬∃y¬Py ⊢ …`,
  a line `?Γ , ¬ P y ⊢ ⊥` was checked, and offered by the code actions, as
  `¬ ∃ y (¬ P y) , _ctx , _ctx , ¬ P y ⊢ ⊥`, which fails because two holes
  could share the members out any way; it is now `¬ ∃ y (¬ P y) , _ctx ,
  ¬ P y ⊢ ⊥`. When `n1`'s context is `_`, the name stays as written.
- `auto?` and `exact?` on a line with holes no longer offer a proof that
  breaks another line. The search filled the holes as its own line needed:
  `auto?` on `?Γ ⊢ b` offered `ax` with `?Γ := b`, even when a later line
  citing it needed `?Γ` to be `a`. A proof is now checked in the whole proof
  first.
- Long chains of lines with holes compile in linear time again. In 0.0.20,
  4000 lines that each double the last through a definition took 7 s;
  they take 0.06 s.
- The code action on `?` no longer closes a premise with a fact that
  matches only one way of splitting the goal's context. `? [n1]` on
  `?Γh3 ⊢ P y` offered `or_elim [n1, l, …]`, citing a line `l` from another
  branch as its `P y` case, because the case context happened to be taken
  as empty; it now writes the case as a new goal `?Γh4 , P y ⊢ P y`. The
  other case's context is a new name too (`?Γi1 , ¬ P y ⊢ P y`), where it
  was the goal's whole context, also only one way of splitting it.
- A chain of lines built on an open goal no longer takes exponential time
  and memory. After `l1: $ _w $ by ?`, lines that each double the last
  show the open goal's hole twice as often each time: `auto?` on 24 such
  lines ran out of memory, and checking 1000 of them took 14 s. Both take
  about 30 ms, and 10 000 lines check in 1.5 s.
- `conversion?` could run for many minutes on a goal whose hypotheses
  state a term by way of itself, such as `a = (2 + a) + 1`, in a theory
  with `@compute` rules: each round of folding went over the whole graph
  again. Such a goal now gives up in under 2 s.

## [0.0.20] - 2026-11-27

### Added

- Open goals: a line written `by ?`, or a `?` in place of a premise, takes
  its goal as given, so the rest of the proof checks against it. `?` may
  cite the facts it will use (`? [l1, #2]`). The editor shows each open
  goal as a warning naming its goal, with hole tokens for the parts the line
  does not fix. A proof with an open goal does not compile; the CLI lists
  every open goal and how many remain. Unlike `sorry!`, no MMB is written.
  Each `?` among a line's premises gets its goal, including those after one
  the line fixes only in part (`or_elim [l1, ?, ?]`).
- A code action on `?` lists every rule whose conclusion matches the goal,
  ranked by how much the cited facts close. Applying one cites the
  hypotheses and earlier lines that state a premise exactly, leaves each
  other premise as a new `?`, and puts the cursor on the first of them. A
  concrete top-level goal also offers "Admit with sorry!".
- Rule completion writes the rule with one `?` per premise
  (`mp [?, ?]`), with a tab stop on each where the client takes snippets.
- Named unknowns: `--| @unknown ?` on a sort makes a longer token with that
  prefix (`?a`) a hole that keeps its identity across the lines of one
  proof. A name is solved from what the proof forces: the lines' statements
  and premises, explicit bindings, and the theorem's conclusion. A value it
  is not forced to have is never guessed; a name is otherwise bound by the
  first line that fills it, and a line that fills it differently is an
  error (`NamedUnknownConflict`). Names may appear in statements and in
  explicit bindings (`imp_intro (a := $ ?h $)`); a binding's binder must
  have the written shape (`HoleyBindingMismatch`). The editor hovers each
  name with its value, or with its shape so far ("Partly inferred
  expression"); an open goal's report shows what later lines fix of its
  names; and the apply-rule action names a rule variable the goal leaves
  open, so the premises that mention it share it.
  - The occurrences of a name in one line take one value. In an ACUI
    context the members holding names are paired with the context's
    (`G , ?a , ?b , ?a` against `G , p , p , q`), by a search that stops
    after 1,000,000 tries (`NamedUnknownPairingLimit`).
  - A name the proof forces only in part is checked with that part written
    in: `?f`, later split by an ∧-elimination giving `P u`, is checked as
    `P u ∧ _`, so a ∀-elimination with `@recover` can read its term off it.
  - A line citing a `@fallback` chain fixes names by the one rule of the
    chain that can check, or by the values all the rules that can check
    agree on.
  - A rule with `@view`, `@recover`, `@abstract` or `@fresh` fixes names by
    its own statement: a line `$ Γ ⊢ ?c $` cited as an ∃-elimination's
    minor premise takes the goal's conclusion, and one whose context is
    `R , ?h`, with the side context left out, fixes `?h` as the
    substituted formula.
  - An equation under a `@rewrite` head is solved by normal forms: a line
    `F a ∨ ?q` cited by an ∃- or ∀-introduction for `∃x (F x ∨ G x)` fixes
    `?q` and the witness. A rewrite that needs a value to avoid a variable
    (a vacuous substitution, or one pushed under a binder) does not fire on
    an unknown, unless it is the only rewrite that can take the term to
    the head the other side has: swapping `∀x ∀y P(x, y)` with two
    ∀-eliminations fixes the first one's term as avoiding `y`.
  - An equation under a definition unfolds it: a line `$ ?a ∉ 0 $` cited
    where a rule expects `¬ (c ∈ 0)` fixes `?a`.
  - A line that fails while it holds names the proof does not determine yet
    says so in a note on its error ("the proof does not determine ?h yet;
    this line may check once it does"). When the lines give the names
    values that disagree, the note names the first line by which they do
    and the two terms that could not be equal ("the lines up to l3 give the
    named unknowns values that disagree (v cannot equal u)").
  - A solved value is reported, and given to a rule variable by a binding
    that names it, with its substitutions carried out: a name solved as
    `[x := c] P(x, y)` reads `P(c, y)`, so a theory without a `@congr` rule
    for its substitution term still checks the rule the binding is on. A
    name whose only open part a substitution carries (`[x := ?t] P(x)`) is
    reported by that shape (`P ?t`).
  - The wasm compile result lists each theorem's names in `unknowns`
    (`[{theorem, name, value, partial}]`), as an open goal's report would
    print them, whether or not the compile succeeds. A name the lines
    equate with an earlier open name is listed with that name as its
    shape.
- Each note in the wasm compile result carries its `kind` and its fields
  (camelCase) beside the rendered message; a `names` field is a list
  (`{kind: "names_not_determined", names: ["?h"]}`).

### Changed

- Anonymous holes are solved with the named unknowns: every proof with a
  hole gets the pre-pass, and a line that cites a hole's line, a binding,
  or the theorem's conclusion (for the last line) may fix the hole before
  its line is checked. A last line `l1: $ _wff $ by exact?` now searches
  for the theorem's conclusion, and a line that used to fail because its
  own check left a hole open may now check. A hole the lines force only
  in part is checked with that shape written in, as a named unknown is.
  What the lines do not force is still filled by the line's own check, as
  before.
- Comparing expressions through definitions is deterministic: the later
  definition is unfolded and the two sides are matched, with no search
  over unfoldings. Lean0's block-heavy `model-fold` part, which took 507 s
  and 34.6 GB, checks in under 5 s.
- LSP completions report rules as Constant and terms and definitions as
  Constructor, not Method and Function, so editors that add call brackets
  by kind (blink.cmp) no longer write `imp()` or `mp [?](?)`.
- An `@relation` or `@acui` annotation that names a law or relation no
  statement declares is an error at the annotation
  (`UndeclaredAnnotationLaw`). Before, the name was accepted, and the
  conversions it should have allowed failed later with no hint why.
- A hole inside a member of an ACUI context (`wk _ctx`, `_wff → q`) is
  filled whatever order the rule's conclusion puts the members in: each
  such member is paired with a member it fits. Before, it was filled by
  position only. A context may still hold only one hole standing for whole
  members.
- In the editor, and in the report after a failed compile, a theorem or
  lemma whose proof fails stays in scope: later proofs that cite it are
  checked against its statement. Before, it was dropped, the lines citing
  it went unchecked, and every theorem built on it counted as failed. Only
  a statement that does not parse or register is dropped. So breaking or
  fixing one proof re-checks that proof alone, and costs what any other
  keystroke does: near the top of Lean0's `lean-tg`, 3.9 s before and
  0.23 s now.
- `abc lsp` keeps up with a large library. On the last file of a 126 MB
  library (Lean0's TG part), 0.0.19 held 7 GiB once it had published
  diagnostics, took 17 s to check each edit, and ran out of memory on
  every outline request after about 250 s with a 20 GB limit. Now that
  file's own diagnostics
  appear after 1.1 s and the whole check, its imports included, takes
  29 s; a keystroke there is checked in 0.33 s, and the first hover,
  outline or code action after opening it takes 0.8 s, the first
  completion 1.2 s. What changed:
  - Each theorem's and lemma's memory is freed once it is checked, as a
    compile does.
  - The open files' proofs are checked first and their diagnostics
    published, then the libraries they import. With a client that shows
    work-done progress, a check that runs longer than a second reports the
    file it is in and how much of the proof text it has done.
  - Requests are answered while a check runs: the check stops after the
    proof it is at and goes on from there. A hover on a hole, or "Fill in
    the holes", on a proof not checked yet checks that proof alone.
  - The server checks once typing pauses, stops a check that newer text
    has made stale, and does not run a request the editor has cancelled.
  - An edit checks again only the proofs whose result it could change, and
    a library's proofs are checked once for all the open files whose
    imports begin the same way. Editing a comment between the statements
    of a `.mm0` file checks no proof again.
  - A request indexes only the proof it looks into. References and rename
    index only the proofs that could mention the name and list their
    results in file order; highlights read only the file asked about.
  - Code actions and rule completion read only the proof under the cursor
    and no longer check the lemmas before it again. The unpack action
    checks only the proof it rewrites, and is offered whether or not
    another proof has an error. A holey line's filled form is checked only
    when code actions are asked for on that line.
  - Open files that import the same library share one copy of each of its
    files, and the parses behind the navigation index are freed once it is
    built.
  - A file whose diagnostics pass the most the server publishes (256 errors
    or 32 warnings) no longer has a proof checked again at every key.
  - An `auto?`, `exact?` or `conversion?` left in a proof no longer makes
    each edit parse every proof of the file and its libraries to find it.

### Fixed

- A line that states a member beside a context hole (`_ctx , p ⊢ …`) checks
  when the rule lists that member in another position, or repeats it. The
  same holds for a named unknown the proof has given such a shape.
- A line with a hole beside a visible part, such as `F a ∧ _wff` checked
  by a `@view`/`@recover` ∀-elimination, failed: the view's conclusion
  did not match it, and `@recover` could not read its target through the
  hole. The target is now read off the visible parts (`a` from `F a`), so
  such a line checks and the hole is filled.
- ∀I without a `@view` (`$ g ⊢ [x/a] p $ > $ g , d ⊢ A. x p $`) failed
  unless `x` and `p` were given, although the conclusion fixes them and the
  premise then fixes `a`, as `docs/view_recover.md` describes. Reading `a`
  off the premise stopped on the still unknown `a`, and the side context `d`
  matched only when the line's context had exactly one member beside `g`.
  `d` now takes whatever the line's context holds besides `g`, the empty
  context included.
- A line that needs a fact converted along a relation declared with `_`
  for its transport failed with "unexpected internal error". It is now
  `MissingTransport`, naming the sort whose `@relation` lacks the rule.
- `abc compile` frees each theorem's and lemma's memory once its MMB
  records are written, so memory follows the largest proof rather than the
  sum of all of them. Lean0's whole TG library (about 5,300 lemmas), killed
  at 55 GB before, compiles in 3.9 GiB.
- When a compile failed, the pass that collects every error checked all
  the proofs again, imports included, while keeping every proof's memory,
  so one bad line late in a large library could exhaust memory and report
  "ran out of memory" in an unrelated theorem. That pass now frees each
  theorem's and lemma's memory as a compile does.
- `auto?` and `exact?` free each step's records when the step returns: one
  Cardano goal fell from 1.1 GiB to 30 MiB.
- The search budget charges the work of matching large contexts, so a
  default miss on Cardano ends in under 3 s instead of 5.
- Code actions that print a statement wrote `(p ∧ q)` without spaces in
  a theory that does not declare `(` and `)` as delimiters, which read back
  as the token `(p` and failed to parse. The parentheses are now spaced
  unless the theory declares them as delimiters.
- The verifier and `abc` skipped a `.mm0` statement led by `local`, `pub`,
  `input` or `output`, so they accepted specs that mm0-c rejects. They now
  reject it as an unexpected keyword, as mm0-c does: `local` and `pub` are
  MM1 modifiers, and neither verifier supports `input` or `output`.

### Removed

- `apply?`: open goals replace it. Its action listed rules as
  `rule [ref1, ref2]`, which was not a valid line; the action on `?` writes
  one.

## [0.0.19] - 2026-11-09

### Added

- `auto?` and `exact?` run on a new search core, which replaces the
  generation search. It leaves a quantifier witness it has not chosen as an
  unknown shared by the whole proof and fills it in by unification when a
  later step needs a particular term. A premise variable a rule's
  conclusion leaves open (the middle formula of a transitivity rule, the
  antecedent of modus ponens) is such an unknown too, chosen by a
  hypothesis, an axiom or a rule whose conclusion fixes it, or read off a
  hypothesis one rule away: a rule with no such unknowns of its own may
  leave one to premises that hypotheses close (`R x ?b` by way of
  `S x ?b`), but never to a premise that is the bare unknown, which any
  hypothesis would close. A rule's premises that hypotheses might close go
  first and guess the unknowns they share with the others; when the
  guesses fail, a premise no hypothesis closes that holds all of those
  unknowns goes first instead, so a rule can fix them (`b = a` from
  `a = b` by modus ponens for `⇔`, whose antecedent `a = a` no hypothesis
  states). Where a rule's conclusion gives an unknown structure with parts
  nothing in the goal fixes, those parts become unknowns of their own for
  the rule's premises to fix from hypotheses (`syl`'s middle formula
  against `a2i`'s `(a → b) → (a → c)`); a bound variable among them is a
  fresh variable, named once the proof needs it (the `f` of
  `λ f. f · p · q` in a definition's equation stated as a rule), and an
  eigenvariable may take a name an argument binds where the rule's
  `@freshen` renames it there, as the checker allows.
- The search core unfolds a definition in a goal or hypothesis where a
  rule needs what the definition stands for, with the definition's hidden
  bound variables named once the proof needs them (from the sort's `@vars`
  pool, then the theorem's own bound variables), and named apart where two
  uses of the definition need different ones (a Church numeral's type at
  two instances). It tries a goal in its `@rewrite` normal form too, so an
  induction rule's premise stated as a substitution meets the facts for
  what it reduces to. A rule whose conclusion states a substitution (an
  eliminator's type `[k/n] C`) meets the goal's normal form once the rest
  of the conclusion has fixed it, and a variable that occurs only inside
  the substitution is chosen by a hypothesis or a premise's proof, as for
  modus ponens. A substitution of a witness still unknown (`all_elim`'s
  `[x/t] p`) meets the goal in the form it reduces to with the witness as
  a fresh variable, which fixes the witness where the goal says what it
  is. A rule whose conclusion is nothing but such a substitution (a
  Hilbert-style `ax_inst`, `∀ x p > [x/t] p`) is tried on every goal of
  its sort, since what it reduces to may have any head. A rule's
  conclusion gives an unknown the structure the rest of the conclusion
  fixes (`R a (f a)` against `R C ?t` makes the witness `f C`), and never
  structure nothing fixes.
- A rule joining several contexts (`or_elim`'s `G , H , K ⊢ r`) splits the
  goal's context between its premises without enumerating splits: a
  hypothesis fixes the part of the premise it proves, and a premise proved
  by rules gets what the other parts leave or the whole context. Where the
  context holds a bound variable a rule has not named yet (`dvd_elim`'s
  `k` in `y = x * k`), the hypothesis that proves a part names it; one
  whose context holds a member that matches nothing in the goal's is not
  tried. A context that is a sequence (`martin_lof`'s, an `@acui`
  combiner with neither commutativity nor idempotence) is matched in
  order, so `g , x : A` takes the last entry as `x : A`. A premise that is
  the goal again once the part of the context it receives is filled in
  (weakening's `g ⊢ a`, given the whole context) is cut there, so an
  unprovable goal under such a rule ends at once instead of stacking the
  rule until the budget runs out.
- Besides the hypotheses, the search core closes goals with the facts the
  `@auto forward` pass derives from them. A rule whose `@view` works a binder out
  with `@abstract` (Leibniz replacement, `eq_replace`) is searched as its
  view: once the premises' proofs fix the equation and the formula to
  rewrite, the core works the context out from both sides, with a fresh
  variable for the hole.
- A goal with proof holes is searched with each hole as an unknown the
  proof fills, any way that makes the line check: where a rule gives a
  hole structure (`t_lam`'s type `A → B`), the parts nothing fixes yet are
  unknowns the premises' rules fix, so a typing goal `g ⊢ t : _ty` gets
  its type; a context hole is split between a rule's contexts
  (`iff_intro`'s `G , H`), takes whatever members the proof needs (an `ax`
  step may put its formula there), and a part nothing fills is empty.
- The search core keeps MM0's dependency conditions on the proofs it
  builds, including for theorem variables declared to depend on a bound
  variable, so the checker rejects few of them; where a rule declares
  `@freshen` for an argument that holds the bound variable, the core
  leaves the renaming to the checker. It does not search the same goal
  twice at the same depth where it can tell the outcome: a goal that holds
  part of a split context and fails is remembered with what the split
  leaves it, and a goal whose every proof only fixed its own unknowns, each
  rejected by the rest of the proof, keeps those proofs and hands them out
  again in the same order.
- `@auto bridge`: `auto?` applies a rule annotated this way with its
  premises closed only by hypotheses and forward-derived facts, never by a
  sub-search. Weakening is the intended case: searched through, it
  enumerates which context members to forget; as a bridge it costs one
  lookup and still closes a goal from a fact stated for a smaller context.
  The rule must have a hypothesis.
- A failed `auto?` reports when some branch needed a variable and found
  every name of the sort's `@vars` pool in use there, with the pool's size.
  No limit reaches such a branch, so the report used to blame only the
  limits.

### Changed

- `auto?` and `exact?` have no generation search behind the search core,
  and with it go the `nodes:` and `fuel:` parameters of `auto?` (`nodes:`
  on `conversion?` stays), the `phase`, `phase_name` and `rules` fields of
  `abc search --json`, and the rules `-vv` listed as tried most. On the
  depth benchmarks (each release on its own bench theories) `auto?` finds
  2,705 proofs to 0.0.18's 2,336 and 524 of 706 theorems whole to 462,
  and on the breadth benchmark it finds all 4,548 lines (0.0.18: 4,546),
  in under half the time per line. A goal under an `@acui` combiner that
  is idempotent but not commutative is not searched. Some proofs the
  generation search found are gone: two eliminations in a row from a
  hypothesis with no `@auto forward` (`x ⊢ c` from `x ⊢ a ∧ (b ∧ c)`),
  which `@auto forward` reaches; a step under an idempotent context that
  keeps the formula it takes apart beside its parts
  (`g , a ∧ b ⊢ c` from `g , a ∧ b , a , b ⊢ c`); and 72 of the depth
  benchmark's proofs (of 36 theorems, among them four `martin_lof`
  lemmas and `hoare`'s `countdown`), all of which now run out of
  the default budget.
- `@auto backward` is removed. The search core applies every rule, and
  leaves a binder the goal does not fix as an unknown whether or not the
  rule is annotated, so the annotation no longer changed anything. A
  `--| @auto backward` line is now an error (`@auto` expects one mode:
  forward, eager or bridge); delete it.
- `@auto trigger` is removed. Its seeds, axiom instances such as `p ⊢ p`
  taken from the goal's subterms, gave the search core nothing its rules
  with no premises do not already give, and reached it only through the
  facts `@auto forward` joined them into. On the bench theories, removing
  them loses no proof, finds the same Pelletier problems with fewer ticks,
  and puts the direct proof first on 6 lines where a seed had put a detour
  ahead of it. A `--| @auto trigger` line is now an error; delete it.
- The work budget counts the search core's matching, comparing and term
  walks, and its default is 2.3 units instead of 6.3, so a search still
  stops after about 3 seconds at the default: the slowest on the depth
  benchmarks takes 2.9 s (2.2 s in 0.0.18). A search that misses now
  usually spends its whole budget first, and the miss report suggests the
  `budget:` to retry with.
- `auto?` has no depth limit by default. The search core deepens until it
  finds a proof, the work budget runs out, or a pass reaches no goal the
  limit stops, since a deeper pass could then find nothing. `depth:` still
  sets a limit. A search that used to stop at depth 6 may now use its whole
  budget before it misses.
- When the search core has tried everything at every depth without finding
  a proof, and no limit cut it short, it searches once more with fewer
  limits on the unknowns a rule leaves to its premises: a premise holding
  one may then be proved by rules as well as hypotheses, and a rule with
  unknowns of its own may leave one to its premises too. This finds typing
  derivations whose unknown type comes from a rule, such as those for
  Church lists and numerals in `reynolds`. A goal with no proof can then
  use the whole budget.
- A failed `auto?` reports how the search ended. A search that tried
  everything at every depth says so and suggests no retry, since no limit
  hid a proof from it; one that reached the call's depth limit, or spent
  the budget at it, suggests more depth along with more budget; and one the
  call-stack guard stopped says so.
- `exact?` still proves the goal with one rule, and may now close that
  rule's premises with rules that have no premises of their own (`and_intro
  [#1, true_intro []]`) as well as with references. It meets a rule whose
  conclusion is a definition that unfolds to the goal, and a definition that
  drops one of its arguments in its body is compared unfolded. Proofs come
  fewest nested steps first, then in the order the theory declares their
  rules. A quantifier rule whose `@view` instance has no syntactic form, a
  schematic formula that may depend on the bound variable (`p: wff x` in
  `ex_intro`'s `[x/t] p`), takes its premise from a hypothesis or axiom, and
  the witness is read off it as the checker reads the rule's `@recover`. So
  is a witness whose formula a premise fixes rather than the conclusion
  (`ex_elim_sub`'s `u`, read off its second premise once the first, `∃ x p`,
  is proved). On the breadth benchmark `exact?` finds 4,530 of 4,548 lines
  to 0.0.18's 4,523 (the 2 it no longer finds are `martin_lof` lines `auto?`
  finds), gives the expected proof first on 24 more, and its slowest call
  drops from 60 ms to 5 ms. `auto?` tries one-step proofs before it deepens,
  and no longer runs a separate direct pass first. The `exact?` miss report
  says how many references were in reach.
- A search reuses the memory it frees instead of holding all of it until it
  returns, so its peak memory no longer grows with the work it does. On the
  natural-deduction Pelletier battery the largest search peaks at 188 MB,
  where 0.0.18's peaked at 643 MB.
- A theorem's or axiom's bound variable named only in dependency lists
  (`{k: set} (G: hyps k)` with no `k` in any hypothesis or the
  conclusion) is now reported as an unused parameter. Such a variable is
  idle, and inference can never determine it, so every use had to name
  it.
- `@auto eager` accepts a premise-only bound binder that no other binder
  may depend on, the fresh eigenvariable of a rule such as
  `all_intro {x y} (g: ctx x) (p: wff x): g ⊢ [x/y] p > g ⊢ ∀ x p`, and
  `auto?` applies `@view` rules whose `@recover` target is such a binder,
  naming it from the `@vars` pool or after a reference that uses it.
- The `nd_fol` bench fixture states its quantifier rules with a fresh
  eigenvariable, as above; decomposes a negated assumption on the left, with
  one eager rule per connective (`¬ ¬`, `¬ ∨`, `¬ →`, `¬ ∧`, `¬ ↔`, and `¬
  ∀` and `¬ ∃` turned into `∃ ¬` and `∀ ¬`) and `contra_left` to close on a
  negated atom, instead of switching the goal with `not_left`, which
  reopened a `∃` under `¬ ¬` on every round; gains `imp_case_left`, the
  classical left rule for `→` as an eager case split, next to the
  intuitionistic `imp_left`; makes `bi_left` a classical case split; adds
  `or_right_l` and a `@congr` for `↔`; and grows its `@vars` pool from six
  names to nine (`z1 z2 z3`, after the six it had). Its bench rows stay
  57/57, and the natural-deduction Pelletier battery goes from 17 to 46 of
  48 problems (each release on its own `nd_fol`), in a quarter of the wall
  time.
- An `@abstract` rule over a substitution term (`eq_replace` on a schematic
  formula) needs the substitution composition law as a `@rewrite`, so that
  `[x/a] [z/x] p` meets `[z/a] p`; `docs/view_recover.md` now says so, and
  the `zermelo` example adds it (`sb_f_comp`).

### Fixed

- Inferring the binders of a rule that spreads a context over many binders
  could take minutes when the `@acui` combiner had no unit law, as in a
  theory whose unit axiom does not parse yet. The ways to fill them are now
  counted rather than listed.
- `mm0-zig` rejected a certificate whose proof stream runs past 4 GiB,
  usually with `TruncatedCommand`, though the format allows it and `mm0-c`
  accepts it. Positions in the proof and unify streams are now 64-bit on
  64-bit hosts. The header and the term and theorem tables still hold 32-bit
  pointers, as the format requires, so table data has to start below 4 GiB.
- `mm0-zig` accepted a certificate whose proof stream ended on a command
  with a data field, where the format wants the single byte `0x00` and
  `mm0-c` rejects it. It now reports `UnknownStatement`.
- A name followed by a character no name can hold reported a duplicate
  name when the part before that character was already declared
  (`theorem ax1'` in a file with `ax1`). It now reports the unexpected
  character, as it does for a name not yet declared.
- `@freshen`'s failure notes named the blocker by the rule's formal name,
  which the chosen replacement can share ("blocker binder: x", "replacement
  binder: x"). They now name the variable the blocker was assigned, and
  show the rewritten target, where the step the theory could not take is
  visible (`∃ x (x ∊ u ∧ (⟦ v / x ⟧ ⟨ u , v ⟩) ∈ A)`).
- An inline sub-proof got no expected goal from its parent when the
  parent's conclusion matched the line only with a definition unfolded:
  with `def n1: nat = $ s z $`, `lookup_s [lookup_z [lift1 []], lift1 []]`
  over a line that writes `n1` where `lookup_s` has `s n` failed with
  "missing binder: i". The parent's goal is now read through
  definitions, and the holes a parent leaves in its children's goals
  (for the variables it cannot fix) match anything.
- An inference failure named the first rule variable the line did not
  give, often one the statement determines: `first unsolved binder: u`
  for a lemma whose `k` occurs nowhere in its statement. When every
  reading of the line leaves a variable open, the error now names that
  variable (`missing binder: k`) with the bindings the readings agree
  on, and a failure where no reading matches names none.
- An inference failure on a rule whose premise holds a term with
  `@rewrite` rules (`G ⇒ [x/t] p`) said that no way of filling in the
  rule's variables makes them match. Inference reads such a premise in
  one rewritten form only, so that was not shown; the error now says
  that a `@view` annotation may be required to infer the variables.
- A line that compares expressions through definitions could take
  minutes, or never finish, when the comparison failed
  (`⟦ x / t ⟧ (cgr y (nmul y A)) ≐ cgr y (nmul y A)`). The matcher
  remembered a failed comparison only for the exact match state it
  failed in, and every definition it unfolded added hidden variables to
  that state, so it repeated the same comparisons exponentially often.
  It now remembers the failure for the part of the state the comparison
  can reach. A set-theory library whose lines took up to minutes each
  now compiles in under a second.
- A definition could be read as another one with the same body: `d2 f`
  became `d1 f` when an alpha-equivalent `d1`, or a proof-local
  definition with the same body, was declared first. Converting back
  then needed a fresh `@vars` name ("hidden def witness needed a fresh
  @vars token") or a `@congr` rule for the other definition. An
  expression headed by a definition now keeps it.
- A rule variable's value was folded into any definition whose body it
  matched, including one the line never mentions, so declaring a
  definition could break lines that did not use it. With a 0-ary
  `def n1: nat = $ s z $`, `s z` came back as `n1`, and an inline sub-proof
  written for `s z` could not infer its variables. With
  `def sn (a: nat): nat = $ s a $`, `G ⇒ enc_nat (s nz) = …` by `eq_refl`
  failed, since no `@rewrite` rule takes `enc_nat (sn nz)` apart. With
  `def rr (a b: mor): mor = $ k1 o (a o b) $`, an `all_elim` line whose
  `@view` read `p` as `k1 o (a o x) ~ f` handed the rule `rr a x ~ f`,
  which no substitution rule pushes `[x/w]` through. A value is now never
  folded: it is the expression the line has there, in its `@rewrite`
  normal form. Lines also check faster without the fold: in a theory with
  74 definitions of the same shape, a line spent about 150 ms trying each
  one, and now takes under a millisecond. A line that the fold let through only by hiding a variable
  in a definition's dummy now meets MM0's dependency check: `all_elim` at
  `x := b` on a context written `A. a A. b …`, which mentions `b`, is
  refused, and an `@freshen` on the rule renames the context apart
  instead.
- A suggestion could keep every binding it was found with when the
  checker, left to infer one, chose the binding's `@rewrite` normal form
  and could not convert the line back. Trimming now counts an inferred
  binding as the search's only when the two differ by `@acui` laws.
- `@rewrite` rules that keep growing an expression, such as
  `(f o g) o h ~ f o (g o h) o (g o h)`, could make a line take minutes,
  or crash the compiler, where a `@view` or `@recover` rule matched
  through them. A rule that would take a normalization past 1000 rewrite
  steps is now an error that names it, as a rule that rewrites an
  expression back to itself already was; such a line used to fail with a
  mismatch at best.
- The verifier accepted a `.mm0` file that declared a term, definition,
  axiom or theorem name twice, which mm0-c rejects; a second term with
  the same name silently replaced the first, and `abc` compiled it. Each
  name is now declared once among terms and definitions and once among
  axioms and theorems. A term and an axiom may still share a name, as in
  mm0-c and mm0-rs. A `.mm0` term named like an earlier proof-local
  definition is now rejected too, as a theorem named like an earlier
  lemma already was.
- A sum holding two or more definitions whose bodies are sums was not
  matched against its expansion when the sum sat inside a product:
  `(3 + 3) * 0` and `(1 + 1 + 1 + 1 + 1 + 1) * 0` were refused with
  `def three = 1 + 1 + 1`, though `3 + 3` alone matched. A member of a
  commutative bag that is itself a bag of another combiner is now compared
  as a bag, as it is anywhere else.
- Normalization could lift a rewrite through a `@congr` rule whose
  dependencies forbid that instance, as when rewriting under
  `lam x (f x) n` in the domain of an `all x` that may not mention `x`.
  The line was then refused with a dependency violation, even when
  unfolding a definition proved it without that step. Such a step now
  rules out only the normalization that needs it, and the next way of
  comparing the two sides is tried; the violation is reported if none
  succeeds.
- `conversion?` could write a `@congr` step whose dependencies forbid it,
  so the proof it found then failed to compile. With the lambda calculus's
  `sb_congr`, a `beta` step left `[g := [m := λ g. …] f] …`, and the chain
  then rewrote inside it. The search now only lifts a step through a
  congruence the rule allows. Where a rule step would leave such a term,
  it cites a form that keeps the chain open, such as `f` in place of
  `[m := …] f`. Reordering a commutative sum inside such a term
  (`[x := x + a] e` against `[x := a + x] e`) is refused too, since no
  congruence reaches it. When such a refusal is why `conversion?` misses,
  its failure report names the `@congr` rule and the argument it keeps
  apart from the variable. Such a restriction is rarely needed: an
  argument the term itself places outside the binder, like `sb`'s
  replacement, reads the variable from outside, so letting the rule's
  argument depend on it is sound.
- The manual's lambda calculus cells used an `sb_congr` whose replacement
  may not mention the substituted variable, unlike the one the chapter
  shows, so `conversion?` could not rewrite inside `[x := x + a] e`. The
  cells now use the chapter's rule. The `reynolds` example's
  `sb_ty_congr` is relaxed the same way.
- `@auto forward` never fired a rule whose context binder is shared between a
  derived fact and a hypothesis once the context had three or more members:
  derived facts are stored in their `@acui` normal form and hypotheses as
  written, so the two values of the binder differed. A bound binder now
  accepts any value with the same `@acui` form.
- Inference could fix a rule variable from a premise before the conclusion
  did, and wrongly, when a `@rewrite` rule needs its argument free of a
  bound variable: against `[x/z] p ↔ p`, an unknown `p: fml x` was taken to
  be independent of `x`. The line then failed, though the conclusion fixes
  every variable. An unknown variable may now depend on whatever its rule
  lets it, so the premise waits for the conclusion. A witness that occurs
  only under a substitution is read off the normal form too
  (`[x/t] (P x)` against `P y` gives `t := y`), so such a rule needs no
  `@view` to find it. `docs/view_recover.md` and the manual now give views
  the job of choices a line does not force: a vacuous witness, a fresh
  variable, a one-hole context.
- A premise that matches only in its `@rewrite` normal form could fail even
  with its variables given. `G , u ∊ A ⇒ (⟦ x / u ⟧ B) = (⟦ x / u ⟧ D)`,
  cited as `⋃ (⟦ x / u ⟧ B) = ⋃ (⟦ x / u ⟧ D)`, was compared before the
  conclusion fixed `x`, the comparison failed and left a wrong `G` behind,
  and the conclusion then failed too. A failed comparison now leaves no
  bindings behind, and what a part's literal structure forces is bound
  first, so the normal forms are compared with it.
- A premise holding a definition applied to variables
  (`∀ y ∀ w (ra_add y z w ∈ lrel)`) did not match a rule's pattern once the
  definition was unfolded, where the pattern meets one of its arguments
  (`[x/z] p`'s `z`), so the line needed `p` given. A pattern now matches an
  argument the unfolding leaves in place.
- A `@view` that reads variables off a definition with many hidden
  variables could fail with "theorem exceeded the 55 tracked
  bound-variable dependency slots" unless they were given, though the
  proof needs no new variable. Such a premise is now matched after the
  conclusion.
- `@recover` and `@abstract` cut their comparison through definitions off
  at a depth of 32, so a line that wrote a definition folded where the
  reference wrote its body failed once the definition held a deep enough
  chain of definitions, with a message that the hole was missing from the
  pattern. The two sides are now compared together and a definition is
  unfolded only where they differ, with no limit. The message for a hole
  with no value now says that no value of it makes the pattern match the
  source.
- Comparing numerals written as nested definitions could take seconds,
  about eight times longer for each level: `ax` against a context holding
  `x = ⟨ k6 , ∅ ⟩` and `x = ⟨ k7 , ∅ ⟩` took 12.7 s. A pair with no common
  form is now remembered, and the line takes 0.03 s.

## [0.0.18] - 2026-10-17

### Added

- Rename in the language server. Renaming a sort, term, definition, rule,
  lemma, proof line, variable or named hypothesis changes every use of it,
  in the `.mm0` and `.auf` files of the theory and in the files they
  import, annotations such as `@relation`, `@acui` and `@view` included.
  A notation's tokens are left as they are. A new name that is already in
  use, or a keyword, is refused. So is a rename while part of the theory
  does not parse, since a use the editor cannot read would be missed, and
  a rename of a name declared twice, since its uses cannot be told
  apart. Files outside the theory that import a renamed file are not
  changed.
- The language server highlights the other uses of the name under the
  cursor.
- Find references, go to definition and hover reach names the editor used
  to skip: the rules, terms, sorts and variables an annotation names, the
  variables of a `@view` and its patterns, dependencies such as the `x` of
  `(p: wff x)`, the term of a `coercion`, the sorts of a notation's
  variables, and named hypotheses where they are declared.

### Fixed

- A `@view` rule whose premise does not match no longer tries every way of
  reading the premise's `@acui` bag before it fails. A wrong instance in a
  truth tree step writing several instances of a `∀` row, on a branch of
  9 rows, took 2.6 seconds and 3 GB of memory before failing, and ran out
  of memory on longer branches; it now fails in about 10 ms whatever the
  branch length. The statement is matched before the premise, and a
  reading of the premise whose row is no instance of a `@recover` pattern
  is dropped as it is made.
- `@recover` binds an instance when the pattern does not mention the hole,
  as in a `∀ x F a` row instantiated as `F a`. Where it used to bind the
  hole itself, whatever its sort, and fail with a sort mismatch, it now
  lifts the hole through the coercions to the target's sort when the
  target may mention it, and otherwise takes a fresh variable from the
  hole sort's `@vars` pool. When the pattern depends on the hole without
  mentioning it, and the target may not mention the hole, the target is
  reported as a missing binder.
- A tab or carriage return outside a comment in a `.mm0` file is now an
  error in the verifier, the compiler and the editor. The MM0 spec allows
  only spaces and newlines as whitespace, and mm0-c rejects the others,
  but they used to be accepted, so a spec with a tab or CRLF line endings
  would compile and verify here and then fail in mm0-c. A tab in a comment,
  including an annotation, is still fine. A NUL byte is an error anywhere
  in a `.mm0` file, even in a comment, since mm0-c refuses one. The same
  rule holds for a notation item in a `.auf` file, which is written in MM0
  syntax.
- A line with a hole that cannot match its rule, such as
  `$ p , p -> p -> q |- _wff -> q $ by ax []` over an `@acui` context,
  now gets the usual "visible parts do not match" error. It used to fail
  with an internal error when a rule variable met a subterm with a hole
  below its head, and the editor showed nothing.
- Binder lists in a `.mm0` file are now checked the way mm0-c checks them,
  in the verifier, the compiler and the editor. A dependency such as the
  `x` in `(p: wff x)` must name a bound variable declared earlier, and a
  binder name may be used only once per statement; a misspelt or regular
  variable in a dependency list used to be dropped without a word. A
  `notation` statement's binder and return types must match its term's
  declaration exactly, where they used to be read and ignored.
- Splitting a context made with an `@acui` combiner that has no idempotence
  law (`@acui assoc comm unit _`) between a rule's variables no longer
  tries every split first. A truth tree step's `unfocus`, whose
  `focus (Γ ; Δ) at Δ` premise fixes Δ, took 2.2 seconds and 777 MB on a
  19-row branch when Δ came first, and ran out of memory at 22 rows; it now
  takes a few milliseconds at any length. Such a context is now split the
  way an idempotent one is: each member's possible places come from what
  is already known about each variable, and splits that nothing else can
  tell apart are counted without being listed.
- A context variable left with the rest of an `@acui` context, such as Γ
  in a truth tree step's `focus (Γ ; Δ) at Δ`, now keeps the members in
  the order and grouping the line wrote them. It used to be rebuilt in a
  sorted order, so the proof re-sorted the whole branch: a `done` on a
  240-row branch whose rows were not in that order wrote an 840 KB proof,
  and a `∧` step 1.5 MB. Both now take 55–70 KB, as they do when the rows
  happen to be sorted. When a line leaves open which member a rule takes,
  as in `$ _wff $ by imp_intro [l6]` over a two-member context, the last
  member as written is the one taken, where it used to be the last in the
  sorted order.
- A rule whose `@acui` context argument names two or more members, such as
  `done (Γ ; φ ; ψ) (φ ∧ ψ)`, no longer splits the context before the
  arguments that fix those members. Checking such a `done` on a 240-row
  branch took a second, where the same rule with its arguments in the
  other order took 15 ms; both now take about 20 ms. The context argument
  is matched after the others whenever more than one of its members is
  still unknown.
- A context given by a def, such as a branch `tree_b t1 t2` that names its
  rows once, now matches a rule's context pattern. `done_or_r`, whose
  conclusion is `tdone_r (φ ∨ ψ) (Γ ; φ)`, failed against
  `tdone_r (F t1 ∨ A) (tree_b t1 t2)`, because inference read the def as a
  single member of the context. A def member is still read whole first,
  and is opened into its body's members when no solution reads it whole.
  The proof of such a line now moves only the members out of place, as it
  does for a context written out: on a 240-row branch it is 59 KB and takes
  40 ms, where it was 8.9 MB with the context's members sorted, too large
  for verifiers' default heap.
- A `@view` rule now reads the row its `@recover` names wherever it stands
  in the context. With the view `tdone_tm (∀ x φ) t (Γ ; ψ)` and
  `@recover t ψ φ x`, the line `tdone_tm (∀ x F x) a1 (∀ x F x ; F a1 ; F a2)`
  failed with "proof line assertion does not match the rule conclusion":
  the view took the last row, `F a2`, as `ψ`, and `@recover` never looked
  at it because the statement had already given `t`. `@recover` now checks
  a target that is already bound, so the view takes the row that reads
  back at `a1`. A line with no such row fails with a recover conflict.
- A rule whose context holds a member that rewrites, such as `done_all`'s
  `Γ ; {x/t} φ`, no longer has its proof sort both contexts. The proof
  normalizes each member where it stands and moves only the members out of
  place. On a 241-row branch the proof of such a `done` was 4.8 MB, too
  large for verifiers' default heap; it is now 55 KB, and takes 13 ms
  rather than 270 ms.
- A context variable left with the rest of an `@acui` context now keeps
  each copy of a row the branch holds twice where the line writes it. The
  second copy used to go next to the first, so the proof moved it across
  the whole branch: an `unfocus` on a 121-row branch with 8 rows written
  twice wrote a 197 KB proof, and now writes 47 KB, as it does when every
  row is distinct.
- A context variable read off a normal form, as when a rule's context
  holds a member that rewrites inside another term (`Γ ; chkᵢ (∀ x φ)
  ({x / t} φ)`), now keeps the members in the order the line wrote them.
  It used to come out sorted, and the proof re-sorted the branch: such a
  line on a 121-row branch wrote a 232 KB proof, and now writes 45 KB, the
  same as with Γ given. Proofs across the test corpus are up to 19%
  smaller.
- A `@view` rule now hands its rule the context it read from the line in
  the line's order. It used to hand over the context sorted, so the proof
  re-sorted the branch: a truth tree `∀` step `tb_all1` on a 161-row
  branch wrote a 54 KB proof where the same step without a `@view` wrote
  38 KB; both now write 38 KB, with or without `ga` given.
- The same holds when the line writes the step's new members in another
  order than the `@view` does. The context the view read from the line
  was read again, sorted, from the premise: a `tb_all1` line on a 121-row
  branch whose premise writes the instance before its mark wrote a 418 KB
  proof, and now writes 47 KB, the same as with `ga` given.
- A line whose rule fails before its `@fallback` no longer sorts the
  line's contexts first. With `ga` given, `tb_imp_r` on a 241-row branch
  whose cited lines suit `tb_imp_l` took 960 ms to fail over, against
  12 ms for naming `tb_imp_l`; it now takes 23 ms. Converting a cited line
  to a premise it cannot meet, and showing why in the failure's notes,
  each normalized both sides with a proof before finding no match. Both
  now find it without one.

## [0.0.17] - 2026-10-14

### Changed

- A theorem is checked to the end past a line that fails. The line's
  statement is taken as written, so the lines after it are checked
  against it, and every failed line is reported, along with a last line
  that does not prove the conclusion. This holds in the editor and in the
  npm packages' diagnostics, and `abc compile` now reports every failure
  in the unit rather than only the first. A line whose statement does not
  parse leaves the lines that cite it unchecked.
- A diagnostic for a cited premise that doesn't match its rule
  hypothesis says which premise it was (`premise: 2`), and the npm
  packages report it as `detail.premise`, with the theorem hypothesis it
  cited, if any, as `detail.index` or `detail.name`.
- Proofs over `@acui` bags are smaller, most of all when lines restate
  a long context. Two statements whose bags hold the same members in
  another order are proved equal by moving the members out of place,
  rather than by sorting both sides; and a rule argument inferred up to
  member order keeps the order it was written in rather than the sorted
  one. Across the proof-case fixtures the compiled proofs are about 8%
  smaller than with 0.0.16 (`tait` 46%).
- `exact?` and `auto?` rule out more candidates over `@acui` bags before
  trying them. A member that keeps its own head, such as a product of two
  fixed factors inside a sum, is matched by that head; a member written
  with a definition, such as `a / b` for `a * inv b`, is read through its
  definition; and under a law that keeps copies, the two sides must be
  able to hold the same number of members. With every line of the
  `cardano` proofs as a search, `exact?` finds 402 of 405 lines (from
  336 with 0.0.16) and `auto?` 404 (from 337), in a tenth of the time.
  On the search benchmark, `auto?` reaches deeper into seven `church`
  theorems (11 more proofs found) and finds the same proofs elsewhere.

### Fixed

- A failed `abc compile`, the editor and the npm packages' diagnostics
  reported some mistakes again and again. A `@vars` token claimed by a
  later term was reported for every statement after it; a theorem whose
  statement failed left its proof block reported as extra; and a proof
  block whose name matched no theorem was reported against every theorem
  after it. Each is now reported once, and what follows is checked as
  usual.
- `abc compile` and the editor now agree on a half-written proof line:
  it ends its theorem's block in both, where `abc compile` went on to
  report the lines after it.
- When the browser editor's compile failed only in the last step
  (writing the proof), or because a warning was made an error, the
  failure appeared in no diagnostic with a location. It is now listed
  with the others.
- A line citing a line that failed is admitted with a warning, but the
  warning was dropped whenever the theorem failed.
- `abc compile`, the editor and `exact?` could crash with a stack
  overflow on a line that did not match its rule when an `@acui` bag in
  it held one definition twice, or two definitions with one body: the
  comparison opened one copy, which folded straight back. The line now
  fails with an ordinary diagnostic.
- A line could fail to infer a rule's arguments for some orders of an
  `@acui` bag and not others when the bag held a definition of a member.
  With `def i1 (a) = $ hyp a $`, the rule `$ i1 a , b => (a -> b) $`
  inferred for the line `$ b , i1 a => (a -> b) $` but not for
  `$ i1 b , a => (a -> b) $`, whose `i1 b` was paired with the rule's
  `i1 a`. Two definitions with one body (`i1` and `i2`) beside a plain
  copy of it failed the same way.
- In an idempotent `@acui` bag, two definitions with one body now count
  as one member: `i2 a , (i1 b , i1 a)` did not match `i1 a , i1 b`, even
  with the rule's arguments given.
- The npm packages could not read a result once the WebAssembly memory
  passed 2 GiB: a compile that succeeded failed with "byteOffset cannot be
  negative".
- Compiling proofs over large `@acui` contexts used about half again as
  much memory as in 0.0.15.
- A `@view` premise over an `@acui` context could fail to read a binder
  out of a cited premise for some orders of the context and not others.
  The view now matches the premise up to order.
- A failed proof line could be reported against the theorem's name, with
  no line, rule or phase. A failure on a line now names the line and rule
  and points at the rule application.
- `@abstract` could not infer its target when the plugs and the hole
  meet only at a common sort above both, such as `name` plugs and a `var`
  hole meeting at a term sort: the line failed with an unsolved binder.
  Plug sites are now the plugs under their coercions to that sort, which
  the hole and both plugs reach, so plugs of two different sorts work in
  either order.
- A proof whose lines restate an `@acui` context of a dozen or more
  members could compile and then fail to verify with `HeapOverflow`. Each
  line sorted its context, so the proof grew with the cube of the
  context, and every proof step kept a place on the verifier's heap
  whether or not a later step read it back. The proof now grows about
  with the square of the context and keeps on the heap only what it reads
  back. A truth tree with 100 rows on its branch verifies.
- A proof that still needs more heap than verifiers give by default,
  such as a full reversal of a context of 209 or more members, compiled
  silently and then failed to verify with `HeapOverflow`. It now
  compiles with a warning that gives the heap entries it needs; it
  verifies on a verifier built with a larger heap (mm0-c's `HEAP_SIZE`).
- Compiling such a proof took time growing faster than the cube of the
  context: a truth tree with 60 rows on its branch took 20 seconds with
  0.0.16.
  Binding inference compared every two members of a context through a
  common-target search, sorted each context member by member, and tried
  normalized matches that no normalization could make succeed. Checking
  a line also tried to fold definitions back into statements that had
  none. The 60 rows now compile in 0.4 seconds.
- A rule argument holding an `@acui` bag under a term or definition with
  no `@congr` failed with a missing congruence rule when another premise
  wrote the bag in another order. It now takes the order written under
  that term, which no conversion can change.
- The verifier panicked, in safe builds, on a definition whose `UDummy`
  named a sort number of 128 or more, where it should reject the file.
  It now rejects it with a sort mismatch, as mm0-c does. The fuzzer
  found it.

## [0.0.16] - 2026-10-12

### Added

- `knaster`, a demo theory that proves the Knaster–Tarski theorem: a
  monotone map on a complete lattice has a least fixed point. Arbitrary
  meets are a binder, `⋀ x p`, so the least fixed point is the meet of
  the prefixed points, `⋀ x (f · x ≤ x)`, with no set theory underneath.
  The theory ships in the web demo.
- Coverage-guided fuzzing with Zig's built-in fuzzer (`zig build fuzz`,
  see `docs/fuzzing.md`). Six targets cover compiling, the trusted kernel
  (with mm0-c as a second opinion on every binary it accepts), language
  server sessions, proof search, generated deep and shared shapes, and
  generated theories. CI fuzzes every target nightly and keeps each corpus
  between runs.

### Changed

- Building Aufbau now requires Zig 0.17.0 (previously 0.15.2).
- Proof search (`auto?`, `exact?`, `apply?`) takes about a quarter less
  time for the same results, and compiling a large theory takes about a
  tenth less. Zig 0.17's arena allocator synchronizes every allocation for
  use across threads; the compiler runs on one thread and now uses an
  arena that doesn't. The search also stops redoing work: representatives
  are shared between the checker's trial copies of a theorem, definitions
  that cannot fold an expression are skipped before matching, and repeated
  lookups and checks reuse their first result.
- The browser language server runs the same message loop as `abc lsp`, so
  the two answer malformed messages alike. A request for a method the
  server doesn't implement gets a `null` result instead of an error, and a
  request whose parameters don't parse gets a parse error without its id.

### Fixed

- **Soundness:** the verifier now checks that each axiom or theorem in the
  binary is declared as the same kind in the `.mm0` spec. Before, a binary
  could declare a spec `theorem` as an `axiom` with the same statement, and
  the theorem verified without a proof. Found by the kernel fuzz target.
- A theorem's final line is now compared with the declared conclusion by
  the same conversions as any line against the rule it cites. Before, a
  final line could fail with "last proof line does not prove the theorem
  conclusion" where the same statement would pass on an ordinary line:
  when unfolding a definition needed a `@vars` variable for a hidden
  dummy, or when the conclusion only met the line after normalizing one
  side and unfolding a definition.
- Inference now decides whether two values of a rule variable agree the
  way the checker converts them. A variable read as `2 * (q / 2)` from one
  premise and `2 * inv 2 * q` from another failed with "the statement and
  cited premises could not be matched against this rule", although the
  line checked with the variable written out: inference had its own copy
  of the comparison, which never opened a definition into the surrounding
  product. Inference and the checker now share one.
- Inferring how a rule's variables split a commutative bag of many
  identical members no longer runs out of memory. Splitting 128 copies of
  one member took 15 seconds and 256 copies ran out of memory; they now
  take under a second and about 8 seconds.
- Two kinds of long proof through definitions check much faster. Rejecting
  a line against a chain of k definitions, each unfolding to two copies of
  the one before, took time cubic in k and now takes about quadratic: 256
  definitions took 0.7 seconds and now take 0.04. Lines that each double
  the last through a definition and are then taken apart took time
  quadratic in the number of lines and now take linear: 4096 such lines
  took a second and now take 0.05.
- `auto?` can now use a fact read off a hypothesis through a definition
  whose body binds hidden variables when the theorem has no spare bound
  variables to name them, as in eliminating both quantifiers of `mono f`
  in `knaster`. The hidden variables now take unused `@vars` names; before,
  every such fact was silently dropped. The search sees more facts as a
  result, and a few searches near their limit now need the larger limits
  their miss report suggests.
- Two search markers on one line, as in `both [auto?, auto?]`, are now
  each found, in the editor and by `abc search`. Before, every proof found
  for one failed the check of its line, because the other marker was still
  there, and both were reported missed. A marker is still missed when the
  other one's goal is not yet known, such as a hole in the line's
  statement that only the other marker's proof would fill.
- `exact?` and `apply?` on a line with a hole no longer read a definition's
  arguments from the wrong definition when the goal unfolds three
  definitions deep. Before, the search could pass over a rule that fits,
  or crash reading past a definition's variables.
- The language server now reports an `include` or `import` that fails in a
  file the open one pulls in, such as an included proof file that includes
  a file that does not exist. Before, the open file showed only the errors
  that followed from the missing items, and the failure itself went
  unreported. It now shows on the failing statement and on the open file's
  statement that leads there, as in `unable to include 'lemmas.auf':
  unable to include 'gone.auf': FileNotFound`. A failure in the proof
  file of an imported theory, which no statement of the open file leads
  to, shows at the top of the open proof file, as in `unable to load the
  proof file 'lib.auf': …`.
- A `@fresh` rule now checks when written inline, as the `eq_replace` in
  `imp_intro [eq_replace [l1, l2]]`. Before, the check counted the fresh
  variable against itself, because the conclusion it built from the choice
  mentions it (`[z/b] p`), and failed with "@fresh could not find an
  available @vars token". The same failure dropped every proof `auto?` or
  `exact?` found that used such a rule under another rule.
- `auto?` keeps up to four proofs of each subgoal whose statement is only
  partly known, such as a transitivity rule's `a ≤ ?y` with the middle
  term open, and now counts only the proofs that fit it. Proofs the subgoal then rejects, such as
  an `eq_replace` step whose conclusion is still a substitution, used to
  take those places and crowd out the one the search needed.
- A lemma that fails because of one of its annotations no longer leaves
  the annotations before it in force. In the editor, `abc search` and
  `auto?`, a `@rewrite` on a lemma whose `@view` was malformed went on
  rewriting under the next rule, so a later line could check through a
  rewrite that does not exist. `abc compile` stopped at the lemma and was
  not affected.
- `auto?` no longer misses a proof because an earlier subgoal of the same
  shape failed. A subgoal `Q ?x` whose `?x` must be a bound variable
  cannot be closed by `Q c`, and that failure was remembered for every
  subgoal `Q ?t`, including ones where `?t` may be any term. Whether the
  search found the proof depended on which rule was declared first.
- A line or final line whose conversion needs a rewrite under a term
  with no `@congr` now checks when another way of relating the two
  statements works without that rewrite, such as normalizing only the
  stated side and unfolding a definition. Before, the first failed
  attempt ended the check with "missing congruence rule needed for
  normalization".
- A line cited as a premise now converts like the same statement as a
  line's conclusion or the final line. When matching the premise meant
  unfolding a definition whose hidden variable needs an `@vars` name, the
  citation failed with "a cited premise does not match the hypothesis",
  though the same statement passed as the line's own conclusion.
- A proof block with a malformed header, such as an underline of a single
  `-`, no longer hides the search markers after it. Before, `abc search`
  reported "no search markers" and the editor offered no search action for
  any marker below the broken header. A search past it also lost the
  lemmas declared after it, so a line citing one failed to check and the
  markers below that line were not searched.
- A search now reads the lines before its marker the way the checker does,
  so a line the checker rejects stops the search there. Before, a
  `by sorry!` line with references or bindings, which the checker rejects,
  still counted as proved: the editor and `abc search` could offer a proof
  citing it. A repeated line label was also accepted, the later line
  replacing the earlier one.
- `abc` and `mm0-zig` now report why writing their output failed, as in
  `abc: unable to write 'standard output': BrokenPipe`. Before, every
  write failure was reported as `WriteFailed`.

## [0.0.15] - 2026-10-08

### Changed

- `abc compile` is faster. Over the 264 test theories that 0.0.14 also
  compiles, it runs about 30% fewer instructions and takes 17% less time,
  and a third fewer instructions on the zermelo set theory. Every binary it
  writes is unchanged.
- `auto?` no longer copies a rule's principal formula into the rest of the
  context when the rule's premise already restates it, as an `∃` rule that
  keeps its `∃` does. Under an idempotent context the copy was a repeat of
  the same subgoal. A miss on `∀x∃y H(x,y) → ∃y∀x H(x,y)` in a one-sided
  first-order calculus now takes about 20% less work.
- `exact?` and `apply?` run under the same per-call work budget as
  `auto?` (about 6 units by default; `abc search --budget N` sets it), and
  offer what they found when it runs out. A goal whose premises each match
  many references was tried in every combination: ten references for each
  of six premises took a million checks and ignored `--budget`. The budget
  of an `auto?` call now covers its direct pass too. Checking and trimming
  the proofs a search found get a budget of the same size, so a search
  that spent its own still offers them.
- A unit includes each `.auf` file at most once: a second `include` of a
  file, directly or through another include, is an error. A second include
  declared the file's items again, and a chain of files each including the
  next twice doubled the joined text at every level.
- Only a `.mm0` file pairs with a proof file. `abc` used to pair any
  imported file with its `<stem>.auf` (`lib.mm1` with `lib.auf`), which the
  language server and the browser editor did not, so a unit could check
  differently in the editor. `abc`, the language server and the browser
  now load a unit through one loader.

### Fixed

- `mm0-zig` no longer accepts a `.mm0` spec that declares more than the
  `.mmb` proves. An axiom or theorem added after the binary's last
  statement used to be accepted with no proof, and trailing text after the
  last statement was ignored. Both are now rejected, as `mm0-c` does.
- `mm0-zig` now loads a binary with 16 or more sorts. It sized the name
  table with 8-bit arithmetic, so such files, including `abc`'s own output
  for theories with that many sorts, crashed it or were rejected. A header
  claiming more than 128 sorts is rejected as too many, as in `mm0-c`.
- `mm0-zig` now checks every statement's binders as `mm0-c` does: a bound
  binder's dependency bit must be its own, a regular binder may depend only
  on bound binders before it, every sort must already be declared, and a
  term's return type must be a regular binder of its own sort. A plain
  `term` was not checked at all, so `strict sort s; term f {x: s}: wff;`
  verified.
- A math string nested more than 1024 levels deep, by parentheses, prefix
  operators or a right-associative chain, is a parse error. Some 20,000
  levels used to overflow the stack of `mm0-zig` and `abc`.
- Deeply nested inline proofs (`r [r [… r [] …]]`) no longer crash `abc`
  or the language server. More than 1024 levels is a parse error. Nesting
  deeper than the checker's stack allows, some 500 levels in release
  builds, is reported at the application where checking stopped. A few
  hundred levels used to overflow the stack.
- A proof can cite a rule with more than 56 arguments. `abc` and the
  language server kept each argument's dependencies in a 56-entry buffer,
  so such a proof crashed them or, in release builds, wrote past the
  buffer. `mm0-c` and `mm0-rs` accept such rules; only bound variables are
  limited, to 55.
- Proofs whose lines build on each other (`l2: $ _w $ by dup [l1]`, each
  line doubling the last) no longer take time exponential in the number of
  lines in `abc`, `abc search` or the language server. An expression shared
  between lines is now walked once. A value whose text would pass 64 KiB is
  cut with `…` in hovers and messages, and no fill or `unpack` action is
  offered for it.
- `auto?` no longer takes time exponential in the number of such doubling
  lines either. Its forward pass, and two other walks it makes, went over
  an expression shared between lines once for every path to it.
- Inferring how to split a bag under an `@acui` combiner without
  idempotence no longer takes time exponential in the number of identical
  members. Every copy of a member was tried in every binder, 2^16 splits
  for 16 copies over two binders where 17 are distinct. Each distinct
  split is now tried once.
- After an `@auto eager` rule applies, `auto?` still tries an eager rule
  that splits the context. Such a rule sorts after every rule that does
  not split it, and the search used to stop at the first rule that was not
  eager.
- A set of `@rewrite` rules that rewrites an expression back to itself,
  such as a commutativity law, is an error naming the rule that closed the
  cycle. Rewriting used to stop silently after 1000 steps, leaving a chain
  of 1000 proof lines whose result depended on the parity of the step
  count.
- `abc` resolves an absolute `import` path as written. It used to join the
  path onto the importing file's directory, so a file the language server
  found was missing for `abc`.
- A proof citing a rule declared later in the `.mm0` is reported as citing
  a rule declared later, even after `.auf` lemmas or ahead of a malformed
  statement. Both used to report an unknown rule.
- In a sequent with two contexts, `auto?` checks the context it splits when
  deciding whether a premise restates the principal formula. It used to
  check the first context.
- The language server keys a document whose path has `.` or `..` segments
  by its plain path, as it keys the files that document imports. An import
  leading back to the document used to be reported as a missing file
  instead of a cycle.
- Import and include failures, the search placeholder warning, rejected
  search parameters, and the language server's messages about a document's
  URI or its paired `.mm0` follow the diagnostic language (`--lang`,
  `set_locale`); they were always in English. The browser and the language
  server also worded the placeholder warning differently; both now use the
  same text.
- The browser language server answers a request that fails with an error
  under the request's id, and keeps the diagnostics it sent before it. The
  editor's request used to wait forever. It now also answers
  go-to-implementation and find-references, as the native server does.
- The language server no longer crashes on an edit whose range ends before
  it starts.
- The language server and the browser editor no longer keep memory from
  every edit and every search, which added up over a long session.
- The language server no longer crashes when a diagnostic covers part of a
  non-ASCII character, as one on a stray `⊢` outside `$ … $` does, or
  when a closed file it reads is not valid UTF-8. With VS Code's default
  UTF-16 positions it used to exit; elsewhere the reported range could be
  wrong. A diagnostic range now covers every character it touches.
- A NUL byte in an `import` or `include` path is reported as a malformed
  statement, and a document URI containing `%00` is rejected. Both used to
  crash `abc`.
- A `@relation` member, `@rewrite` rule or `@acui` law whose shape differs
  from the one proofs cite it at is now an error where it is declared, as
  is an `@acui` combiner that is not binary or a unit that is not a
  constant of its sort. Such theories used to compile to proofs the
  verifier rejects, and `@acui` on a one-argument term crashed `abc` and
  the language server. **Compatibility:** a theory is now rejected if it
  declares a `@rewrite` rule before its sort's `@relation`, or a relation
  member with its binders in another order (`iff_trans (b a c: wff)`),
  even when no proof cites the rule.
- Sort modifiers are enforced where a declaration is parsed: a `strict`
  sort cannot have a bound or dummy variable, a `free` sort cannot have a
  dummy, and no `term` or `def` can have a `pure` result sort. `abc` used
  to compile such theories to binaries both verifiers reject.
- Dummy variables follow `mm0-c`'s rules: only a `def` can declare one, a
  dummy cannot list dependencies, and an argument type cannot depend on one
  (`def f (.y: set) (a: wff y)`). The last was caught only when `abc
  compile` wrote the binary, so the language server and `abc search`
  accepted it. **Compatibility:** a spec that breaks one of these rules, or
  declares an unused dummy in a `strict` or `free` sort, used to pass
  `mm0-zig` although `mm0-c` rejected it. Both now reject it.
- An `@alpha` rule must conclude with its operand sort's `@relation`, as a
  `@rewrite` rule must, and a sort can have only one `@relation`. A
  `@rewrite` rule whose left side is a bare variable is an error instead of
  being ignored. The first two used to compile to proofs the verifier
  rejects.
- `@acui` unit laws are found where they are declared, so a unit law
  declared after the first proof that normalizes is still used, and a
  lemma with hypotheses or bound variables is no longer taken for one. Such
  a lemma used to compile to proofs the verifier rejects. A second unit law
  for the same side of a combiner is reported at its declaration.
- `exact?` and `auto?` no longer run out of memory when several hypotheses
  state the same thing and a rule has several premises they all fit. Every
  combination of the identical hypotheses was tried, 16^16 of them for 16
  each; now each such fact is tried once, cited by its first hypothesis.

## [0.0.14] - 2026-10-05

### Added

- `abc search INPUT.mm0 INPUT.auf` runs every `auto?`, `exact?`, `apply?`
  and `conversion?` in a unit, including those in included files and
  imported theories' proof files, and prints one record per placeholder:
  its file and line, what it found, the hole values a find gives its line,
  and the retry a miss suggests. Each proof found is put in place for the
  searches after it. `apply?` lists its candidate rules and is never put
  in place. A placeholder after a line of its block that does not check is
  reported as not searched. The exit status is 4 unless every placeholder
  found a proof.
- `abc search --fill` writes the proof file to standard output with every
  proof found put in place and its line's holes filled, so
  `abc search --fill x.mm0 x.auf | abc compile x.mm0 - x.mmb` compiles the
  result. The report goes to standard error. Proofs found in other files
  are not written; a warning names each one.
- `abc search --json` reports each placeholder as one line of JSON, with
  every field: the proofs or candidates, hole values, retry, why a search
  missed, its work ticks, wall time, the depth and phase that found the
  proof, and the rules it tried most.
- `abc search -v` adds what each search cost: work ticks, which repeat from
  run to run, wall time, and the depth and phase that found the proof.
  `-vv` adds why a search missed and the rules it tried most.
- `abc search --retry N` searches a missed `auto?` again with the larger
  limits its report advises, up to N times; a proof found that way replaces
  the placeholder. `-v` and `--json` report each round.
- `abc search --only THEOREM[:LABEL]` searches only one theorem's
  placeholders, or one line's. `--depth N` and `--budget N` set the limits
  of every `auto?` that does not set its own.
- `abc compile` reads the proof file from standard input when given `-`
  for `INPUT.auf`, and writes the MMB to standard output when given `-` for
  `OUTPUT.mmb`. Diagnostics call the input `<stdin>`, and its `include`s
  resolve beside the `.mm0`.

### Changed

- The editor checks the lines after an `auto?`, `exact?`, `apply?` or
  `conversion?` line. A search line with a concrete assertion counts as
  proved for the lines below it, both in the editor's diagnostics and in
  later searches, which can cite it. A search line with holes in its
  assertion has nothing to admit, so a line citing it gets a warning naming
  it. Before, the editor stopped checking a block at its first search line.
  `abc compile` still rejects search lines.
- `auto?` and `exact?` choose which bindings a suggestion must state in a
  pass or two of the checker, instead of one check per binding. On a deep
  first-order proof with 116 candidate bindings this cut the time from
  1.2 s to 40 ms. Across the search benchmarks the suggestions are
  unchanged except on 9 of 2,554 lines: 8 state fewer bindings, 1 states
  one more.
- Searches take about 20% less wall time on first-order goals and on the
  breadth benchmark, and 5% less across the depth benchmarks. A search
  works on layered copies of the theorem's expressions, and looking an
  expression up hashed it again at every layer; it now hashes it once.
  Ordering a goal's candidate rules also no longer recomputes each rule's
  properties at every comparison. The searches themselves are unchanged:
  they try the same candidates and find the same proofs.
- An `@auto eager` rule no longer keeps the formula it decomposes alongside
  its parts. The rule is declared invertible, so its premises without that
  formula are provable whenever the goal is. On the tait benchmark searches
  take 57% fewer ticks, on nd_fol 23% fewer, with the same suggestions
  everywhere.
- `auto?` trusts `@auto eager` annotations. A search that missed while
  committing to eager rules used to run again without committing; it now
  reports the miss. A rule marked eager that is not invertible can
  therefore cost proofs. The second run never found a proof on the
  benchmarks, and a miss on a Tait sequent goal now takes 37 ms instead of
  555 ms.
- `auto?` recognizes a `@rewrite` term that no rewrite reduces, such as
  `[x/t] p` where `p` depends on `x`, as already in normal form, and no
  longer tries rules whose conclusion cannot convert to it. On the depth
  benchmarks two more proofs are found, one in nd_fol and one in
  zermelo_hilbert, and searches take 4% less time (24% less on hoare).

### Fixed

- An `exact?` or `auto?` inside a ref list that proves its goal with a rule
  of no premises suggests `rule []`. It used to suggest the bare `rule`,
  which reads there as a proof line label.

## [0.0.13] - 2026-10-04

### Added

- `auto?` on a line with proof holes finds a proof that fills them. On a
  typing judgment whose type is a hole, `$ g ⊢ (λ x : a. x) : _ty $ by auto?`,
  it acts as type inference and suggests `t_lam [t_var []]`; hovering the
  hole shows the type it gets. Before, `auto?` tried only one-step proofs on
  such lines.
- The language server offers a **Fill in the holes** code action on a line
  with proof holes. It rewrites the line's assertion with every hole filled
  in, so `$ _wff /\ p $` becomes `$ (r -> s) /\ p $`.

### Changed

- The Martin-Löf example no longer assumes regularity. Its nine axioms
  such as `has_ty_regular` and `Id_left_regular`, which read well-formedness
  facts back out of a judgment, are gone. Instead each rule carries the
  premises its conclusion needs, for example `var` now requires `Ty A`, and
  theorems take such facts as hypotheses. Before, `var` accepted any type,
  so `true : Nat` was derivable in a context assuming `x : Id Nat true zero`.
  New lemmas `arr_form` and `arr_elim` handle non-dependent arrows without
  inventing a bound variable.
- The Martin-Löf example now also checks contexts. A new judgment `ok g`
  says that `g` is well formed. Rules with no premises, such as `nat_form`,
  require it, `weaken` requires the new entry's type to be a type, and every
  derivable `g ⊢ J` has a well-formed `g`. Theorems that use such a rule
  take `ok g` as a hypothesis.
- The Martin-Löf example derives its equality shortcuts. Two substitution
  rules, `sb_ty_eq` and `sb_tm_eq`, say that substituting equal terms gives
  equal results, and `eq_tm_conv` converts an equation's type.
  `eq_tm_to_Id`, `suc_eq`, `add_eq`, `app_eq_left` and `app_eq_right`
  are now theorems proved from them, so their statements gained typing
  hypotheses such as `g ⊢ Ty A`.
- The Martin-Löf example now proves that zero is not one:
  `zero_ne_one : g ⊢ zero_ne_one_p : (Id Nat zero (suc zero) → Empty)`. It
  adds an `Empty` type and a small universe `U` whose codes `El` decodes, and
  makes Bool's eliminator dependent (`bool_ind`). `bool_rec` is now a
  definition over `bool_ind`, and its typing and computation rules are
  theorems. The `const_ty` family is gone: `nat_rec`'s constant motive is now
  plain `A`.
- The Martin-Löf example renames several lemmas after what they state:
  `bool_elim`, `bool_beta_true` and `bool_beta_false` are now `bool_rec_ty`,
  `bool_rec_true` and `bool_rec_false`, `id_ty` and `app_id_beta` are
  `lam_id_ty` and `lam_id_beta`, and `add_eq_congr` is `add_eq`. It drops
  `exchange`, which nothing used and which could not swap the last two
  entries, and `pi_const_alpha`, `sb_ty_other` and `sb_tm_other`, which
  other rules cover. `sb_ty_congr` now allows the substituted term to
  mention the bound variable, like `sb_tm_congr`. New lemmas `arr_intro`,
  `arr_beta`, `add_zero_left_path` and `add_suc_left_path` shorten the
  proofs.
- The Hoare example marks `valid_elim` (`⊨ p` > `g ⊢ w : p`) `@auto forward`
  instead of `@auto backward`, like its other elimination rules. `auto?` now
  proves `u : q ⊢ u : (⌊ x / e ⌋ p)` in `hoare_assign_wp` from the hypothesis
  `⊨ (q → (⌊ x / e ⌋ p))` and the line `u : q ⊢ u : q`, and regenerates the
  `countdown` proof with its last five lines removed, up from two.
- `auto?` wastes less time on rules that cannot match. When a context is
  not idempotent, a rule needing two entries after `g`
  no longer matches a goal context with one, even though each required
  entry finds a candidate on its own. A rule is also dropped before any
  search when its conclusion forces a variable into a binder that may not
  depend on it, such as `weaken`'s `g , x : T ⊢ J` against
  `g , k : Nat ⊢ suc k : Nat`.
- `auto?` can now supply a bound variable that no goal names. In the
  Martin-Löf example `A → B` stands for `Π x : A. B`, so proving
  `g ⊢ Ty (A → B)` by `pi_form` needs `g , x : A ⊢ Ty B` for some `x` the
  goal never names; `auto?` now finds `pi_form [#1, weaken [#1, #2]]`. To
  name such a variable it first tries the names your earlier lines use in
  the same place, then an unused variable from `@vars`, since a name
  decides which lines can match later (MM0 does not identify
  alpha-equivalent statements). A variable that a premise substitutes away,
  as in `nat_ind_elim`'s base case `g ⊢ z : [k/zero] C`, gets an unused name
  at once. The same holds for eigenvariables of introduction rules such as
  `subset_intro`, for rules marked `@auto backward`, and for a definition's
  hidden variable inside a step term, such as the `ih` of
  `add_suc_right_p`. In the Martin-Löf example `auto?` now reconstructs
  `add_comm` with 28 of its 32 lines removed (1 in 0.0.12), `add_zero_right`
  with 18 of 20 (1), `add_suc_right` with 20 of 42 (none), and `ap_suc_ty`
  with every line removed.
- `auto?` and `exact?` try fewer rules whose conclusion contains a
  `@rewrite` head. Such a term can rewrite to almost anything, so the goal
  alone says little about it, and the search used to hand every choice of
  premise lines to the full check. It now fills in the variables that the
  chosen premise lines force, rewrites the term with the theory's `@rewrite`
  rules, and skips the rule when the result cannot match the goal. In the
  Martin-Löf example, where substitution is such a head, this lets `auto?`
  find `add_suc_right` at greater depth.
- `auto?` and `exact?` now rule out a rule whose conclusion differs from
  the goal inside a definition that introduces a bound variable, such as
  `∃`. `some a` and `some b` are distinct whenever `a` and `b` are, even
  though each unfolds with a fresh bound variable, but the search used to
  hold no opinion on such a pair. In the Martin-Löf example this lets
  `auto?` find `add_comm` at greater depth.
- When `auto?` falls back to its last-resort modus ponens step, it now
  proves first the premise that determines the cut formula: for `imp_elim`,
  the major `G ⊢ p → q` before the minor `H ⊢ p`, which any hypothesis
  matches. Before, the minor tried each hypothesis as `p`, and the formula
  the proof needs, which only the major's proof reveals, was never tried. In
  the Zermelo example `auto?` now finds
  `imp_elim (p := $ ∃ z maps f z y $) [all_elim [#1], ex_intro [#2]]` for
  `range_sub_elim`, and similar proofs of `domain_on_maps_mem` and
  `functional_elim`.
- A failed `auto?` now names every limit that cut it short and suggests
  raising them together with the budget, for example
  `auto? (nodes: 512, fuel: 8192, budget: 14)`. Editors offer the same
  retry as a **Retry with …** code action on the placeholder. Before, the
  report named one limit and suggested raising only that one, and it said
  "the search space was exhausted" when the per-pass subgoal limit
  (`nodes`) had cut the search short. On the search benchmark, re-running
  each of 256 misses with the suggested retry finds 42 of them, among them
  all 8 in the additive FOL example.
- `auto?` suggestions print fewer explicit bindings, because the checker
  infers more of them. An inline sub-proof gets the part of its premise the
  line fixes even when a rule variable in it is still open, with a hole in
  that place: `$ p -> p $ by mp [bi1 [], biid []]` now checks, where `bi1`'s
  variables could not be determined without `mp (a := $ p <-> p $)`. A rule
  variable that an inline sub-proof's expected goal leaves unknown is a hole
  too: `$ _ ⊢ A ∈ A → ∃ x (x ∈ A) $ by imp_intro [ex_intro [ax []]]` now
  checks, `ax` reading its formula from the context and `ex_intro`
  recovering the witness, where it needed `ex_intro (t := $ A $)`.
- `auto?` now tries every search phase at depth 1 before it searches
  deeper. A proof that needs one of the expensive phases for a single step
  no longer waits until every deeper search has missed: in the Church
  example `auto?` finds `CONTR` and `MP` in under 0.1s instead of more than
  2s. A phase that runs out of its own fuel is now set aside while the
  others go on; before, a late phase that did so ended the search.
- `auto?` now tries first the rules whose conclusion matches more of the
  goal. An elimination rule whose conclusion fits any judgment no longer
  goes before `t_lam` on a λ: with the generic `ax` as the variable rule,
  `$ _ ⊢ (λ f : b ⇒ c. λ k : a ⇒ b. λ x : a. f · (k · x)) : _ty $ by auto?`
  now finds `t_lam [t_lam [t_lam [t_app [ax [], t_app [ax [], ax []]]]]]`,
  where before it ran out of nodes.
- On the search benchmark, `auto?` regenerates 133 of 846 theorems from more
  removed lines than 0.0.12 did and 9 from fewer, and does 24% less work in
  total.
- The example theories and the manual's preludes print Unicode notation,
  such as `∃` and `→`, in suggestions, hovers and diagnostics. The printer
  uses the last notation declared for a term, and these theories declared
  the ASCII spelling last. Both spellings still parse.

### Fixed

- On a holey line, an inline sub-proof now gets the conclusion that the
  line's visible parts and explicit bindings determine as its expected goal,
  with a hole wherever the line has one or leaves a rule variable open.
  `$ g ⊢ (λ x : a. x) : _ty $ by t_lam [t_var []]` and
  `$ (Q \/ P _obj) /\ P c $ by and_intro [or_r [pc []], pc []]` now check.
  Before, the sub-proof got no expected goal, so `t_var`'s type and `or_r`'s
  `a` could not be determined unless the line wrote them out.
- When a rule variable occurs twice in a holey line and each occurrence shows
  a different part of it, an inline sub-proof's expected goal combines the
  two. `$ (Q \/ _wff) /\ (_wff \/ P c) $ by both [or_l [q []]]` now checks,
  with `both`'s `a := Q \/ P c`. Before, the sub-proof got only the first
  occurrence, `Q \/ ‹hole›`, so `or_l`'s `b` could not be determined.
- A hole among the members of an ACUI context takes the members the visible
  ones leave over, whatever order the rule built the context in.
  `$ ok2 (A , _ctx) (_ctx , A) $ by dup [ok_ab []]` now checks against
  `ok2 (A , B) (A , B)`, with each `_ctx` standing for `B`. Before, holes
  were filled by position, so the second `_ctx` took `A`. A context with two
  holes, or with a hole inside a member, is still filled by position, and a
  line that fails because of it now says so. Under a combiner declared
  without commutativity, order still counts: the visible members must be the
  context's first and last ones, and the hole takes the run between them.
- When a line's rule variable cannot be determined, the error names one the
  cited premises leave open too. Before, `or_l [q []]` with its `b` hidden
  by a hole was reported as missing `a`, which `q` determines.
- A holey line whose visible parts equal the rule's conclusion only up to
  ACUI (a context rebuilt from a sub-proof in another association or member
  order) is accepted.
- A hole nested inside a rule variable's part of a holey line no longer
  fails the line. `$ P _obj /\ (Q \/ R) $ by and_intro [pc [], or_l [q []]]`
  and `$ eq (f _obj) (f c) $ by refl []` now check: the other parts of
  the line and the cited premises determine the variable. Before, such a line
  failed with "a proof hole is not allowed here" or a missing variable.
- On a holey line, an inline sub-proof's expected goal now also takes the
  rule variables that the refs to its left fix. With `#1` stating
  `(R \/ Q) -> P c`, `$ _wff $ by mp [#1, or_r [q []]]` now checks. Before,
  `or_r` expected only a hole, so its `a` could not be determined, though
  the same proof checked with the line written out.
- A holey line, and an inline sub-proof solved against a goal with a hole
  in it, now keep to the visible structure around the hole.
  `$ p , p -> q |- _wff -> q $ by ax []` and `$ p , p -> q |- q $ by
  imp_elim [ax [], ax []]` now check. Before, `ax` took `a := p` from the
  context, though the goal needs a member of the shape `_ -> q`. With the
  generic `ax` as the typing rule for variables,
  `$ _ , f : b ⇒ c , k : a ⇒ b ⊢ k : _ty $ by ax []` now picks `k`'s entry.
- `auto?` no longer drops a member that is another combiner's unit. With
  `+` (unit `0`) and `*` (unit `1`) both `@acui` on one sort, the search read
  `x + 1` as `x`, so two different subgoals could share a memo entry and a
  provable one could be missed.
- A line that gives every rule variable explicitly is checked against the
  rule alone; a `@view` on the rule only guides inference. Before, a view
  that read the context by position could reject such a line:
  `$ PA , PB ⊢ PP $ by drop (g := $ PB $, p := $ PA $) [#1]` failed.
- A holey line whose visible parts match the rule only after unfolding a
  definition now checks. With `img f B` defined as `sep y B (R f y)`,
  `$ _wff -> c e. img f B $ by sep_in_imp [#1]` failed because the rule's
  conclusion has `sep` where the line has `img`, though the same line
  without the hole checked.
- A hole may also sit inside such a definition.
  `$ c e. B -> c e. img f _set $ by sep_in_imp [#1]` now checks, filling
  `_set` with `B`; the rule's bound variable takes a fresh name in place of
  the variable `img` hides. The same holds for an inline sub-proof whose expected
  goal has the hole: `$ c e. img f _set $ by mp [sep_in_imp [#1], #1]`,
  and for a line that writes out a definition the rule keeps folded:
  `$ c e. sep x _set (R f x) $ by img_in [#1]`. The language server's
  **Fill in the holes** action keeps the line's definitions as written:
  for `$ _wff -> c e. img f B $` it offers `$ c e. B -> c e. img f B $`,
  not the rule's unfolded `sep x B (R f x)`.
- The language server again shows what a proof hole was filled with when
  you hover it. Since 0.0.12 the hover was empty: the navigation pass reused
  check results the diagnostics pass had recorded without the holes.
- The Prawitz, Euclid, Peano, Hoare, Tait and Zermelo–Hilbert examples now
  declare the substitution congruence `sb_f_congr`. Without it, a written-out
  line citing an unreduced substitution such as `[x/w] ∀ y p` could fail with
  "missing @congr for term sb_f", even when the same line with a hole in its
  context checked. The manual's FOL prelude gains the same congruence,
  `sb_congr`, and the equality on objects it needs, `obj_eq`, so a line such
  as `$ g ⊢ [y := v] ([x := u] (P x ∧ P y)) $` now checks there.
- `auto?` now accepts a step whose conclusion matches the goal only once a
  definition is unfolded. In the Zermelo example `sep_elim_right [#1]`
  proves `in_all_subsets S x`, which by definition is
  `∀ X (X ∈ S → x ∈ X)`, but the search rejected it as a proof of that
  `∀`. `auto?` now finds `imp_elim [all_elim [sep_elim_right [#1]], #2]`
  for `inter_subsets_elim`, and proves seven Church theorems such as `andR1`
  with every intermediate line removed.
- `auto?` now instantiates a rule like `all_elim` from the part of the goal
  it already knows. Proving `G ⊢ ?p → y ∈ B` by `all_elim [#1]`, where `#1`
  says `range_sub f B`, needs the `∀` instantiated at `y`, and `y ∈ B` says
  so. Because `?p` was still open, the search did not read the instance
  off the goal and dropped the step.
- `auto?` now splits a context between a rule's premises by the context's
  own laws. For a context that is not idempotent, such as linear logic's, it
  counts repeated entries, so `a , a , b` can give one premise `a , a`. For
  an ordered context it tries only runs of consecutive entries, and when the
  rule fixes the entries around a premise's context, only the run they leave:
  `g , x : A` against a three-entry context gives `g` the first two. Before,
  every context was split as a set of distinct entries.
- `auto?` now proves `g ⊢ (λ x : A. t) : (A → B)` by `lam_intro` when it
  also has to prove the premise `g , x : A ⊢ Ty B`. The arrow is a
  definition that hides a bound variable (`Π x : A. B`), and the search
  treated that hidden variable and the λ's `x` as a conflict, so it forgot
  which `x` the premise was about. In the Martin-Löf example, `arr_intro`
  is now found from its hypotheses alone.
- `auto?` now finds proofs that need a bound variable no goal names. In
  the Church example, `T` hides a bound variable (`(λ x. x) = (λ x. x)`), so
  proving `G ⊩ T` by `reflt [lamT [ax]]` needs an `x`. So does
  `eqTR1 [T_DEF]`, where `T_DEF` binds an `x` that the premise `eqTR1`
  generates never shows. The search used to give up on both. It now keeps
  such a variable open until a proof below names it, or gives it a fresh
  `@vars` variable when nothing can. On the depth benchmark, Church's `TT`,
  `FT`, `TRUTH` and `andT` through `exT` are now found, as are three
  lemmas that instantiate a `∀` lemma, such as Euclid's `fact_pos_inst`.
- `auto?` no longer skips rules because part of a goal it has not chosen
  yet looks empty. In the additive FOL example, `ror` leaves `d` open in its
  premise `g ⊢ a , b , d`, since `d` may be the goal's whole right-hand side
  or all of it but `a ∨ b`. The search treated the open `d` as holding
  nothing, so it never tried a rule on the formulas `d` must hold. The same
  went for a formula it had not picked yet, such as `lnot`'s `a` when the
  context holds several negations. The benchmarks find the same proofs, and
  failing searches in the additive FOL example run longer before they give
  up.
- When `auto?`'s call-stack guard trips, the search now stops, as its
  report says. Before, it abandoned only the current phase and went on with
  the others, each of which walked back into the same limit.
- A line is now accepted when it differs from the rule's conclusion only in
  an argument that a definition ignores. With `def K (a b) = a`, a
  rule concluding `pair (K y x) x` proves `pair (K a b) c` with `x := c`,
  since `K a b` and `K a c` unfold to the same `a`.
- `auto?`, `exact?` and `apply?` no longer discard a valid rule whose
  repeated binder sits under a `@rewrite` head or under a definition
  argument that the definition drops. The search pruned such rules as
  impossible even though the checker accepts them.
- `auto?`, `exact?` and `apply?` no longer discard a candidate for a
  `@recover` rule whose line differs from the pattern only in an argument
  that a definition drops. With `def K (a b) = a`, `P (K x y)` fits the
  pattern `P (K x z)`, since both unfold to `P x`, but the search pruned
  it. Nor does the search read bindings off such an argument, or off a
  `@rewrite` head's arguments, when it seeds a rule from the goal.
- `auto?`, `exact?` and `apply?` no longer discard a rule because a context
  member holds a definition or a hole. With `not a` defined as `a → ⊥`, a
  rule whose context needs both `a` and `not a` was pruned against a context
  holding `p` and `p → ⊥`.
- `auto?` returns the dependency slots its open subgoals and unfolded
  definitions take once it is done with them. Long searches in theories with
  binder-hiding definitions could use up all 55 slots and then miss proofs
  without saying why. On the Church and Martin-Löf benchmarks the peak use
  drops from 55 to 23.
- The alpha-renaming axioms in the example theories and the manual's FOL
  prelude were unsound: they let the renamed body mention the new bound
  variable, so renaming captured it. The Martin-Löf example proved
  `Id Nat (suc zero) zero`, and the FOL prelude proved `P y → ∀ y (P y)`.
  `lam_alpha`, `all_alpha` and `ex_alpha` now declare the body as depending
  on the old variable only.
  Theories copied from these examples should make the same changes.
- `auto?` now proves goals that need a rule like `var` (`g , x : A ⊢ x : A`)
  on the last entry of a context with two or more entries, when that context
  is neither commutative nor idempotent. The search matched the rule's context
  against the goal's by its written grouping, so a context grouped as
  `g , (k : Nat , ih : Nat)` bound `g` to `g` alone, and the rule never
  applied. It now matches the entries in order, ignoring grouping.
- `auto?` keeps a `@rewrite` redex in a subgoal it generates when the
  redex sits under a term with no `@congr` rule. In the Hoare example,
  `$ ([ a ] ([ b ] p)) ≃ ([ a ⨟ b ] p) $ by auto?` now finds
  `feq_sym [red_seq []]`. Before, the search reduced the premise
  `([ a ⨟ b ] p) ≃ ([ a ] ([ b ] p))` to `([ a ] ([ b ] p)) ≃ ([ a ] ([ b ] p))`,
  but `≃` has no `@congr`, so no proof of the reduced form checked.
- `auto?` proves a goal from a fact its `@auto forward` rules derive when the
  fact's context matches the goal's only up to ACUI. With `valid_elim`
  (`⊨ p` > `G ⊢ p`) and `imp_elim` both forward, the derived fact
  `G , p ⊢ q` now proves `p ⊢ q` as `imp_elim [valid_elim [#1], l1]`, with
  `G` as `∅`. Before, the fact's context had to match the goal's member for
  member, in order, so such a goal fell to backward search.

## [0.0.12] - 2026-09-24

### Added

- Theories in several files. An `.mm0` file may `import "other.mm0";`
  (the mm0-rs convention, resolved relative to the importing file); the
  compiler joins the imports in place, depth first, including each file
  once and rejecting cycles. Proof files pair with theory files by name
  (`other.mm0` reads `other.auf` beside it when present) and are read in
  the same order, so no proof-side import syntax is needed. Diagnostics
  name the file and line they belong to. A new `abc join INPUT.mm0
  [OUTPUT.mm0]` subcommand writes the joined theory for verifiers, which
  see plain MM0 without imports.
- Proof-side `include "other.auf";`. The line is replaced by the named
  file (relative to the including one), so the lemmas, local definitions,
  and notation it holds are visible from that point on. Includes nest;
  they are not deduplicated, and a cycle is an error.
- The language server follows imports and includes. Statements resolve
  against open documents first (unsaved edits count), then the disk;
  diagnostics land on the file they belong to, go-to-definition crosses
  files, editing a library re-checks the files that import it, and a
  library `.auf` file is checked through the proof file that includes it.
  An import that cannot be followed is reported on its statement while
  the rest of the file is still analysed. In the browser, where there is
  no disk, the host opens library files as documents.
- The browser editor components (`@aufbau/editor`) assemble a document as
  one file pair per cell chained by `import`, instead of splicing every
  cell into one text, so theories and cells may themselves `import` and
  proofs `include`: the named files are fetched relative to the page (or
  to a `src` file's URL). `@aufbau/compiler` gains `compileFiles`, which
  compiles a root out of an in-memory file table and labels each
  diagnostic with its file.
- Incremental analysis in the language server. Every edit used to re-check
  every proof in the file; now a proof block is re-checked only when
  something it can see has changed (the theory before it, the proof text
  before it other than earlier proof bodies, or an earlier proof's
  outcome), and a file that imports a library replays the library's checks
  instead of repeating them. Diagnostics are identical to a full analysis.
  Per-keystroke analysis of `zermelo` drops from about 74 ms to 5 ms.

### Changed

- `auto?` runs the `@auto trigger` seeding retry after any miss, not only
  after a miss that left every search phase's fuel unspent. The goals the
  seeds exist for (an elimination whose premise must be found among the
  hypotheses) are usually the ones that exhaust a phase's fuel first, so
  the retry never ran for them. It is still skipped once the call's global
  budget is spent, and a proof found without seeds costs nothing extra.
- `auto?` finds more proofs in natural-deduction and sequent theories whose
  quantifier rules leave witnesses open. A witness left open by one
  generated step is carried into the steps below it, not dropped. An `ax`
  leaf may fix a witness on both sides of the turnstile at once. Every child
  proof of an open subgoal is offered to the parent in turn, so a parent
  that rejects one witness choice can accept the next. The eigenvariable
  condition is enforced while witnesses are being chosen, not only by the
  final check. A context member that is a principal formula (`not_left`'s
  `g , ¬ a`) no longer makes a rule count as multiplicative. A new bench
  fixture, `nd_fol`, runs the Tait battery in classical natural deduction.
  It is found in full at the default settings, including the drinker
  paradox from an empty context.

### Fixed

- `auto?` forward saturation (`@auto forward`) now canonicalizes the
  theory's ACUI combiners in every derived fact. In a sequent theory a
  fact reached along two routes used to keep two context bracketings
  (`g , g ⊢ p` and `g , (g , g) ⊢ p`), so the derived pool grew
  exponentially with chain length and a derived fact whose context was
  not in the goal's normal form never matched the goal. A five-fact
  transitivity chain that missed after ten seconds is now found in
  forty milliseconds; the search corpus is unchanged.
- `auto?` forward saturation could derive the goal and still miss it. When
  one family fact from a `∀` hypothesis was instantiated at different
  witnesses along a single nested path of a proof recipe (a transitivity
  chain of six or more facts), the rendered proof reused the outermost
  witness in the inner instantiation and failed validation. Each layer of
  a recipe now renders with its own witnesses; the search corpus is
  unchanged.
- Inferring a rule whose context binders are fixed only by the conclusion
  (an elimination such as `or_elim` on a goal, as `auto?` probes it) no
  longer enumerates every way to spread the context's members over the
  binders and compares the results pairwise. Each member's choices are
  independent of the others', so the solver resolves them member by
  member; the chosen bindings and the ambiguity warning's solution count
  are unchanged. A four-member context under a three-binder rule used to
  produce 2401 candidates, and one `auto?` search grew past 6 GB and was
  killed.
- `auto?` now charges the binder inference it runs on each candidate to the
  call's work budget and stops that inference the moment the budget is
  spent. The budget used to be checked only between candidates, so a single
  candidate whose inference fanned out without bound could run past memory
  before the search noticed; it now degrades to an ordinary budget miss.
- Checking a proof line crashed with a stack overflow when a definition's
  body reduces to one of its own arguments (`def left (a b: wff): wff =
  $ a $;`) and a line's statement could be folded back into it. Such
  definitions are no longer tried as folding targets.
- Four gaps in how nested inline applications get their binders were
  closed, so these lines now check without explicit bindings:
  - An inline premise whose hint from the enclosing rule and whose sibling
    premise differ only up to ACUI (`raa [not_elim [l1, and_left [#1]]]`).
  - A rule whose principal formula could be either of two context members
    (`not_left` against `~ (a /\ b) , ~ c |- bot`). The checker used to
    claim the first member and starve the inline minor that needed it. It
    now retries with each competing member.
  - An inline rule with an omitted binder inside a context member
    (`imp_intro (g := $ emp $) [#1]`). Its implicit conclusion now falls
    back to ACUI-aware inference.
  - An inline minor under a `@view` rule while the rule's own premise is
    still blocked on an open witness. The minor now takes its hint from the
    view premise.
- An `auto?` child proof that failed its final re-check could end the whole
  search with an error. It now counts as a miss for that child, and the
  search continues.

## [0.0.11] - 2026-09-20

### Added

- Proof-local definitions take the same `--|` directives as an `.mm0` term
  (`@acui`, `@conversion`), so a local operator can carry its own ACUI
  bundle with the laws proved as lemmas beside it. A public definition's
  body filler still takes none; those belong on the `.mm0` declaration.
- Local notation. A proof-local definition may be given `prefix`, `infixl`,
  `infixr`, or general `notation` in the `.auf` file, written exactly as in
  an `.mm0` file. Later proof lines, lemmas, and definitions may use the
  token, and hovers, goal displays, and completions pick it up; the `.mm0`
  file and the MMB never see it. Only proof-local definitions may be named;
  notation for a term the `.mm0` file declares belongs in the `.mm0` file.
  When a later `.mm0` declaration collides with a proof-side token or
  precedence level, the diagnostic names the proof-side declaration.

### Fixed

- Proof search (`auto?`, `exact?`, `apply?`, and the code actions built on
  them) failed outright in any theory whose `@recover` or `@abstract`
  crosses sorts through a coercion, such as a two-sort first-order theory
  with separate variable and name sorts: the search's environment never
  learned the file's coercions, so it rejected the annotation the compiler
  accepts. The search now sees the same coercions as the compiler, and its
  candidate pre-filter no longer discards a recovery through a coercion.
- A broken declaration or lemma earlier in the file (a malformed `.mm0`
  statement, a rejected annotation, a duplicate name, a lemma that does not
  check) silently disabled proof search for every theorem after it. The
  search now skips the broken item the way the editor's analysis does, so
  only the target theorem itself has to be intact.
- An `.mm0` statement, notation declaration, or coercion that named a
  proof-local definition was accepted by the compiler, so the `.mm0` file
  no longer verified on its own. It is now rejected at that statement with
  the local definition named. A public definition's filler body may still
  use local definitions; it never appears in the `.mm0` file.
- Search placeholder status, the search code actions, and the unpack code
  action stopped at the first proof-local definition (or notation) in the
  file, so lines after it had no status, no suggestions, and no unpack
  offer. They now skip local items and reach every block.
- The `@aufbau/compiler` and `@aufbau/verifier` packages copied both inputs
  into the WebAssembly instance before guarding against failure, so when the
  second copy could not be allocated the first was never freed. Every input
  a call acquires is now released however the call ends.
- When a rule application matched only by unfolding a definition with a
  hidden binder, and the sort's `@vars` pool had no spare token to name that
  binder, the compiler reported a later matching tier's generic "one of the
  rule's variables could not be determined" instead. It now stops at the
  exhausted pool and says so, the same way it already did when the sort had
  no pool at all.
- A `@view` rule whose bound binder is hidden behind a definition in the
  goal (`t ∈ A ∖ B` against a view stated on `t ∈ {x ∈ A | p}`) could only
  be applied when the rule also carried a `@recover` naming that binder as
  its hole, even when the recovered argument was already visible in a cited
  premise: the view's solution for the hidden binder was discarded before
  the raw rule was matched, and the raw hypothesis `[x/t] p` cannot be
  matched with `x` and `p` unknown. The view's solution is now carried
  through, so such rules apply without the redundant annotation.
- The same shape without a `@view` failed too, for a different reason: the
  inference session matched a rule's hypotheses before its conclusion and
  gave up on the first hypothesis that did not match, so the open `[x/t] p`
  premise was tried before the conclusion had determined `x` and `p`. A
  hypothesis that does not match yet is now retried after the conclusion.
- A rule whose premise or conclusion places a substitution to the left of
  the subterm that fixes its binders, as in `[x/t] p → t ∈ {x ∈ A | p}`,
  could not be applied without a `@view`: the matcher walked the formula
  left to right and gave up at the substitution before `x` and `p` were
  known. A subterm whose head has `@rewrite` rules and whose binders are
  still open is now set aside until its siblings have bound them, then
  settled by instantiation and normalization. The `sep_intro_imp` rules in
  the Zermelo demos no longer need their views.
- The registry snapshot the compiler takes before each declaration, and
  restores when the declaration fails, omitted `@conversion` and `@compute`
  rules and shared its rewrite lists with the live registry. In the editor,
  a broken declaration could then drop every conversion rule declared before
  it for the rest of the file, and rules declared after the snapshot could
  leak back into it. The snapshot now copies every rule family.

## [0.0.10] - 2026-09-13

### Added

- Doc comments. `--|` can be used to write documetnation. Doc lines and `@` 
  annotations may be mixed in any order; consecutive doc lines form one 
  paragraph, and an empty `--|` line starts a new paragraph. The language 
  server shows the doc comment when the name is hovered and in completion 
  lists. The editor web component's statement popover renders it above the 
  signature, with backticks as code spans. Proof-side definitions accept doc 
  comments.
- GitHub releases are published from a version tag, with the body taken
  from that version's section of `RELEASE_NOTES.md`.

### Changed

- Hovers show every `--|` annotation of a declaration ahead of its
  signature, where they previously echoed only `@view` lines and summarized
  the rest by name.
- The editor draws the premises and conclusion of a goal row as boxed
  formulas separated by `▸`, in the cell header, the index panel, and the
  statement popover alike.

### Fixed

- ACUI canonicalization assumed its operands were already canonical, so a
  right-associated but unsorted tree could canonicalize to a non-canonical
  one. An `@abstract` pattern plug matching over an ACUI operator whose
  canonical order differed from the source order then failed its
  representative comparison and reported a missing binder assignment. Both
  operands are now canonicalized before merging.

## [0.0.9] - 2026-09-13

### Added

- `sorry!` as a proof-line justification. `l1: $ p -> q $ by sorry!`
  admits the goal without a rule; later lines may cite the admitted line,
  and the block is otherwise checked as usual, including the final match
  against the declared conclusion. The compiler reports a warning at each
  admitted line, so `-Werror` refuses the build, and `abc` exits with
  status 3 after writing the output. The MMB carries a `Sorry` instruction
  at that line only, so the verifier checks every other step. `sorry!`
  takes no bindings, references, or holes, and it is not accepted in a
  reference slot. The editor withholds its seal on a cell with an admitted
  line and marks it "admitted with sorry! · not verified"; the language
  server hovers `sorry!` and offers it alongside the search tactics. See
  the manual's "Admitting a line".
- Pattern plugs for `@abstract`. The two plug slots accept a `$ … $`
  pattern over the view binders in place of a bare binder name, so a
  replacement rule with no equivalence premise, such as De Morgan's law
  applied anywhere in a formula, can find its own site:
  `--| @abstract r p q x $ ¬ (A ∧ B) $ $ ¬ A ∨ ¬ B $`. The walk tries
  the plug pair at each position before descending, so the outermost site
  wins; one substitution is shared by every site, and the binders the
  patterns solve are committed to the view state. A bare name is the
  trivial pattern of one already-solved binder, so existing rules behave
  as before. Two diagnostics come with it: `AbstractPatternNoSite` when
  the walk finds no site, and `AbstractPatternConflict` when two sites
  disagree. See `docs/view_recover.md` and the manual's "Plugs as
  patterns".

### Changed

- The verifier continues past a statement admitted with `sorry` instead
  of stopping at it. Every other statement is checked, and `mm0-zig` then
  names each admitted theorem and exits with status 3, as mm0-c does; a
  malformed statement after an admitted one is still reported as the
  error. The verifier package reports the same outcome as `SorryUsed`
  with a count of admitted statements, which the web demo shows as a
  warning rather than a failure.
- The compiler package's result carries warnings in `diagnostics` on a
  successful compile as well as on a failed one.
- The manual's prose was revised throughout.

### Fixed

- When a `@view` rule's plain match succeeded modulo rewrites but left
  binders unsolved, the inference ladder reported a bare missing-binder
  error instead of the view's more specific derived-binding error. The
  derived error now wins.
- The editor's hanging indent for wrapped proof lines lost to
  CodeMirror's theme stylesheet, which pulled the first row of a wrapped
  line out of the editor and clipped it.

## [0.0.8] - 2026-09-08

### Added

- `@conversion` rules may be conditional. A direction-annotated theorem
  can now carry hypotheses; they enroll as premises, and a match fires
  only once every premise is already established in the egraph, so
  saturation remains a fixpoint computation rather than a proof search
  and a saturated miss is still a forced negative. An equational premise
  discharges when its two sides share an e-class, and its proof is the
  extracted chain between them. Any other premise discharges when its
  class is *proven*: every hypothesis and earlier proof line seeds its
  own class, and `@congr` spreads the property, so `b ≠ 0` counts as
  proven under `a ≠ 0` and `a = b`. A match whose premises do not yet
  hold is deferred rather than consumed, so a premise that becomes
  provable only after another rule fires still licenses the rewrite. A
  binder occurring only in a hypothesis is rejected at enrollment —
  after the match the premise would not be ground, and discharging it by
  lookup would be a join. See `docs/rewrite_system.md`.
- `cardano`, a demo theory that proves Cardano's formula for the
  depressed cubic with `conversion?` doing the algebra. The theory is a
  field written for the egraph: `@acui` on `+` and `*`, the ring
  identities as `@compute` folds, division as an unfolding definition,
  `mul_inv` conditional on `a ≠ 0`, and the numeral `3` transparent as
  `1 + 1 + 1` so the three cross terms of a cube collect against `3uv`.
  There are no root-extraction operations: the radicals are variables
  pinned by hypotheses, and the theorems check the algebra behind the
  formula. Every proof body was produced by a one-line `conversion?`
  goal, kept in a comment beside it. The fixture ships in the web demo.
- `tests/mmb_mutants/`, a fixture directory of hand-mutated MMB files
  paired with the `.mm0` they claim to prove. These pin verifier
  verdicts that only a malformed binary can exercise, with mm0-c as the
  oracle for each.

### Changed

- An unrecognized annotation is a warning rather than an error, and is
  reported at every attachment site — sorts, terms, and assertions, and
  also where an intervening notation command drops it. Only `@acui` and
  `@conversion` reach the rewrite registry. `@syntax` is accepted
  everywhere without being read, so grammar metadata for an external
  front end passes through cleanly. A file annotated for another tool
  now compiles with warnings instead of failing.
- A token may be declared infix only once. Two `infixl`/`infixr`
  declarations of one token generate grammar productions differing only
  in the term constructor, so a math string using it has two parses. The parser 
  now rejects this type of ambiguity. A constant shared between `notation` 
  commands is unaffected: interior constants are matched positionally, not 
  dispatched on.

### Fixed

- The verifier accepted a proof of any provable statement for any
  declaration. A theorem's proof stream ran, but its own unify stream
  was never replayed against the result, so neither the conclusion nor
  the `Hyp`-introduced hypotheses were checked against what the `.mm0`
  file declared. Both `verifyThm` and `verifyAxiom` now run a
  statement-end unification pass mirroring mm0-c's `UThmEnd` mode, in
  which `UHyp` pops the hypothesis list LIFO, `UDummy` is rejected, and
  the stream must leave both the hypothesis list and the unify stack
  empty.
- The verifier let a statement cite itself. The statement loop passed
  the current term and theorem counts plus one as the available count,
  so a theorem could prove itself with `Thm self` and a definition could
  mention itself in its value or unify stream. mm0-c bumps its counters
  only after a statement verifies and rejects both; the counts are no
  longer incremented early.
- `sorry` in a conversion position passed unrecorded. `ConvSorry`
  discharged its obligation without setting the flag that fails the
  statement, so a proof could be completed by an admitted conversion and
  still verify; `sorry` in a definition is now rejected outright rather
  than checked after the fact.
- `conversion?` extracts through classes that contain themselves, which
  the Cardano resolvent needs: a route whose destination is inside the
  goal's own class is rendered in a second pass, taken only after the
  default extraction fails. Alongside it, a def leaf opens into an ACUI
  bag during line checking, structured pattern members claim sub-bags of
  a seeded bag, a bag binder reserves slots for later pattern members
  and enumerates from its class's bag nodes, a nested view survives an
  intern-time splice that dissolves a mixed class, chains extract from
  the refreshed seed term, and the `@compute` fold ledger is keyed by
  splice-twin component.
- A bare-binder fold target is no longer misclassified as a self-loop
  and allowed to consume its own redex, which had let splice twins
  multiply and made one Cardano goal roughly twenty times slower than it
  needed to be.
- Multi-line compiler diagnostics keep their line breaks in a browser
  proof cell instead of collapsing into one run-on line.

## [0.0.7] - 2026-08-22

### Added

- `conversion?` can now perform alpha conversion. `@conversion alpha`, enrolls 
  an alpha-renaming lemma like `(all x p) <-> (all y (sb x y p))`. a pairing
  scheduler compares same-head binder instances already in the egraph
  and, when one denotes the other under a lexical renaming of bound
  atoms, fires the lemma with the fresh binder instantiated to the
  partner's atom. Renamings nested several binders deep close outside-in, once 
  the enrolled substitution calculus can push an image through an inner binder; 
  where it cannot, the pair simply never merges and the search reports a
  saturated miss rather than a forced negative. The `herbrand` fixture
  carries the battery, alongside its rules of passage. See
  `docs/rewrite_system.md`.
- `@recover` and `@abstract` can now hoist terms through sort coercions. A 
  theory may keep quantifiable variables and proper names in separate sorts, 
  both coercing into terms; the recovery walk now compares a quantifier body
  on the variable side against a concrete instance on the name side and
  re-sorts the recovered subtree through the coercion graph, instead of
  refusing the cross-sort correspondence.
- Eigenvariables of two-premise elimination rules are inferred from the
  premise context split. An existential elimination's eigenvariable
  occurs only in its second premise, never in the conclusion, so nothing
  in the goal determines it: hypothesis-first matching splits the
  premise's context, the slack conclusion binder is assigned the
  residual, and the rule's `@recover` reads the name back out of the
  assumed instance. Such proofs no longer need explicit bindings.
- `zach`, a two-variable-sort first-order natural deduction theory after
  the proof system of *forallx: Calgary*. Quantifiable variables and
  names are distinct sorts that both coerce into terms, and the
  eigenvariable provisos on generalization and existential elimination
  are not side conditions but MM0 dependency typing — the context and
  conclusion binders simply may not depend on the name. Predicates take
  an argument sequence rather than a single term, so `F(a)`, `R(a,b)`,
  and `R(a,b,c)` are all well-formed with one predicate letter: the
  sequence combiner is declared associative and nothing else, since
  argument order and multiplicity are meaning-bearing, while contexts
  keep the full `@acui` treatment. No proof in the fixture carries an
  explicit witness or eigenvariable binding.
- The manual is published at <https://grahamlk.me/Aufbau/manual> and
  linked from the README.

### Changed

- Hypothesis binders must follow all variable binders in a `.mm0`
  source. mm0-c enforces this ("hypotheses must follow variables") and
  the grammar in the specification does not, so the interleaved form
  compiled here and was then rejected by the reference verifier. It is
  now a parse error naming the offending binder group; reordering the
  binders is always possible and never changes what the declaration
  means.
- A failed search explains itself in a browser proof cell. The
  language server's search-status diagnostics carry the diagnostic code
  `search-status`, which lets an editor that runs its own compile — the
  embedded cell does — pick them out of a published set and merge just
  those, so an `auto?` miss reports its reason where the reader can see
  it.

### Fixed

- Manual proof cells are wider than the prose column on wide screens and
  keep their left edge aligned with it, so long proof lines wrap less
  often and the page does not lose its margin. Two chapters that had
  drifted from what their cells actually do were corrected.

## [0.0.6] - 2026-08-16

### Added

- Two demo theories. `girard` is intuitionistic linear logic —
  multiplicatives, additives, and the exponentials — and turns on the
  contrast the other sequent demos leave implicit: its context
  annotation omits the idempotence slot, so a context is a multiset
  rather than a set, weakening and contraction are not admissible, and
  they return only under `!`. `reynolds` is System F as typing rules,
  with two binder levels and a small explicit type-substitution layer;
  the familiar side condition on ∀-introduction (the abstracted type
  variable must not occur free in the context) is not stated as a side
  condition at all — it falls out of MM0's dependency tracking. Both
  join the browser demo's theory picker, as does `diaconescu` (choice
  implies excluded middle), which the corpus already carried.

### Fixed

- `auto?` proves goals whose witness the proved instance erases.
  Eliminating a vacuous quantifier — `⊢ (∀ x s0) → s0`, where the bound
  variable does not occur in the body — needs a witness term that
  nothing about the goal can determine, precisely because substituting
  it changes nothing. The search minted the witness metavariable, found
  the resulting goal already fully solved without it, and then drove
  every branch into a validation failure for the unassigned binder, so
  such goals missed no matter how much budget they were given. A
  witness erased that way is now recognized as genuinely
  underdetermined and taken from the theory's `@vars` pool — the same
  last-resort invention the search already applies to witnesses that
  survive into the instance — and the emitted proof states the choice
  explicitly, as `by rex (t := $ u $)`.
- A deep `auto?` search no longer kills the WebAssembly instance. The
  three wasm executables now link with an 8 MiB stack, matching a
  native thread, and the search's recursive descent carries a
  call-stack guard: a branch that recurses close to the limit is
  abandoned and reported as an exhaustion, naming the ladder phase and
  depth it stopped in and advising a smaller goal (no search parameter
  raises this bound). Previously the descent could overrun the far
  smaller default wasm stack, which is not a trap but a silent write
  into linear memory — it corrupted the allocator, so every later
  compile in that session failed until the page was reloaded. The
  guard sits far above what real proofs reach: the deepest corpus in
  the test suite peaks at roughly a tenth of it.
- The manual's embedding chapter rendered its literal `aufbau-…`
  examples as live editor cells instead of showing them as markup. An
  ordinary code fence that contains an `aufbau-…` fence is now copied
  through as prose, and the CI check that compiles every live cell
  counts only cells the preprocessor actually generated.

## [0.0.5] - 2026-08-13

### Added

- Diagnostics in German. A single binary embeds a complete message
  catalogue per language: select with `--lang de` (or the `ABC_LANG`
  environment variable) on the CLI, or pass `locale: "de"` to
  `loadCompiler`, `loadLspServer`, or `loadLspServerWorker` in the
  WebAssembly packages — `setLocale` switches at runtime, and the
  language-server worker transport forwards it. Everything the
  compiler says is localized: error and note prose, context lines,
  and the error/warning/note framing labels. An unknown locale name
  leaves the language unchanged, and the JS loaders degrade silently
  to English when paired with an older wasm build.

### Changed

- Diagnostic text renders from one catalogue shared by the CLI, the
  language server, and the WebAssembly compiler, so the frontends
  can no longer drift. The WebAssembly compiler's JSON `message`
  field now carries the fully rendered diagnostic; it was
  summary-only, so detail lines never reached the web editor.
- Every error that can reach a diagnostic now has a written,
  catalogued message. Raw Zig error identifiers no longer leak into
  diagnostics: user-reachable conditions that lacked prose (notation
  precedence conflicts, coercion diamonds, sort-count limits, …) got
  real messages, and internal conditions render as "internal error:
  …; please report this" instead of a bare identifier.
- `conversion?` emits substantially shorter proof chains. Extraction
  now prefers routes that traverse directed rules (`@compute`, or a
  theorem enrolled in one direction) along their reducing direction;
  the lowering reorders commuting steps so a rule's rewrite cascade is
  not split by a sibling subtree's reduction, letting big-step groups
  absorb whole cascades; a line identical to one already emitted
  cites the earlier label instead of restating it; and once the
  `@compute` fold reaches fixpoint, a redex whose operand was
  meanwhile out-reduced re-fires on the reduced form (gated to
  half-size-or-smaller redexes, so Y-style cyclic classes never
  churn), giving the recorded graph forward routes where it previously
  forced backward detours. The transport frame is compressed too:
  instead of lifting every step to the formula root and joining with
  the formula relation's `trans` there, consecutive steps compose
  with their own sort's `trans` at the deepest position they share,
  and each composed run lifts through the enclosing congruences once
  — the way a person composes equalities with `eq_trans` and
  transports the result once. And when the AC operator is also
  declared `@acui`, rearrangement proofs are elided outright:
  re-treeing seams, assoc/comm splices, and unit-law clears emit
  nothing, because the line check's own normalized validation
  re-derives them wherever a join or congruence spans the gap. On the
  manual's lambda-calculus examples: the Y-combinator fixpoint chain
  drops from 35 lines to 12 (the hand-written proof's shape), Church
  `2·succ` application from ~185 to 16 (a pure forward evaluation),
  Church `1 + 1 = 2` from ~2160 to ~100, and the 16-digit carry
  cascade from ~1670 to ~120.

### Fixed

- A normalizer failure inside `conversion?`'s big-step commit gate (for
  example, a `@rewrite` redex sitting under a term with no `@congr`)
  killed the entire search instead of falling back to elementary proof
  steps. The gate now declines the group on such failures, and it
  replays the checker's acceptance test exactly — the same normalized
  comparison, run cold per line — where it previously approximated it
  with a long-lived normalization cache that could accept a line the
  checker's per-line step budget would stop short of.
- The big-step `@rewrite` normalization used by proof search's
  definitional matching skipped redexes buried inside already-concrete
  subtrees — the shape rule instantiation and definition unfolding
  routinely produce — reporting "no reduction" on expressions it could
  in fact reduce. Such subtrees are now opened and normalized like any
  other.
- Two gaps in `conversion?`'s equation-goal path. An equation goal
  whose sides converged during seeding no longer stops saturation for
  good: if the direct equation proof cannot be extracted or lowered, the
  search now resumes saturating toward a pool reference on the same
  iteration budget instead of reporting a miss. And a goal whose
  seed-time sides converged but whose post-saturation extraction rebuild
  degraded (an AC splice) is now reported as "conversion found, proof
  not extracted" rather than as a flat miss.
- The def_ops unit-test suite runs under `zig build test` again. It had
  silently run zero times since an April test reorganization routed it
  through a cross-module reference the test runner never collects. The
  accumulated rot is repaired: fixture theories updated to current
  enrollment requirements, and expectations that predated the hidden-dummy
  witness rules (bound, distinct, capture-free — matching MMB `UDummy`)
  rewritten to pin the sound behavior instead.

## [0.0.4] - 2026-08-06

### Added

- The Aufbau Manual, at <https://gleachkr.github.io/Aufbau/manual/>: a
  book-length guide with live proof-editor cells throughout, so the
  examples compile in the browser as you edit them. It runs from a
  first proof through the MM0 and `.auf` languages and a section on
  designing theories (equality and normalization, ergonomics, views
  and recovery, powering search, computation), to five worked theories
  — a Hilbert calculus, natural deduction, Peano arithmetic, the
  lambda calculus, and program correctness — plus embedding guidance
  and reference appendices for the annotations, search parameters, and
  grammars. CI compiles every live cell and diffs the outcome against
  a recorded baseline, so the manual's examples cannot silently rot.

- Named hypothesis references: `#h` cites the hypothesis declared by a
  named binder in a theorem or lemma header (`(h: $ a $)`), anywhere a
  positional reference like `#2` is legal. Arrow-form hypotheses have
  no name and stay positional. A reference matching no hypothesis
  binder is an error, as is an ambiguous one — duplicate hypothesis
  names are rejected only when actually cited by name. The language
  server validates, hovers, and completes named references like
  positional ones.

- `conversion?` proves equation goals directly. When the goal line is
  itself `rel(lhs, rhs)` for a registered `@relation`, the two sides
  are seeded as terms in their own right, and joining them proves the
  line with no reference at all: the chain rewrites `lhs` into `rhs`
  and the goal is restated as `trans [refl, chain]` (one `symm`
  instead when the chain lowers in the reverse orientation). A
  computation like `$ 2 + 2 = 4 $ by conversion?` no longer needs a
  grounding `$ 4 = 4 $ by refl` line — and since no transport is
  involved, the form works even for sorts whose relation bundle
  declares no transport rule.

- Big-step lowering for computational conversion chains. When the
  theory also enrolls `@rewrite` rules, a fold step whose result
  spawns a rewrite cascade — a `beta` whose conclusion is a
  substitution redex — is emitted as one line stating its conclusion
  in rewrite-normalized form, and line-check conclusion normalization
  re-derives the absorbed cascade: the same mechanism that lets a
  hand-written proof cite `beta` with the reduced conclusion. Steps
  the `@rewrite` registry cannot re-derive (`@conversion` citations,
  pool equations, groups whose driving rule is itself a `@rewrite`)
  keep the elementary stanza form, and a group that fails to
  re-derive at lowering time falls back to elementary steps instead
  of failing the extraction. The same directed normalization also
  runs as a semantic step of the `auto?` ladder, so goals blocked
  behind an unreduced redex can match after normalizing.

- The language server offers `auto?`, `exact?`, `apply?`, and
  `conversion?` as completions wherever a rule name is legal — the rule
  position after `by`, and argument slots — so the tactics are
  discoverable from the editor rather than only from these docs. They
  sort ahead of the theory's own rules, and they are exempt from the
  applicable-rule filter that narrows rule completions to what the
  search can actually offer, since no rule filter can vouch for a
  placeholder.

### Changed

- `auto?` witness invention is now standing policy rather than a gated
  retry. An `@auto`-enrolled rule may be applied with the binders the
  goal does not determine opened as existential metavariables — in the
  main phases, at every depth, with the metavariable carried into
  nested sub-goals. Un-enrolled rules get a constrained form of
  opening as a last-resort retry after the ordinary candidates miss:
  the child proof must fully determine the unknown by read-back,
  nothing carries into nested openings, and nothing is invented.
  Principal enumeration — trying each concrete goal member as an
  ambiguous rule's principal formula — is now purely structural and
  runs for any rule as a final split fallback, no annotation required.

- Diagnostics were reworked against a graded battery of beginner
  mistakes. Citing a term or definition as a rule, citing a proof-line
  label as a rule, citing a line that comes later, and leaving a
  search placeholder in a finished proof each name the
  misunderstanding ("this name is a term or definition; it can appear
  inside formulas but cannot justify a proof line"). A conclusion
  mismatch states both sides — "the theorem concludes: …" against
  "the last line proves: …" — and says when the two fail to match even
  with definitions unfolded and after normalization. Math-string parse
  failures are sort-aware: an assignment or statement that does parse
  under a different sort is reported as exactly that ("the assignment
  parses, but as sort 'wff'; this binder expects sort 'nat'"), a
  statement of a non-provable sort is named directly, and a token that
  is neither a variable of the theorem nor a notation of the theory is
  said to be that, with a missing-semicolon hint for the classic
  run-on declaration.

### Fixed

- More than 55 bound variables in scope is now an explicit error, in
  both the MM0 parser and the MMB verifier. 55 is the dependency
  bitmask's limit; beyond it, dependency bits were silently truncated,
  so a proof violating a dependency condition on a later bound
  variable could pass verification. (mm0-c's corresponding guard has
  an off-by-one that admits a 56th; the strict cap is deliberate.)

- MMB dependency masks for definitions are emitted in the spec's
  bound-variable index space. MMB numbers dummies after all arguments,
  but the writer indexed masks in source binder order, so a definition
  declaring a dummy before a bound binder emitted masks that mm0-c
  rejects ("bad binder deps"). The writer now emits spec-space masks,
  definition-body checking and the cross-checker compare in matched
  spaces, and a regular argument depending on a dummy — unrepresentable
  in MMB — is an emit-time error instead of a corrupt mask. The
  regression fixture is verified by abc, mm0-zig, and mm0-c; MMBs
  compiled by earlier releases from such definitions should be
  recompiled.

- Result-sort dependency lists (`term fresh {x: tm} (e: tm): tm x`)
  are honored end-to-end. They were previously discarded after
  parsing, so a definition whose body kept `x` free could declare a
  result type that hid it — laundering a real dependency away. The
  parser keeps them, definition-body checking enforces that the body's
  free variables are among the declared ones (superset declarations
  remain legal, mirroring the verifier), the MMB writer emits them,
  and the cross-checker compares them. Verified against mm0-rs and
  mm0-c in the accepting and both rejecting directions.

- `prefix` and `notation` declarations whose final argument parses at
  the operator's own precedence now register that precedence level as
  right-associative, as mm0-c does. Such an operator plus an `infixl`
  at the same level is an ambiguous grammar that abc previously
  accepted — and could then parse math strings differently from mm0-rs
  and mm0-c.

- Alpha-freshening repair handles several blocked binders at once. A
  cited rule that needed multiple bound variables renamed
  simultaneously previously failed after repairing only the first.

- Binder inference can bind a rule binder to a definition's hidden
  dummy variable when the written term exposes it only through a
  transparent unfolding; such lines previously failed to infer.

- The symbolic search engine no longer leaks a small buffer on every
  rewrite-rule instantiation.

- Language-server hover and completion for annotations list the full
  current set; annotations added after 0.0.1 (`@conversion`,
  `@compute`, and others) were missing.

- Hypothesis references resolve correctly through multi-name binder
  groups. A group like `(h1 h2: $ a $)` declares one formula for two
  hypotheses, but the language server paired hypotheses with formulas
  one for one, so every name after the first in a group took the
  following formula — and the last took the conclusion. Hovering `#h2`
  showed the wrong statement and go-to-definition jumped to the wrong
  place, for named and positional references alike. Named references
  now also jump to their own binder token rather than the group's last
  name, and both hover and completion resolve through the same
  resolver the compiler applies to a written proof, so the editor
  accepts and rejects exactly what a proof does. The compiler was
  never affected.

- Completion responses are now a `CompletionList` with
  `isIncomplete: true` rather than a bare item array. The server has
  always filtered rule completions by what the proof search can actually
  apply at the cursor, so `by a` and `by m` yield genuinely different
  rule sets — not two filterings of one list. Returning a bare array
  told clients the opposite: that the list was complete and could be
  narrowed locally as you kept typing, which could leave a stale or
  empty popup with no follow-up request. Clients now re-query per
  keystroke, which measures at under 55 ms across the fixture corpus
  (55 ms on a 145 KB proof, single digits on a small one). Typing a
  placeholder skips the applicability search altogether, since a list of
  search tactics has nothing the search could filter out.

- Typing `?` now narrows completion to the four search tactics instead of
  listing every rule in the theory alongside them. No rule name can
  contain a `?`, so once the token holds one the reader has committed to
  a placeholder. This is done on the server rather than left to the
  client: editors disagree about whether `?` belongs to a word, and the
  ones that say it does not were showing the whole unfiltered list.

- The language server now declares `?` as a completion trigger
  character. Clients only open the completion popup on identifier
  characters unless the server says otherwise, and some close it as soon
  as a non-word character lands in the token — which is exactly the
  keystroke that finishes `auto?`.

- A proof line that does not parse no longer costs the reader the rest
  of its block. The language server indexed a proof block all or
  nothing, so a single half-typed line — the normal state of a file
  being edited — left the whole block with no completions, no hover, no
  outline entries, and no go-to-definition, right when they are most
  wanted. The indexer now recovers line by line, keeping the broken
  line's label and goal so the lines after it can still cite it. The
  analysis path recovers the same way, so code actions and searches
  survive a broken sibling line. The compiler is unchanged: a broken
  line is still an error there.

- Completing a proof rule over an existing search placeholder now
  replaces the placeholder's trailing `?` too. Accepting `exact?` over
  `auto?` previously left `exact??`, because the completion token
  stopped at the `?`.

- `@aufbau/lsp` can now be loaded straight from a CDN. Browsers refuse
  to construct a Web Worker from a cross-origin script, and CORS does
  not lift that, so `loadLspServerWorker()` previously threw a
  `SecurityError` whenever the package was served from somewhere other
  than the page's own origin — an embedding page got a plain editor with
  no hover, completion, or proof search, and had to supply its own
  worker to get them back. It now detects the cross-origin case and
  boots the worker from a same-origin `blob:` URL that imports the real
  module, which leaves `import.meta.url` (and so the sibling
  `lsp.wasm`) pointing at the CDN. Pages with a Content-Security-Policy
  need `worker-src blob:`; callers who pass their own `options.worker`
  or `options.workerUrl` are unaffected.

## [0.0.3] - 2026-07-23

### Added

- `@compute` annotation: enrolls a hypothesis-free `rel(lhs, rhs)`
  theorem (one direction token, `ltr` or `rtl`) as a computational rule
  for `conversion?`. Compute rules are excluded from
  general equality saturation and applied by a directed fold scheduler
  inside the same egraph: each e-node reduces its designated redex once
  (first fresh match in rule declaration order), and the fold runs to
  fixpoint before each saturation iteration under its own round budget.
  Theorem variables of the enclosing theorem are inert constants to the
  fold, so `x + 0` reduces by an enrolled zero law just like a
  constant sum does. Rules with bound binders enroll too, provided the
  chosen direction binds every binder from the matched term (a fold may
  consume a quantifier, never invent one); their variable-dependency
  side conditions are enforced by the same match-admission gate as
  `@conversion` rules.
  This makes terminating computations — digit-addition tables with
  carries are the motivating case — cost linearly many folds instead of
  the exponential closure undirected saturation explores: the
  carry-cascade table that previously ground a widened search to a
  budget-limited fixpoint now folds 16-digit sums to a found, verified
  chain at plain defaults. Fold steps lower as ordinary rule citations.
  Because the fold commits to one reduction order, a saturated miss
  with `@compute` rules enrolled is reported as NOT a forced negative.
  See `docs/rewrite_system.md`.

### Fixed

- `conversion?`'s dependency gate now honors DECLARED variable
  dependencies. A theorem variable such as `(m: tm y)` depends on the
  bound variable `y` through its binder declaration alone, with no
  structural occurrence the egraph could see, so a rule match whose
  side condition required avoiding `y` was admitted anyway — the search
  could claim a capture-unsound goal proven and emit a chain the
  verifier rejects with a dependency violation. Both match admission
  and extraction's representative selection now consult declared
  dependencies, so such matches defer honestly (the lambda-calculus
  test battery's capture case pins the behavior).
- `conversion?` proof extraction no longer fails or miscites rule
  instances on self-containing classes minted by vacuous rewrites
  (`x + 0 = x`, vacuous quantifier drops, vacuous substitutions —
  any rule that unions a node with its own child class). Rendering a
  rule edge's bindings from class representatives could pick a member
  from elsewhere in the chain being explained (a circular obligation
  the alignment guard then kills) or pair endpoint renderings from two
  different members of one class (a citation that is not an instance
  of the cited rule). Edge rendering now pins bindings to the chain's
  in-hand subterms when they denote the recorded classes, retries a
  failed alignment once preferring the newest member for
  self-referential bindings, and never overwrites a pinned binding
  during endpoint anchoring.
- `conversion?` proof extraction no longer gives up when re-deriving a
  rule instance whose nested sum canonicalized differently at
  explanation time than when the rule fired (a class that later folded
  to a value stops splicing into enclosing bags, so re-instantiating
  the rule's target lands in a class its union never touched — carry
  rules that mint nested sums hit this on every chain). Bag-member
  claiming now falls back to structure-matching the rule pattern
  against the recorded members themselves.

- `conversion?` no longer exhausts memory (or grinds for minutes) when
  `@conversion` rules build nested results on top of AC-absorbed
  operators — a hex digit-addition table whose carry rules produce
  `((a + b) + 1) :x d` is the canonical case. Flattening a bag member
  expanded every reference to a shared class independently (the cycle
  guard only tracks the current path), so chains of nested sum classes
  made flat forms exponentially longer than the e-graph itself: the
  process died allocating tens of gigabytes at a few hundred e-nodes.
  Three bounds now contain the corner, each reported through the usual
  "NOT a forced negative" honesty note: a flat form longer than 256
  members is abandoned whole (the node keeps its unspliced shape), one
  iteration's rule matching shares a total enumeration budget instead
  of only per-call budgets, and a budget-capped iteration that changes
  nothing ends the search as a budget-limited fixpoint — the failure
  report says outright that raising `iters:` cannot help, instead of
  suggesting a larger value that would burn minutes to reach the same
  place. The pathological table now degrades to a capped miss in
  seconds even at `(iters: 80, nodes: 100000)`.
- `conversion?` no longer stalls permanently when an unrelated dense
  equation cluster floods rule matching. Saturation runs one iteration at
  a time (so a converted goal can stop the search early), but the ledger
  of already-applied matches was rebuilt from scratch every iteration: on
  hypothesis pools whose associativity/commutativity closure exceeds the
  per-iteration match budget — a handful of chained sums over symbolic
  variables suffices — each iteration re-collected the same
  already-applied rewrites, spent the whole budget re-confirming them,
  and never reached the matches that prove the goal. The search reported
  an iteration cap that raising `iters:` could never satisfy, with the
  e-graph frozen at a fixpoint. The ledger now persists across
  iterations, so each iteration's budget goes to new work: the
  interference case converges in a few iterations, and saturated misses
  are reported as such again.
- `conversion?` explanation extraction no longer diverges on
  self-containing e-classes. Rule sets that derive ground sums
  transitively (digit-addition chains over zero-padded numerals, or
  absorption/idempotence laws) can merge a class with a same-head
  compound of itself (`00 + 00 = 00`); extraction previously recursed
  without bound on such classes, so a provably convertible goal was
  reported as *"a proof chain could not be extracted from it (missing
  @congr coverage or a missing @relation transport)"* — with neither
  missing — and large instances crashed the language server
  (stack overflow) mid-session. Extraction now anchors rendered rule
  endpoints at each explanation edge's exact recorded nodes, keeps the
  redundant unions and congruent duplicates the explanation forest used
  to drop, and — when the forest's unique tree route through a cyclic
  class is inherently circular (an edge on the path re-poses the path's
  own endpoints as its child obligation) — retries the alignment over
  the shortest recorded detour. Already-extracting chains are unchanged
  (the tree route stays primary); the cyclic cases now emit ordinary
  verified chains; and pathological inputs degrade to a fast honest miss
  under explicit route/depth budgets instead of hanging or crashing.

## [0.0.2] - 2026-07-21

### Added

- `unpack` code action: the language server offers to rewrite a proof line
  containing inline rule applications into separate labeled lines, one per
  hidden application, with each new line's assertion filled in from the
  checked conclusion. Offered only when the document checks cleanly and the
  rewritten document does too.
- `auto?` failure reports: a failed search's placeholder diagnostic now
  explains how it failed — a definitive exhaustion of the space up to the
  depth limit vs. a truncation by the work budget or per-phase fuel (with
  the ladder phase and depth it died in), how many candidates were
  validated vs. accepted, the most-tried rules with their accept counts,
  and the concrete parameter to try next.
- Per-call `auto?` tuning parameters: `auto? (depth: 8, nodes: 512,
  fuel: 8192, budget: 13)` widens one search without moving the engine
  defaults (`budget` is in units of ≈1s of calibrated work; `0` uncaps).
  Invalid names/values get their own error diagnostics and are ignored.
  See `docs/proof_search.md`.
- `@conversion` annotation: enrolls a hypothesis-free theorem concluding
  `rel(lhs, rhs)` (for a registered `@relation`) as an equality-saturation
  rewrite, with an explicit direction token (`ltr`, `rtl`, or `both`).
  See `docs/rewrite_system.md`.
- `conversion?` search placeholder: builds an egraph from the goal and the
  reference pool, saturates the `@conversion` rules under `@congr`-gated
  congruence, and — when the goal is convertible to a hypothesis or an
  earlier line — replaces the line with an ordinary proof: the rewrite
  chain (rule instances, congruence lifts, `refl`/`trans`/`symm`) and a
  final transport citing the reference. A saturated miss is reported as a
  forced negative; capped runs suggest `conversion? (iters: N, nodes: M)`.
  See `docs/proof_search.md`.
- `conversion?` local equations: a hypothesis or earlier line whose formula
  is `rel(lhs, rhs)` for a registered `@relation` acts as a ground rewrite
  between its sides (the `simp [h]` analogue), cited directly in the
  emitted chain — no annotation needed. With no `@conversion` rules at all,
  `conversion?` degrades gracefully to a congruence-closure prover over
  the local equations.
- `conversion?` dependency safety: `@conversion` rules with bound binders
  (quantifier rules of passage, vacuous-quantifier drops) now respect their
  variable-dependency side conditions by construction. A rule match is
  admitted into the egraph only when the verifier's disjointness conditions
  have a satisfiable instantiation, and the emitted chain cites a
  representative that satisfies them — a local equation in scope can
  discharge a side condition. Misses caused by dependency constraints are
  called out in the failure report. Enrollment now also rejects `@congr`
  rules whose before/after binders under-declare the head term's
  dependencies, and `@relation` bundle rules with bound binders.
- `herbrand` demo fixture: Herbrand's rules of passage as `@conversion`
  axioms, with a battery of prenexifications and reverse prenexifications
  whose proofs were each generated by a single `conversion?` search —
  including a generalization that is only legal because a local
  equivalence certifies the formula is independent of the bound variable.
  Wired into the web demo's example picker.
- `@conversion assoc` / `@conversion comm` role tokens: instead of a
  direction, a `@conversion` annotation can certify that its theorem IS
  the operator's associativity or commutativity law (the exact shape is
  validated at annotation time). An operator certified both laws (with
  `@congr` coverage) is absorbed into `conversion?`'s term representation:
  applications intern as flattened, sorted multisets, so the AC laws cost
  zero saturation work and large conjunctions stay tractable — the tree
  representation's AC closure grows as `3^n` e-nodes and stops reporting
  forced negatives around seven atoms, where the absorbed representation
  stays linear. Emitted proof chains cite the certificate theorems in
  explicit re-treeing steps wherever a canonical form meets a written
  formula. See `docs/rewrite_system.md`.
- `@conversion unfold` / `fold` / `both` orientation tokens on definitions:
  a def can enroll its own equation `rel(definiens, head args)` for
  `conversion?` saturation, so goals separated by a definition boundary
  (one side folded, one side expanded) close without a hand-written bridge.
  Defs with hidden dummy binders may only enroll `fold` (`unfold`/`both`
  is an enrollment-time error): the fold direction binds the dummy to a
  variable already written in the matched term and is admitted only when
  that variable avoids every argument instantiation, while unfolding would
  have to invent a fresh witness at every match. Each def step lowers as a
  single `refl` line closed by transparent-definition unfolding. Defs are
  never enrolled implicitly. See `docs/rewrite_system.md`.

### Changed

- Diagnostics for failed rule applications now explain the failure in logical
  terms. When omitted rule arguments cannot be inferred, the report names the
  specific mismatch — which region (a hypothesis by index, or the conclusion)
  failed to line up, and the expected versus found shapes, pretty-printed with
  the theory's notation — instead of a single generic "could not infer"
  headline.
- When the structural/ACUI solver cannot complete a match, the report names the
  constraint that ruled out every remaining possibility, states that no way of
  filling in the rule's variables makes the premises match, and shows what the
  cited premise actually proves.
- Dependency-violation diagnostics are now phrased as logical constraints rather
  than raw dependency bitmasks. A clash between two bound variables reads "bound
  variables x and y must be assigned distinct variables"; an illegal occurrence
  reads "the rule does not allow p to mention the variable assigned to x", each
  followed by the offending assignments rendered in the theory's notation.

### Fixed

- The WebAssembly compiler now emits a valid JSON result buffer even when a
  diagnostic echoes a source token containing a JSON-special character. A bad
  math token such as `t\p` was previously copied verbatim into the diagnostic
  detail's `token` field, producing `"token":"t\p"` — an invalid JSON escape —
  so the `@aufbau/compiler` npm package's `JSON.parse` of the result threw and
  `compile()` failed on otherwise ordinary erroneous input. All string values
  in the result JSON (tokens, identifiers, messages) are now escaped.
- `conversion?` tree-mode matching is now memory-bounded. AC-style laws
  enrolled as plain rewrites (a `comm`/`assoc` role token without its
  partner law or `@congr` coverage falls back to ordinary both-way
  rewrites) could drive pattern matching combinatorial against
  merge-heavy e-classes, growing memory without limit until the process
  was killed. The per-match enumeration budget and the per-iteration
  retained-match budget now cover tree matching as well as AC bags, so a
  pathological rule set terminates as a capped miss with the usual
  honesty note ("NOT a forced negative") instead of exhausting memory.
- Capture-unfolding of hidden-dummy defs is now rejected at compile time.
  A stated unfolding whose dummy witness variable also occurs in one of the
  def's argument instantiations (e.g. `ex u (eq u u)` written for
  `somesame u` where `def somesame {.w} (a) = $ ex w (eq w a) $`) is not a
  definitional equality — MMB `UDummy` requires the witness to be disjoint
  from every argument substitution — but the compiler previously accepted
  it and emitted a proof the verifier rejected with `DepViolation`. The
  transparent-def matcher now tracks each expansion's argument dependencies
  and treats a captured witness as an ordinary mismatch, on both the
  written-line and binder-inference paths. See `docs/transparent_defs.md`.

## [0.0.1] - 2026-07-16

### Added

- Initial experimental release of the `abc` proof compiler and `mm0-zig`
  verifier.
- WebAssembly compiler and verifier packages for browsers and Node.
- Browser packages for the language server and embeddable proof editor.
- Hosted web demo.

See the [0.0.1 release notes](RELEASE_NOTES.md) for further details.

[0.0.23]: https://github.com/gleachkr/Aufbau/compare/v0.0.22...v0.0.23
[0.0.22]: https://github.com/gleachkr/Aufbau/compare/v0.0.21...v0.0.22
[0.0.21]: https://github.com/gleachkr/Aufbau/compare/v0.0.20...v0.0.21
[0.0.20]: https://github.com/gleachkr/Aufbau/compare/v0.0.19...v0.0.20
[0.0.19]: https://github.com/gleachkr/Aufbau/compare/v0.0.18...v0.0.19
[0.0.18]: https://github.com/gleachkr/Aufbau/compare/v0.0.17...v0.0.18
[0.0.17]: https://github.com/gleachkr/Aufbau/compare/v0.0.16...v0.0.17
[0.0.16]: https://github.com/gleachkr/Aufbau/compare/v0.0.15...v0.0.16
[0.0.15]: https://github.com/gleachkr/Aufbau/compare/v0.0.14...v0.0.15
[0.0.14]: https://github.com/gleachkr/Aufbau/compare/v0.0.13...v0.0.14
[0.0.13]: https://github.com/gleachkr/Aufbau/compare/v0.0.12...v0.0.13
[0.0.12]: https://github.com/gleachkr/Aufbau/compare/v0.0.11...v0.0.12
[0.0.11]: https://github.com/gleachkr/Aufbau/compare/v0.0.10...v0.0.11
[0.0.10]: https://github.com/gleachkr/Aufbau/compare/v0.0.9...v0.0.10
[0.0.9]: https://github.com/gleachkr/Aufbau/compare/v0.0.8...v0.0.9
[0.0.8]: https://github.com/gleachkr/Aufbau/compare/v0.0.7...v0.0.8
[0.0.7]: https://github.com/gleachkr/Aufbau/compare/v0.0.6...v0.0.7
[0.0.6]: https://github.com/gleachkr/Aufbau/compare/v0.0.5...v0.0.6
[0.0.5]: https://github.com/gleachkr/Aufbau/compare/v0.0.4...v0.0.5
[0.0.4]: https://github.com/gleachkr/Aufbau/compare/v0.0.3...v0.0.4
[0.0.3]: https://github.com/gleachkr/Aufbau/compare/v0.0.2...v0.0.3
[0.0.2]: https://github.com/gleachkr/Aufbau/compare/v0.0.1...v0.0.2
[0.0.1]: https://github.com/gleachkr/Aufbau/releases/tag/v0.0.1
