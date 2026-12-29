# Aufbau 0.0.23

Aufbau 0.0.23 adds support for tactic execution during compilation. A search 
with an `!`, for example `auto!`, can be compiled; the compiler runs it and 
checks what it finds. A theory can also define tactics of its own, in Lua. 
Also, large developments compile more than twice as fast, and the npm packages 
are about a quarter of their size.

## Highlights

### Tactic calls

Written with a `!`, a tactic is run by the compiler: `auto!`, `exact!`,
`ref!` and `conversion!` go wherever their `?` forms go, on a line or in a
reference slot (`mp [#1, auto!]`), and take the same parameters. The line
is checked with the proof the tactic finds, as if you had written it. A
call that doesn't find a proof returns an error, which gives its goal and says 
how the search ended. After an edit, the editor reruns only the calls that the
edit affects.

### Tactics in Lua

A theory `x.mm0` can define tactics of its own in a file `x.lua` beside
it. Its proofs, and those of every theory that imports it, use them like
the built-in ones: `rw! [l1]` in a proof, or `rw?` in the editor for a
suggestion.

```lua
tactic("weaken", function(goal, fact)
  if goal.head ~= "imp" or goal[2] ~= fact then
    fail "cite a proof of the consequent"
  end
  return rule.mp { cited[1], rule.h1 { a = fact, b = goal[1] } }
end)
```

A script can take terms apart and build them, match rules against a goal,
look up rules and facts, read the annotations of rules, add lines, and try
a proof or another tactic and go on if it fails. The proof it returns is
checked like any other, and the verifier needs neither the script nor
Lua, so a script does not have to be trusted. Scripts have no access to
files or the clock, and each call has a limit on its work and memory. The
manual has a new chapter, [Tactics in
Lua](https://gleachkr.github.io/Aufbau/manual/tactics-in-lua.html), whose
scripts can be edited in the page.

`abc`, the language server and the browser packages all load scripts. In
the editor component, `<aufbau-theory tactics="x.lua">` names one, and a
cell that holds a `<script type="text/lua">` lets the reader edit it.

Lua tactics are experimental: the functions a script can use may change.

### Compiling

Large developments compile much faster and in less memory. The Lean0
library, 964,000 proof lines, compiles in about 50 s where 0.0.22 took
more than two minutes, in 2.6 GB instead of 4.7 GB, and its proofs are
13% smaller. Proofs with many inline steps check about twice as fast where
their statements are long.

The wasm files of the npm packages no longer carry debug information,
which makes them about a quarter of their size or less.

### Search

`exact?` and `auto?` offer a proof for their slot alone wherever it checks
in the line as written, where they often rewrote the whole line. They find
proofs deep inside an inline proof that they missed or took seconds to
miss, search the whole line also when it holds another marker or a `?`,
and offer only proofs that check in the whole proof when a line has holes.

### Open goals and unknowns

An inline `?` offers the rules that fit its goal also where the line fixes
only part of it, as in `and_r [?]` or `mp [?, ?]`, and what an inline
proof states helps fix the goal of a `?` beside it. **Fill in available
unknowns** also writes the parts of a named unknown that the proof has
fixed: `?f` becomes `?f1 ∧ q`.

### The verifier

The compiler now has an MM0 parser of its own, and the verifier's is two
fifths smaller. `mm0-zig` agrees with `mm0-c` in four more places, among
them files with a damaged index, which it accepts, and files cut short,
which it refuses.

## Compatibility

Every proof case of 0.0.22 compiles or fails as it did there, and all of
Lean0's library still compiles. The search benchmark loses no proof, and
`auto?` proves two more of its 706 theorems from scratch.

In the browser, an inline proof may nest some 200 steps; deeper ones are
an error. Where nothing says which of two formulas a step uses and they
differ in a `@vars` variable, the checker takes the variable declared
first in `@vars`, so a line that relied on the old choice may need an
explicit binding. `abc compile` exits with status 3 for every proof with a
line admitted by `sorry!`; after 32 other warnings it exited with 0.

The MMB format is unchanged.

Aufbau remains pre-1.0 software; APIs and proof syntax may still change.

---

# Aufbau 0.0.22

Aufbau 0.0.22 is mostly about writing proofs in the editor. Named
unknowns become names the editor knows: one action writes in every value
a proof has found for them, they can stand for bound variables, and they
can be renamed and highlighted. An open goal is offered more of a
theory's rules. The browser language server can open one file of a large
library, and reports its progress. Hovers show only what the source does
not.

## Highlights

### Named unknowns

The **Fill in available unknowns** code action writes every named unknown
the proof has fixed as its value, on every line and binding that names
it, in one edit; open ones are left as they are. A named unknown may stand
where a term takes a bound variable (`∃ ?x ?p`), and a bound variable that
only named unknowns face on a line is named from its sort's `@vars` pool.
Rules with `@freshen` now help solve them. The language server treats a
named unknown as a name local to its proof: highlighting, renaming,
find-references and go-to-definition work on it, and its hover says
whether the check has fixed it.

### Open goals

The rules offered on an open goal `?` include those that split the
context and chain through a middle term, such as transitivity
`g ⊢ a = b > h ⊢ b = c > g , h ⊢ a = c`, with the middle term written as a
named unknown, and those whose `@view` waits on their premises, such as
∀E. A rule's bound variable that only its premises mention is written as
a named unknown instead of leaving the rule out.

### The browser language server

The browser language server reads imports that no open document answers
from files the page gives it (`setFiles`), as the native server reads
them from disk. A page can open only the file being edited: opening one
file deep in Lean0's library takes 191 MB this way, where opening it with
the 77 files it imports went past 4 GB. Its messages reach the page as
they are written, so a check that runs longer than a second reports its
progress. It rechecks a file when a missing import is opened, says when a
message could not be handled for lack of memory, and stays sound when it
runs out. Every diagnostic carries its error name as its code, so an
editor can count the open goals left.

### Hovers

Hovers no longer repeat what the source shows. A declaration's hover is
its signature and doc comment; a binder's is the binder as declared, with
its dependencies (`(p: wff x)`); a hypothesis reference shows its formula
and its other name (`#2` for `#h2`).

### Search

`auto?`'s forward saturation keeps up to ten new facts in a row, where it
kept three. The `zermelo`, `hoare` and `pratt` demos are set up for
forward search, and a lone `auto?` proves 138 of zermelo's theorems
instead of 119. `auto?` keeps to its time budget again on goals with
long sums: a miss on Cardano's took 9 to 19 s and takes 2 s.

`conversion?` writes out proofs it used to find and then lose, and chooses
its route by what each step writes. In a Kleene algebra it proves
`★p · ★p ≤ ★p`, which it missed before. On the ring and field
benchmarks it finds 1,889 of 2,609 goals instead of 1,880 and loses none,
and on random goals about small idempotent sums 840 of 1,086 instead of
761.

### Lines with holes

A line with a hole in its context is checked modulo both the order of the
context and the unfolding of definitions, as a line without holes is. An
anonymous hole that other lines fix only in part is filled with what the
line's rule concludes there.

### Demos

`lawvere` proves Lawvere's fixed-point theorem and Cantor's theorem from
it. `pelletier` has fifteen of Pelletier's problems, every proof found by
`auto?`. `tseitin` is rewritten to show Tseitin's transformation.

## Compatibility

Every proof case of 0.0.21 compiles or fails as it did there. All of
Lean0's library compiles, to proofs 0.2% smaller, in about 6% more time.
On the search benchmark's 706 theorems, `auto?` finishes 13 from an
earlier point in their proofs than before, and three of zermelo's
(`cb_bijection_g_branch_maps`, `cb_bijection_has_preimage_image`,
`cb_core_prefixed`) only from a later one.

`loadLspServer` no longer takes `instance`: a host that instantiates
`lsp.wasm` itself passes `new LspServer().imports` and `attach`es the
instance. Hovers no longer begin with a summary line. Text after the
statement of an `@view` annotation is an error. `auto?`'s `new:`
parameter defaults to 10.

The MMB format is unchanged. A named unknown may stand where a term takes
a bound variable.

Aufbau remains pre-1.0 software; APIs and proof syntax may still change.

---

# Aufbau 0.0.21

Aufbau 0.0.21 is mostly about proof search. `auto?` finds much longer
proofs, splits goals into cases, and follows long chains of eliminations;
in a natural deduction theory it now proves all 53 of Pelletier's problems
in the benchmark battery. `conversion?` proves equalities stated under a
context and writes shorter proofs. The compiler writes each statement a
theorem proves once, which makes Lean0's library 36% smaller.

## Highlights

### `auto?`

`auto?` keeps the proof it is building on the heap rather than the call
stack, so a proof of thousands of goals has room; it stops at a nesting or
memory guard and says which. A goal it has proved, or failed on, is
remembered once, whatever order its fresh variables were introduced in.

Three new annotations tell it more about a theory. `@auto judgement`
marks the term a theory states its theorems with under a context, such as
`g ⊢ p`, so a premise `g ⊢ a` with `a` unknown is read as stating nothing,
as the bare premise of modus ponens is. `@auto cases` marks a rule that
proves a goal by cases (`or_elim`, `ex_elim`), which the search applies
early, at no cost in depth, when at most one case is left to prove.
`@auto trigger` is back on a rule with no premises (`g , a ⊢ a`), naming
what a goal's context gives, so the theory's `@auto forward` rules run at
each goal from its assumptions as well as from the hypotheses.

A rule like modus ponens is applied ahead of time to each rule and lemma
whose conclusion fits its major premise, so a lemma `A → B` is tried at
goals of the form `B`. Forward saturation runs until it derives nothing
more, with a test on what each fact states in place of the old limits of
three layers and sixty-four facts. A new `cuts` parameter lifts the limit
on goals that hold an unchosen cut, and is the first retry a cut-short
search suggests.

In a first-order natural deduction theory, `auto?` proves each of the 53
Pelletier problems in the benchmark battery within the default budget, the
slowest in 2.1 s; 0.0.20 proved 46 of the first 48. On the depth benchmark
it finds 146 more rows (63 more theorems) and loses 14 (9 theorems), and
the rows both versions find take 37% less time.

### Slots and markers

`auto?` in the slots of one rule application proves them together when
they share an unknown: in `mp [auto?, auto?]` the proof of `?a → b` fixes
`?a` for the other slot. `exact?` in a slot its line leaves open searches
the line whole and tries only what the line allows; a slot that took
seconds to miss takes milliseconds. `ref?` fills a premise slot with a
line or hypothesis in reach that states it, without applying a rule.

`exact?` takes `budget:`, which `abc search --budget` also sets. Any name
followed by `?` is read as a search marker, so a misspelled one is
reported as an unknown tactic. The language server's diagnostic for a
searched placeholder carries how the search ended as data (`outcome`,
`exhaustive`, `stop`, `blocked_by`), and so does `abc search --json`.
`abc search` reads the theory once per run: 81 markers of a 150 KB Lean0
file take 6.5 s instead of 25 s.

### `conversion?`

`conversion?` proves equalities stated under a context, such as
`G ⊢ f = g`, with a theory's `@relation`, `@congr`, `@conversion` and
`@compute` rules stated the same way; `@conversion hypothesis` and
`@conversion weaken` let it use the members of the goal's context. It
reads a relation through its definition, so a line stating `cv a = cv b`
serves where `a = b` is wanted.

Its proofs are shorter. It applies each rule to the terms in hand, writes
one congruence line where several arguments change, cites lines that
already state a step, does not write a line for a step through a
definition, and joins an equation's two sides before carrying a
hypothesis over. Adding one and one as Church numerals took 266 lines and
takes 30; an equation in the ring tests went from 55 lines to 4. It
finds proofs it reported as "could not be extracted", including in rings
and groups with equations for hypotheses, and in theories with no
`@congr` rule for `↔`.

### Smaller proofs

A line whose statement a hypothesis or an earlier line already proves
refers to that proof in the MMB instead of carrying its own: Lean0's
library compiles to an MMB of 46.0 MB instead of 71.9 MB, in the same
time. A conversion between terms that share a subterm is planned and
written once per shared part: converting `dbl^20 x` wrote 9.4 MB and now
writes 1.3 KB.

## Compatibility

Every test theory from 0.0.20 compiles or fails as before, except the
rewritten `mac_lane` demo, which now compiles, and every binary it
compiles verifies; proofs are 3.7% smaller overall. `@auto trigger`, an
error in 0.0.20, is accepted again with a new meaning, on rules with no
premises. `exact?` takes `budget:` and rejects its other parameters. Any
name followed by `?` is read as a search marker. The manual's first-order
prelude lets `ex_intro`'s context mention the bound variable, and the
`nd_fol` bench theory marks its turnstile `@auto judgement`.

Applying modus ponens ahead of time costs each `auto?` call more in a
theory with many implication lemmas: the breadth benchmark's Hilbert-style
set theory takes 1.7 ms a line instead of 0.5 ms, and the whole benchmark
0.8 ms instead of 0.4 ms. The same lines are found.

The MMB format is unchanged. The proof syntax gains `ref?` and the
`cuts:` and `new:` parameters of `auto?`; `exact?` takes `budget:`.

Aufbau remains pre-1.0 software; APIs and proof syntax may still change.

---

# Aufbau 0.0.20

Aufbau 0.0.20 adds better support for partial proofs. A `?` stands
for a missing inference, and named unknowns (`?a`) stand for missing formulas, 
solved by unification from the rest of the proof. `apply?` is
removed: the code action on `?` replaces it. The language server, the
compiler and the search also handle large libraries much better.

## Highlights

### Open goals

A line written `by ?`, or a `?` in place of a premise, takes its goal as
given, so the rest of the proof checks against it. `?` may cite the facts
it will use (`? [l1, #2]`). The editor shows each open goal as a warning
naming its goal, with hole tokens for the parts the line does not fix.

A code action on `?` lists every rule whose conclusion matches the goal,
ranked by how much the cited facts close. Applying one cites the
hypotheses and earlier lines that state a premise exactly and leaves each
other premise as a new `?`, with the cursor on the first. Rule completion
writes a rule with one `?` per premise (`mp [?, ?]`).

A proof with an open goal does not compile: `abc compile` lists every open
goal and how many remain, and, unlike `sorry!`, writes no MMB.

### Named unknowns

`--| @unknown ?` on a sort makes `?a`, `?h` and other tokens with that
prefix holes that keep their identity across the lines of a proof. A name
is solved from what the proof forces: the lines' statements and premises,
explicit bindings, and the theorem's conclusion. The solver works modulo
`@rewrite` normal forms and definitions, reads the equations of `@view`,
`@recover`, `@abstract` and `@fresh` rules, and never guesses a value it
is not forced to take. A name forced only in part is checked with that
part written in, so `?f`, later split by an ∧-elimination giving `P u`, is
checked as `P u ∧ _`.

The editor hovers each name with its value, or its shape so far; an open
goal's report shows what later lines fix of its names; and a line that
fails while it holds undetermined names says so. When the lines give a
name values that disagree, the error names the first line by which they
do. The wasm compile result lists each theorem's names and their values
in `unknowns`, and each note carries its `kind` and fields as data.

Anonymous holes (`_wff`) are now solved the same way, so a line that cites
a hole's line, or the theorem's conclusion, can fix the hole before its
own line is checked.

### Large libraries

On the last file of the 126 MB library, 0.0.19's language server held
7 GiB once it had published diagnostics, took 17 s to check each edit,
and ran out of memory on every outline request after about 250 s with a
20 GB limit. Now that file's own diagnostics appear after 1.1 s and the
whole check, its imports included, takes 29 s, about what `abc compile`
takes. A keystroke is checked in 0.33 s, and the first hover, outline or
code action after opening the file takes 0.8 s, the first completion
1.2 s.

The server frees each theorem's memory once it is checked, checks the
open files first and reports progress, answers requests while a check
runs, checks once typing pauses, and checks again after an edit only the
proofs whose results could change. Requests and code actions read only
the proofs they need. A theorem whose proof fails now stays in scope, so
later proofs that cite it are still checked, and breaking or fixing one
proof re-checks only that proof.

`abc compile` frees each theorem's memory once its records are written:
[Lean0](https://github.com/gleachkr/Lean0/)'s whole TG library (about 5,300 
lemmas), which ran out of memory at 55 GB, compiles in 3.9 GiB. Comparing 
expressions through definitions no longer searches over unfoldings; Lean0's 
block-heavy `model-fold` part, which took 507 s and 34.6 GB, checks in under 5 
s.

`auto?` and `exact?` free each step's records when the step returns (one
Cardano goal fell from 1.1 GiB to 30 MiB), and the search budget charges
the work of matching large contexts, so a default miss there ends in under
3 s instead of 5. On the search benchmarks the same proofs are found as in
0.0.19; the breadth benchmark runs in 9.5 s instead of 13.9 s.

## Compatibility

Every test theory from 0.0.19 compiles or fails as before, and every
binary it compiles verifies; proofs are the same size overall. `apply?` is
gone; write `?` and use its code action. An `@relation` or `@acui`
annotation that names an undeclared law or relation is now an error
(`UndeclaredAnnotationLaw`), and a `.mm0` statement led by `local`, `pub`,
`input` or `output` is rejected, as mm0-c rejects it. Language-server
completions report rules as Constant and terms and definitions as
Constructor.

The MMB format is unchanged. The proof syntax gains `?` and named
unknowns.

Aufbau remains pre-1.0 software; APIs and proof syntax may still change.

---

# Aufbau 0.0.19

Aufbau 0.0.19 replaces the proof search behind `auto?` and `exact?` with a
new search core. The new core improves handling of unknown binders, so 
witnesses, middle formulas and the parts of a split context are found by 
unification. On the search benchmarks it finds more proofs than 0.0.18 in less 
time per line. The generation search it replaces is removed, with its `nodes:` 
and `fuel:` parameters and the `@auto backward` and `@auto trigger` 
annotations.

## Highlights

### A new search core

`auto?` searches backward from the goal. A quantifier witness, the middle
formula of a transitivity rule or the antecedent of modus ponens stays an
unknown shared by the whole proof until a hypothesis, an axiom or a later
step fixes it. A rule that joins several contexts (`or_elim`'s
`G , H , K ⊢ r`) splits the goal's context between its premises without
enumerating splits, and a context that is a sequence is matched in order.
The core unfolds definitions where a rule needs what they stand for, tries
goals in their `@rewrite` normal form, closes goals with `@auto forward`
facts, applies `@abstract` rules such as Leibniz replacement, and searches
goals with proof holes, filling each hole any way that makes the line check.

On the depth benchmarks, each release on its own bench theories, `auto?`
finds 2,705 proofs to 0.0.18's 2,336 and 524 of 706 theorems whole to 462.
On the breadth benchmark it finds all 4,548 lines (0.0.18: 4,546) in under
half the time per line, and the natural-deduction Pelletier battery goes
from 17 to 46 of 48 problems. A search still stops after about 3 seconds at
the default budget; the slowest on the depth benchmarks takes 2.9 s.

`auto?` also has no depth limit by default: it deepens until it finds a
proof, the budget runs out, or a deeper pass could find nothing. When it
has tried everything without a limit cutting it short, it searches once
more with fewer limits on the unknowns rules leave to their premises, which
finds typing derivations whose type comes from a rule. A failed `auto?`
says how the search ended and which retry, if any, could help.

### `exact?`

`exact?` runs on the same core. It still proves the goal with one rule,
but may close that rule's premises with rules that have no premises of
their own, meets rules whose conclusion is a definition that unfolds to the
goal, and reads a quantifier witness off the hypothesis that proves the
premise. It finds 4,530 of the breadth benchmark's 4,548 lines to 0.0.18's
4,523, puts the expected proof first on 24 more, and its slowest call drops
from 60 ms to 5 ms.

### Removed with generation search

The `nodes:` and `fuel:` parameters of `auto?` bounded only the generation
search and are gone; the editor flags them as unknown parameters. So are
the `phase`, `phase_name` and `rules` fields of `abc search --json`. The
`@auto backward` annotation no longer changed anything and is now an error.
A few kinds of proof only the generation search found are not found any
more: two eliminations in a row from a hypothesis that has no
`@auto forward`, and a step under an idempotent context that keeps the
formula it takes apart. 72 of the depth benchmark's proofs now run out of
the default budget, and an `@acui` combiner that is idempotent but not
commutative is not searched.

### Smaller changes

- `@auto bridge` marks a rule, such as weakening, whose premises search
  closes only from hypotheses and forward-derived facts.
- A failed `auto?` reports a `@vars` pool that ran out.
- A search reuses the memory it frees: on the Pelletier battery the largest
  search peaks at 188 MB, where 0.0.18's peaked at 643 MB.
- `@auto forward` joins a derived fact with a hypothesis when their shared
  context binder agrees modulo `@acui` laws.
- Inference failures name the binder every reading leaves open, and say
  when a `@view` would let inference read a `@rewrite` premise.
- Comparing expressions through definitions no longer repeats failed
  comparisons exponentially; a set-theory library whose lines took up to
  minutes each compiles in under a second.
- Inference reads more off the line. A premise that matches only in its
  `@rewrite` normal form no longer fixes a variable before the conclusion
  does, a failed comparison leaves no bindings behind, and a witness under a
  substitution is read off the normal form. A set-theory library that gave
  105 bindings explicitly now needs none of them.
- A rule variable's value is never folded into a definition, so declaring a
  definition no longer breaks lines that do not use it.
- `@recover` and `@abstract` compare through chains of definitions of any
  depth, and comparing numerals written as nested definitions no longer
  takes eight times longer per level.
- `mm0-zig` reads proof streams past 4 GiB and rejects a stream end with a
  data field, as `mm0-c` does.

## Compatibility

Every test theory from 0.0.18 compiles or fails as before, and every binary
it compiles verifies; proofs are 0.2% smaller overall. Two test theories
changed to keep compiling: they relied on a value folded into a
definition with a hidden dummy, which hid a variable from MM0's
dependency check, and their rule now declares `@freshen` instead. A `--| @auto
backward` or `--| @auto trigger` line is now an error: delete it. `auto?`
calls that set `nodes:` or `fuel:` ignore them. The bench theories drop
their `@auto backward` and `@auto trigger` lines, and the `nd_fol` bench 
fixture restates its quantifier and negation rules.

The MMB format and the proof syntax are unchanged.

Aufbau remains pre-1.0 software; APIs and proof syntax may still change.

---

# Aufbau 0.0.18

Aufbau 0.0.18 adds rename and document highlights to the language server,
and continues 0.0.17's work on long `@acui` contexts. Several rule shapes that 
blew up on long contexts now check in double digit milliseconds. `.mm0` files 
are also checked more closely, in line with mm0-c.

## Highlights

### Rename in the editor

Renaming a sort, term, definition, rule, lemma, proof line, variable or
named hypothesis changes every semantically meaningful occurrence of it, in the 
`.mm0` and `.auf` files of the theory and in the files they import, annotations 
such as `@relation`, `@acui` and `@view` included. A notation's tokens are left 
as they are. A new name that is already in use, or a keyword, is refused, as is 
a rename while part of the theory does not parse, or of a name declared twice.

The editor now can highlights the other uses of the name under the cursor. Find 
references, go to definition and hover now reach the names an annotation 
mentions, the variables of a `@view`, dependency lists such as the `x` of `(p: 
wff x)`, and named hypotheses where they are declared.

### Long `@acui` contexts keep their order

A context variable left with the rest of an `@acui` context, such as Γ in
a truth tree step's `focus (Γ ; Δ) at Δ`, used to be rebuilt in a sorted
order, so the proof re-sorted the whole branch. It now keeps the members
in the order the line wrote them, including repeated members, members read
off a normal form, and the context a `@view` reads from the line. On
240-row branches, a `done` step's proof went from 840 KB to 55–70 KB, and
a context given by a definition from 8.9 MB to 59 KB. A context whose
member rewrites, as in `done_all`'s `Γ ; {x/t} φ`, is normalized member by
member, where both sides used to be sorted: 4.8 MB, beyond the verifier's
default heap, became 55 KB.

Several checks that grew exponentially with the context now take
milliseconds whatever its length:

- splitting a context under an `@acui` law with no idempotence
  (`@acui assoc comm unit _`), as in a truth tree's `unfocus`, which took
  2.2 seconds and 777 MB on a 19-row branch and ran out of memory at 22;
- a `@view` rule whose premise does not match, which tried every reading
  of an `@acui` premise first (2.6 seconds and 3 GB on a 9-row branch);
- a rule whose context argument names two or more members, such as
  `done (Γ ; φ ; ψ) (φ ∧ ψ)`, now matched after the arguments that fix
  those members;
- a line whose rule fails before its `@fallback`.

Over the test theories that existed at 0.0.17, proofs are about 2%
smaller, not counting a 120-member stress test of the `done_all` shape,
which went from 2.6 MB to 62 KB.

### `@view` and `@recover`

- A context given by a definition, such as a branch `tree_b t1 t2` that
  names its rows once, now matches a rule's context pattern; the
  definition is opened into its members when no solution reads it whole.
- `@recover` now checks a target that is already bound, so a `@view` rule
  reads the row `@recover` names wherever it stands in the context.
- A `@recover` pattern that does not mention the hole, as in a `∀ x F a`
  row instantiated as `F a`, now lifts the hole through coercions to the
  target's sort, or takes a fresh variable from the hole sort's `@vars`
  pool, where it used to fail with a sort mismatch.

### Checking `.mm0` files as mm0-c does

- A tab or carriage return outside a comment, and a NUL byte anywhere, are
  errors in the verifier, the compiler and the editor. The MM0 spec allows
  only spaces and newlines, and mm0-c rejects the rest, so a spec with tabs
  or CRLF line endings used to pass here and fail there. The same holds
  for a notation item in a `.auf` file.
- A dependency such as the `x` of `(p: wff x)` must name a bound variable
  declared earlier, and a binder name may be used only once per statement.
- A `notation` statement's binder and return types must match its term's.

### Smaller changes

- A line with a hole that cannot match its rule now gets the usual
  "visible parts do not match" error, where it failed with an internal
  error and the editor showed nothing.

## Compatibility

Every test theory from 0.0.17 compiles or fails as before, and every
binary it compiles verifies; `auto?` finds the same proofs on the search
benchmark. A `.mm0` file with a tab or carriage return outside a comment,
a NUL byte, a dependency on an undeclared or regular variable, a repeated
binder name, or a `notation` whose types differ from its term's is now
rejected, as mm0-c rejects it. When a line leaves open
which member of a context a rule takes, the last member as written is
taken, where it used to be the last in sorted order.

The MMB format and the proof syntax are unchanged. The language server
gains `textDocument/rename`, `textDocument/prepareRename` and
`textDocument/documentHighlight`.

Aufbau remains pre-1.0 software; APIs and proof syntax may still change.

---

# Aufbau 0.0.17

Aufbau 0.0.17 improves performance for long `@acui` contexts, making them 
practical to use. A proof that restates a context of many members on every 
line, such as a truth tree or a sequent calculus derivation, now compiles in a 
fraction of the time, comes out much smaller and fits on the verifier's heap. 
Each line of a theorem is also now checked rather than stopping at the first 
error, so the editor and `abc compile` report every failure in a derivation at 
once.

## Highlights

### Every failure in a theorem

A theorem is checked to the end, past failing lines. A failed line's statement 
is taken as written. Every failed line is reported. This holds in the editor, 
in the npm packages' diagnostics and in `abc compile`, which now reports every
failure in the unit rather than only the first. Statements depending on 
malformed lines are not checked.

Mistakes that used to be reported repeatedly are now reported once: a `@vars` 
token claimed by a later term, a proof block whose theorem failed to parse, and 
a proof block whose name matches no theorem.

### Long `@acui` contexts

Previously, proofs whose lines each restate a long `@acui` context grew with 
the cube of the context length, and kept every step on the verifier's heap 
whether or not a later step read it back, so a tree a dozen members deep could
compile and then fail to verify with `HeapOverflow`. Two statements whose bags 
hold the same members in another order are now proved equal by moving the 
members locally rather than by fully sorting both sides. 

Compiling those acui proofs also used to be pretty heavy: binding inference 
compared every two members of a context through a common-target search and
sorted each context member by member. A truth tree with 60 rows on
its branch took 20 seconds with 0.0.16. It now compiles in 0.4 seconds to a 
proof of 0.7 MB that does.

A proof that still needs more heap than verifiers give by default (65536
entries, in this verifier and in mm0-c), such as a full reversal of a
context of 209 members, now compiles with a warning that gives the heap
it needs, rather than silently producing a binary that fails to verify.

Across all the proof-case fixtures, compiled proofs are about 8% smaller
than with 0.0.16, and `tait` is 46% smaller.

### Search over `@acui` bags

`exact?` and `auto?` rule out more candidates over `@acui` bags before
trying them.  With every line of the `cardano` proofs as a search, `exact?` now 
finds 402 of 405 lines (336 with 0.0.16) and `auto?` 404 (337), in a tenth of 
the time. On the search benchmark, `auto?` reaches deeper into seven `church` 
theorems, finds the same proofs everywhere else, and does about 4% less work.

### Checking fixes

- A line could fail to infer a rule's arguments for some orders of an
  `@acui` bag and not others when the bag held a definition of a
  member. With `def i1 (a) = $ hyp a $`, the rule
  `$ i1 a , b => (a -> b) $` inferred for the line
  `$ b , i1 a => (a -> b) $` but not for `$ i1 b , a => (a -> b) $`.
  In an idempotent bag, two definitions with one body now count as one
  member.
- A line that did not match its rule could crash `abc compile`, the
  editor and `exact?` with a stack overflow when an `@acui` bag in it
  held one definition twice, or two definitions with one body. It now
  fails with an ordinary diagnostic.
- A `@view` premise over an `@acui` context now matches the cited
  premise up to order, where it could fail to read a binder for some
  orders of the context.
- A rule argument holding an `@acui` bag under a term with no `@congr`
  failed with a missing congruence rule when another premise wrote the
  bag in another order. It now takes the order written under that term.
- `@abstract` now infers its target when the plugs and the hole meet
  only at a sort above both, such as `name` plugs and a `var` hole
  meeting at a term sort, with plugs of two different sorts in either
  order.
- A failed proof line is reported on the line, naming its rule, rather
  than against the theorem's name.

### Smaller changes

- A diagnostic for a cited premise that doesn't match its rule
  hypothesis says which premise it was, and the npm packages report it
  as `detail.premise`, with the cited theorem hypothesis, if any, as
  `detail.index` or `detail.name`.
- The npm packages can read a result once the WebAssembly memory passes
  2 GiB, where a compile that succeeded failed with "byteOffset cannot
  be negative".
- Compiling proofs over large `@acui` contexts no longer uses half again
  as much memory as in 0.0.15.
- `mm0-zig` rejects a definition whose `UDummy` names a sort number of
  128 or more, as mm0-c does, where safe builds panicked. The fuzzer
  found it.

## Compatibility

Every test theory from 0.0.16 compiles or fails as before, and every
binary it compiles verifies; the one input that crashed `abc` now fails
with a diagnostic. `abc compile` reports every failed line of a theorem
rather than the first, and may warn about a proof that needs more than
the default verifier heap.

The MMB format and the proof syntax are unchanged. The npm packages'
diagnostics gain the `premise` detail fields described above.

Aufbau remains pre-1.0 software; APIs and proof syntax may still change.

---

# Aufbau 0.0.16

Aufbau 0.0.16 adds coverage-guided fuzzing. Proof search takes about a quarter 
less time for the same results, and this release adds `knaster`, a demo theory 
that proves the Knaster–Tarski theorem.

## Highlights

### A soundness fix in the verifier

`mm0-zig` now checks that each axiom or theorem in a binary has the same
kind in the `.mm0` spec. Before, a malicious binary could list a spec `theorem` 
as an `axiom` with the same statement, and the theorem verified without a
proof.

### Fuzzing

`zig build fuzz` runs coverage-guided fuzzing on Zig's built-in fuzzer
(see `docs/fuzzing.md`). Six targets cover:

- compiling, with every accepted binary checked by the verifier;
- the trusted kernel, with `mm0-c` as a second opinion on every binary it
  accepts;
- language server sessions;
- proof search, whose found proofs must compile and verify;
- generated deep and shared expressions;
- generated theories.

CI fuzzes every target nightly and keeps each corpus between runs. Besides
the verifier hole, fuzzing found two kinds of proof that took far too
long to check, now fixed:

- Rejecting a line against a chain of k definitions, each unfolding to
  two copies of the one before, took time cubic in k. It now takes about
  quadratic time: 256 definitions took 0.7 seconds and now take 0.04.
- Lines that each double the last through a definition, and are then
  taken apart, took time quadratic in the number of lines. They now take
  linear time: 4096 such lines took a second and now take 0.05.

### Faster search and compiling

On the search benchmark, re-proving 706 theorems with more and more of
each proof removed takes 30% less time than with 0.0.15, and filling in
single steps on 4,548 proof lines takes 20% less and finds the same
proofs. The search also stops redoing work: the checker's trial copies of a 
theorem share what they have computed, definitions that cannot fold an 
expression are skipped before matching, and repeated lookups and checks reuse 
their first result.

Compiling the largest test theories takes about a tenth less time:
`zermelo` went from 63 ms to 55 ms. Small theories compile in about the
same time as with 0.0.15.

### Knaster–Tarski

`knaster` proves that a monotone map on a complete lattice has a least
fixed point. Arbitrary meets are a binder, `⋀ x p`, so the least fixed
point is the meet of the prefixed points, `⋀ x (f · x ≤ x)`, with no set
theory underneath. The theory is in the web demo.

### Checking and search fixes

- A theorem's final line, a line's conclusion and a cited premise are
  now compared by the same conversions. Before, a final line or a cited
  premise could fail where the same statement passed as a line's
  conclusion: when unfolding a definition needed a `@vars` name for a
  hidden variable, or when the statements met only after normalizing one
  side and unfolding a definition.
- Inference now compares two values of a rule variable the way the
  checker converts them, so a line that checks with the variable written
  out also checks with it inferred.
- Inferring how a rule's variables split a commutative bag of many
  identical members no longer runs out of memory: 128 copies of one
  member took 15 seconds and now take under a second.
- A `@fresh` rule now checks when written inline, as the `eq_replace` in
  `imp_intro [eq_replace [l1, l2]]`, and `auto?` keeps the proofs that use
  one under another rule.
- `auto?` can use a fact read off a hypothesis through a definition whose
  body binds hidden variables, naming them from `@vars`. Before, every
  such fact was dropped when the theorem had no spare bound variables.
- Two search markers on one line, as in `both [auto?, auto?]`, are now
  each found.
- A search reads the lines before its marker as the checker does. A line
  the checker rejects, such as a `by sorry!` line with references, now
  stops the search instead of counting as proved.
- A proof block with a malformed header no longer hides the search
  markers and lemmas after it.
- `auto?` no longer misses a proof because an earlier subgoal of the same
  shape failed under a stricter condition, and no longer lets proofs a
  partly known subgoal rejects crowd out the one it needed.
- A lemma that fails because of one of its annotations no longer leaves
  its earlier annotations in force in the editor and in search.

### Smaller changes

- The language server reports an `include` or `import` that fails in a
  file the open one pulls in, on the failing statement and on the open
  file's statement that leads there.
- The browser language server runs the same message loop as `abc lsp`,
  so the two answer malformed messages alike.
- `abc` and `mm0-zig` report why writing their output failed, as in
  `abc: unable to write 'standard output': BrokenPipe`.

## Compatibility

Building Aufbau from source now requires Zig 0.17.0 (previously 0.15.2).

Every test theory from 0.0.15 gives the same result as before.
`mm0-zig` now rejects a binary that lists a spec theorem as an axiom.

The MMB format, the proof syntax and the package APIs are unchanged.

Aufbau remains pre-1.0 software; APIs and proof syntax may still change.

---

# Aufbau 0.0.15

Aufbau 0.0.15 is a robustness release. We fixed a hole in the verifier, fixed 
theories that `abc` compiled to unverifiable binaries, and fixed some inputs 
that crashed or hung `abc` and the language server, discovered via fuzzing. 
This release also compiles `.auf` files about 30% faster.

## Highlights

### Improved fidelity to mm0-c

- `mm0-zig` accepted a `.mm0` spec that declares more than the `.mmb`
  proves: an axiom or theorem after the binary's last statement was
  accepted with no proof. It is now rejected, as `mm0-c` rejects it.
- `mm0-zig` loads binaries with 16 or more sorts. Such files, including
  `abc`'s own output for theories with that many sorts, crashed it or
  were rejected.
- Every statement's binders are checked as `mm0-c` checks them. A plain
  `term` was not checked at all.

A table of 38 malformed binaries pins the verifier's error for each, and
CI runs every one through `mm0-c` too.

### Fixed some malformed outputs

The compiler now checks conditions that previously could lead to malformed 
output

- `@relation` members, `@rewrite` rules and `@acui` laws must have the right 
  shape.
- Sort modifiers (`strict`, `free`, `pure`) and `mm0-c`'s rules for dummy
  variables are enforced at declaration parse.
- An `@alpha` rule must conclude with its sort's `@relation`, and a sort
  must have only one `@relation`.
- When `@rewrite` rules rewrite an expression back to itself, the proof
  line gets a clear error naming the rule that closed the cycle, rather than 
  the rewrite silently running out of gas.

The test suite now verifies every fixture it compiles, and checks that
the language server reports the same first error as `abc compile`.

### Inputs that crashed or hung

- A formula or an inline proof nested more than 1024 levels deep is now a
  parse error. Extremely deep nesting used to overflow the stack.
- A proof can cite a rule with more than 56 arguments.
- Certain pathological proof lines no longer take time exponential in the 
  number of lines to compile, search or show in the editor.
- `exact?` and `apply?` run under the same work budget as `auto?` and
  offer what they found when it runs out. Ten references for each of six
  premises used to take a million checks.
- Inferring how to split a bag under an `@acui` combiner without
  idempotence is now much more efficient: previously inferring splits for 24 
  copies of a single bag element took over a minute; it now takes about 12 ms.
- The language server no longer crashes on an edit range that ends
  before it starts, a diagnostic covering part of a non-ASCII character,
  or a NUL byte in a path. It and the browser editor no longer keep
  memory from every edit and search.

### Faster compiling

Over the 264 test theories that 0.0.14 also compiles, `abc compile` runs
about 30% fewer instructions and takes 17% less time. The binaries it
writes are unchanged.

### Smaller changes

- `abc`, the language server and the browser load a unit through one
  loader, so they check the same properties during load. Repeated includes are 
  now forbidden, and `abc` now resolves absolute `import` paths correctly for 
  display.
- Import and include failures, the search placeholder warning and the
  language server's document messages are properly internationalized.
- The browser language server answers a failed request with an error
  instead of leaving the editor waiting, and now answers
  go-to-implementation and find-references.
- After an `@auto eager` rule applies, `auto?` still tries eager rules
  that split the context.

## Compatibility

A theory that 0.0.14 compiled is now rejected if it:

- declares a `@rewrite` rule before its sort's `@relation`;
- declares a `@relation` member or `@acui` law with its binders in
  the wrong order;
- gives a sort a second `@relation`, or a `@rewrite` rule whose left side
  is a variable;
- breaks a sort modifier or a dummy-variable rule. `mm0-zig` now rejects
  such a spec too, as `mm0-c` did;
- includes the same `.auf` file twice.

A proof line whose normalization reaches a `@rewrite` cycle is an error.
Only a `.mm0` file pairs with a proof file: `abc` no longer pairs
`lib.mm1` with `lib.auf`. Every test theory from 0.0.14 gives the same
result as before.

The MMB format, the proof syntax and the package APIs are unchanged.
Source builds still require Zig 0.15.2.

Aufbau remains pre-1.0 software; APIs and proof syntax may still change.

---

# Aufbau 0.0.14

Aufbau 0.0.14 adds `abc search`, which runs search placeholders from the 
command line. The editor also now checks the lines below a search
line, and a performance regression in `auto?` was fixed.

## Highlights

### Search from the command line

`abc search` runs every `auto?`, `exact?`, `apply?` and `conversion?` in a
unit: those in the root `.auf`, in the files it includes, and in the `.auf`
files paired with imported theories. It prints one record per placeholder:

```text
$ abc search hello.mm0 hello.auf
hello.auf:3  weaken l1  auto?  found
  h1
hello.auf:7  imp_id l1  auto?  missed
  retry: auto? (depth: 8, budget: 14)
1 found, 1 missed
```

Each proof found is put in place for the searches after it. The exit
status is 0 when every placeholder found a proof and 4 otherwise, so a
script or CI job can check that a development's searches still succeed.

`--fill` writes the proof file with every found proof inserted in place. `abc compile` now reads the proof file from standard input when given `-`:

```sh
abc search --fill x.mm0 x.auf | abc compile x.mm0 - x.mmb
```

Other options:
- `--retry N` searches a missed `auto?` again with the limits its report
  suggests, up to N times.
- `--only THEOREM[:LABEL]` limits the run to one theorem or one line.
- `--depth N` and `--budget N` set the limits of every `auto?` that does
  not set its own.
- `-v` and `-vv` report each search's cost and why it missed.
- `--json` prints every field as JSON Lines.

### Lines after a search line

The editor now checks the lines after an `auto?`, `exact?`, `apply?` or
`conversion?` line. Before, it stopped checking a block at its first
search line. A search line with a concrete assertion counts as proved for
the lines below it, so they get diagnostics, and later searches can cite
it. A line citing a search line whose assertion has holes gets a warning
naming it.

### Faster first-order search

0.0.13 made `auto?` three to four times slower on first-order goals than
0.0.12. Most of that time went into choosing which bindings a suggestion
must state, which took one check of the whole line per binding. That
choice now takes one or two checks. Timed through `@aufbau/lsp` on
0.0.12, 0.0.13 and 0.0.14:

- antecedent passage: 149 ms, 500 ms, 142 ms;
- deep prenexing: 1100 ms, 3720 ms, 920 ms;
- `⊤ ↔ ⊥`, which has no proof: 580 ms, 2020 ms, 120 ms.

Searches also take about 20% less wall time on first-order goals and on
the breadth benchmark, and 5% less across the depth benchmarks. On Tait-style 
sequent theories `@auto eager` rules no longer keep the formula they 
decompose, which cuts the work on the tait benchmark by 57%. `auto?` also no 
longer tries rules whose conclusion cannot convert to a `@rewrite` term that 
no rewrite reduces, such as `[x/t] p` where `p` depends on `x`. This finds 
two more benchmark proofs.

## Compatibility

`auto?` now trusts `@auto eager` annotations. A search that missed while
committing to eager rules used to run again without committing; it now
just reports the miss. A rule marked `@auto eager` that is not invertible can
therefore cost proofs. On the benchmarks, the second run never found one.

The MMB format, the verifier, the proof syntax and the package APIs are
unchanged. Source builds still require Zig 0.15.2.

Aufbau remains pre-1.0 software; APIs and proof syntax may still change.

---

# Aufbau 0.0.13

Aufbau 0.0.13 lets `auto?` fill in hole introduced with `@hole` symbols, 
enabling thing like simple syntax-directed type inference. It also checks more 
lines that contain holes and improves `@auto` search in a variety of ways.

## Highlights

### Type inference with `auto?`

On a line with proof holes, `auto?` now searches for a proof that supplies the 
missing terms. On a typing judgment whose type is a hole, this amounts to type 
inference. For example:

```
l1: $ g ⊢ (λ x : a. x) : _ty $ by auto?
```

suggests `t_lam [t_var []]`. Hovering `_ty` shows the type the hole was
filled with. Before, `auto?` tried only one-step proofs on such lines.

The language server offers a **Fill in the holes** code action on a line
with holes. It rewrites the line's assertion with every hole filled in, so
something like `$ _wff /\ p $` becomes `$ (r -> s) /\ p $`. Definitions are 
kept as the line wrote them.

### Lines with holes

A line with holes is now checked against its visible structure. So, lines like 
these now check without explicit bindings:

```
$ g ⊢ (λ x : a. x) : _ty $ by t_lam [t_var []]
$ (Q \/ _wff) /\ (_wff \/ P c) $ by both [or_l [q []]]
$ ok2 (A , _ctx) (_ctx , A) $ by dup [ok_ab []]
$ c e. B -> c e. img f _set $ by sep_in_imp [#1]
```

### Proof search

`auto?` can now supply a bound variable that doesn't occur in a goal, such as 
the `x` in `g , x : A ⊢ Ty B` when proving `g ⊢ Ty (A → B)` by `pi_form`. It 
tries the names your earlier lines use in the same place first, then an unused
`@vars` variable. Search is also faster and better ordered:

- Every phase runs at depth 1 before any phase searches deeper, so a proof
  that needs one step of an expensive phase is found early.
- Rules whose conclusion matches more of the goal are tried first.
- Rules are dropped before any search when their conclusion contains a
  `@rewrite` head that cannot be rewritten to the goal, or when they differ
  from the goal inside a binder-hiding definition such as `∃`.
- The last-resort modus ponens step proves the premise that fixes the cut
  formula first.
- An `@auto forward` fact now proves a goal whose context matches its
  context only up to ACUI.

A failed `auto?` now names every limit that cut it short and suggests one
retry that raises the limiting factors, such as `auto? (nodes: 512, fuel: 8192, 
budget: 14)`. Editors offer that retry as a **Retry with …** code action. On 
the search benchmark, the retry finds 42 of 256 misses.

Suggestions print fewer explicit bindings, since the checker now infers
more of them. Across the benchmark, `auto?` regenerates 133 of 846 theorems
from more removed lines than 0.0.12 did and 9 from fewer, and does 24% less
work in total.

## Compatibility

The MMB format, the verifier, the proof syntax and the package APIs are
unchanged. Source builds still require Zig 0.15.2.

Aufbau remains pre-1.0 software; APIs and proof syntax may still change.

---

# Aufbau 0.0.12

Aufbau 0.0.12 adds import and include directives, makes the language server
incrementally re-check only the proofs an edit can affect, and extends `auto?` 
to natural-deduction theories whose quantifier rules leave witnesses open.

## Highlights

### Theories in several files

An `.mm0` file can now import another, using the mm0-rs syntax:

```
import "prop.mm0";
theorem weaken (p q: wff): $ p -> (q -> p) $;
```

The path is resolved relative to the importing file. The compiler replaces
the `import` statement with the imported text, depth first. A file reached
by two routes is included once, and a cycle is an error. Proof files still pair
with theory files by name: the proofs of `prop.mm0`'s theorems go in `prop.auf` 
beside it, and the compiler reads them in the same order.

A proof file can splice in a file of proof-local items (lemmas, local
definitions, notation) with `include`:

```
include "lemmas/weaken.auf";
```

Everything the included file holds is visible from that line on. Includes
nest. They are not deduplicated, so include each file once.

`import` is an mm0-rs convention, not part of MM0, so a verifier needs the
theory as a single file. The new `abc join` subcommand writes it:

```sh
abc join main.mm0 | mm0-zig main.mmb
```

The language server resolves imports and includes too. 

In the browser, the `@aufbau/editor` components now build a document from one
file pair per cell, chained by `import`. Theories and cells can therefore 
`import`, and proofs can `include`. Imported files are fetched relative to the 
page, or relative to the file's own URL for a `src` source. `@aufbau/compiler` 
gains `compileFiles`, which compiles a root from an in-memory file table and
labels each diagnostic with its file.

### Incremental analysis

The language server used to re-check every proof in the file on every
edit. It now re-checks a proof block only when something the block can see
has changed: the theory before it, the proof text before it other than
earlier proof bodies, or the outcome of an earlier proof. A file that
imports a library replays the library's checks instead of repeating them.
Diagnostics are the same as from a full analysis. On `zermelo`, analysis
per keystroke drops from about 74 ms to 5 ms.

### Proof search

`auto?` now finds proofs in natural-deduction and sequent theories where a
quantifier rule leaves a witness open:

- A witness left open by one generated step is carried into the steps below
  it.
- An `ax` leaf can fix a witness on both sides of the turnstile at once.
- Every child proof of an open subgoal is offered to the parent in turn. A
  parent that rejects one witness choice, such as a witness equal to
  `all_intro`'s eigenvariable, can accept the next.
- The eigenvariable condition is enforced while witnesses are chosen, not
  only by the final check.

A new bench fixture, `nd_fol`, runs the Tait fixture's battery in classical
natural deduction, searching through introduction rules and derived left
rules. The whole battery is found at the default settings. That includes
the drinker paradox, `∃x (P x → ∀y P y)`, proved from an empty context.

Forward saturation (`@auto forward`) now puts derived facts into the
theory's ACUI normal form, reducing the total number of facts generated and 
letting more inferences go through.

The `@auto trigger` seeding retry now runs after any miss. Before, it ran
only when every phase's fuel was left unspent, which ruled out the goals
it exists for.

Three memory blowups were fixed:

- Binder inference used to enumerate every way to spread a context's
  members over a rule's context binders. It now resolves each member
  independently. One `auto?` search that grew past 6 GB now finishes
  normally.
- The inference `auto?` runs on each candidate is now charged to the
  call's work budget, and the search stops as soon as the budget is spent.
  A runaway candidate becomes an ordinary budget miss.
- A child proof that fails its final re-check now counts as a miss instead
  of ending the search with an error.

### Checking

A proof line could crash the compiler with a stack overflow when a
definition's body reduces to one of its own arguments
(`def left (a b: wff): wff = $ a $;`). Such definitions are no longer
tried as targets for folding.

Nested inline applications now infer their binders in four more
situations:

- The hint from the enclosing rule and a sibling premise differ only up to
  ACUI.
- The rule's principal formula could be either of two context members.
- An omitted binder sits inside a context member.
- An inline minor sits under a `@view` rule whose own premise is still
  waiting on an open witness.

In each case the line used to need explicit bindings.

## Compatibility

All changes here are additive. `import` is new `.mm0` syntax and `include` is 
new `.auf` syntax. A theory that uses neither compiles as before and produces
the same MMB. The MMB format, the verifier, and the existing package APIs
are unchanged. Source builds still require Zig 0.15.2.

Aufbau remains pre-1.0 software; APIs and proof syntax may still change.

---

# Aufbau 0.0.11

Aufbau 0.0.11 lets proof-local definitions carry annotations and notation,
makes proof search work through coercions and past broken declarations, and
infers more rule binders without a `@view`.

## Highlights

### Annotations and notation on proof-local definitions

A `def` item with a return sort takes the same `--|` directives as an
`.mm0` term. A local operator can be declared `@acui` or `@conversion`,
with the laws the annotation names proved as lemmas beside it:

```
--| @acui cat_assoc cat_comm emp cat_idem
def cat (g h: ctx): ctx = $ g , h $

lemma cat_assoc (g h i: ctx): $ ctx_eq (cat (cat g h) i) (cat g (cat h i)) $
----
l1: $ ctx_eq (cat (cat g h) i) (cat g (cat h i)) $ by ctx_assoc
```

A local definition may also be given notation, declared in the proof file
exactly as it would be in the `.mm0` file and placed after the corresponding 
definition.

```
def limp (a b: wff): wff = $ a -> b $
infixr limp: $=>$ prec 25;

lemma limp_k (a b: wff): $ a => b => a $
----
l1: $ a => b => a $ by ax_k []
```

`prefix`, `infixl`, `infixr`, and general `notation` are accepted;
`coercion` and `delimiter` are not, since neither can be confined to the
proof file. Later proof lines, lemmas, and definitions may use the token,
and hovers, goal displays, and completions print with the new notation. The 
token and precedence tables are shared with the theory, so a local token should 
be one the theory does not use; a later `.mm0` declaration that collides with 
one is reported as an error.

The `.mm0` side is now checked as well. An `.mm0` statement, notation
declaration, or coercion that named a proof-local definition used to
compile, leaving an `.mm0` file that did not verify on its own. It is now
rejected at that statement. A public definition's filler body may still use 
local definitions; it is emitted only into the MMB.

### Proof search in more places

`auto?`, `exact?`, `apply?`, and the code actions built on them failed
outright in any theory whose `@recover` or `@abstract` crossed sorts
through a coercion, such as a two-sort first-order theory with separate
variable and name sorts. The search now sees the same coercions as the
compiler, and its candidate pre-filter no longer discards a recovery
through a coercion.

A broken declaration or lemma earlier in the file silently disabled search
for every theorem after it. The search now skips the broken item the way
the editor's analysis does, so only the target theorem has to be intact.
Search placeholder status, the search code actions, and the unpack action
also stopped at the first proof-local definition or notation in the file;
they now reach every block.

In the editor, a broken declaration could drop every `@conversion` and
`@compute` rule declared before it for the rest of the file, because the
registry snapshot restored after the failure did not include them. The
snapshot now copies every rule family.

### Fewer views

Three fixes to binder inference let rules whose premise or conclusion
contains an open substitution apply without a `@view`. Without a view, the
compiler binds omitted binders in this order: the cited premises in source
order, then the conclusion, then one retry of any premise that did not
match. Within a single formula the walk is left to right, except that a
subterm whose head has `@rewrite` rules, such as a substitution, and whose
binders are still open is set aside until the rest of the formula has been
matched, then instantiated and normalized against the concrete subterm.

So a separation rule stated as

```
axiom sep_intro {x: set} (t A: set) (p: wff x):
  $ t e. A $ > $ [x/t] p $ > $ t e. { x e. A | p } $;
```

now applies to a goal `a e. setdiff A B`, where `setdiff` unfolds to a
set comprehension with a hidden binder, without a `@view` or `@recover`. The 
implication form `[x/t] p -> t e. { x e. A | p }` also works, where the
substitution *precedes* the comprehension that fixes `x` and `p`. A `@view` is 
still needed when no premise or conclusion determines a binder except through 
the substitution itself, when a hidden definition dummy must be named and no
`@vars` pool is declared, or when two premises each wait on a binder the
other would provide. See `docs/view_recover.md`.

When a hidden binder can only be named from the sort's `@vars` pool and
the pool is exhausted, the compiler now says so instead of reporting a
later tier's generic "could not be determined".

### Packages

The `@aufbau/compiler`, `@aufbau/verifier`, and `@aufbau/lsp` packages
now share one host module for the WebAssembly instance. A call that could not
allocate its second input used to leak the first; every input a call
acquires is now released however the call ends.

## Compatibility

An `.mm0` statement, notation declaration, or coercion that names a proof-local 
definition is now an error. Such files never verified standalone, so nothing 
that was correct is affected. The remaining changes are additive. A `@view` 
that the compiler no longer needs is still honored, so existing annotated 
theories compile unchanged. The MMB format, the MM0 parser, and the package 
APIs are unchanged. Source builds still require Zig 0.15.2.

Aufbau remains pre-1.0 software; APIs and proof syntax may still change.

---

# Aufbau 0.0.10

Aufbau 0.0.10 adds doc comments, shows a declaration's annotations in full
when it is hovered, and fixes an ACUI canonicalization bug that could make
an `@abstract` pattern plug miss its site.

## Highlights

### Doc comments

A `--|` line that does not start with `@` is a doc comment for the associated
declaration:

```
--| Existential introduction: a formula proved of a particular term
--| `t` holds of something.
--| @auto backward
axiom ex_intro {x: obj} (g: ctx) (t: obj x) (p: wff x):
  $ g ⊢ [x := t] p $ > $ g ⊢ ∃ x p $;
```

Doc lines and annotations may be mixed in any order. Consecutive doc lines
form one paragraph, and an empty `--|` line starts a new paragraph. Backticks
mark code spans; other markdown is shown as written. The language server
shows the doc comment when the name is hovered and in completion lists,
and the editor's statement popover renders it above the signature.

### Annotations in hovers

Hovering a declaration now shows every `--|` annotation attached to it
ahead of its signature, where earlier releases echoed only `@view` lines
and reduced the rest to a list of names. The `@rewrite`, `@auto`,
`@abstract`, and `@fresh` lines that decide how a rule behaves under
search are visible at the point of use.

### ACUI canonicalization

The ACUI canonicalizer assumed its two operands were already canonical.
A right-associated but unsorted tree, such as the one an `@abstract`
view produces when its context split lands on a unit, could then
canonicalize to a non-canonical result. The representative comparison
that follows would fail, and the pattern-plug walk reported a missing
binder assignment for a site that was present. Both operands are now
canonicalized before they are merged.

### Releases

A `vX.Y.Z` tag now publishes a GitHub release with that version's
section of the release notes.

## Compatibility

Everything is additive. A `--|` line without a leading `@` was already
accepted silently, so existing files keep compiling, and any such lines
now appear as documentation. The MMB format, the MM0 parser, and the
package APIs are unchanged. Source builds still require Zig 0.15.2.

Aufbau remains pre-1.0 software; APIs and proof syntax may still change.

---

# Aufbau 0.0.9

Aufbau 0.0.9 adds `sorry!` for admitting a proof line, lets the plugs of an
`@abstract` annotation be patterns, and revises the manual's prose
throughout.

## Highlights

### Admitting a line with `sorry!`

A proof line may be justified by `sorry!` instead of a rule. Given
`theorem admitted (p q: wff): $ p $ > $ q $;`:

```
admitted
----
l1: $ p -> q $ by sorry!
l2: $ q $ by mp [#1, l1]
```

The goal is accepted without proof, and the block is otherwise checked as
usual: later lines may cite the admitted line, and the last line must
still match the declared conclusion. The compiler reports a warning at
each `sorry!`, so `-Werror` refuses the build, and `abc` exits with status
3 after writing the output. The MMB carries a `Sorry` instruction at that
line only, so the verifier checks every other step. `sorry!` takes no
bindings or references, and its goal may not contain holes.

The verifier no longer stops at the first admitted statement. It checks
every other statement, then names each admitted theorem and exits with
status 3, as mm0-c does. In the browser, a cell with an admitted line is
marked "admitted with sorry! · not verified" in place of its seal, and the
language server hovers `sorry!` and offers it alongside the search
tactics.

### Plugs as patterns

The two plug slots of `@abstract` accept a `$ … $` pattern over the view
binders in place of a bare binder name. A replacement rule with no
equivalence premise, such as De Morgan's law applied anywhere in a
formula, can then find its own site:

```
--| @view {x: wff} (A B: wff) (r: wff x) (p q: wff): $ p $ > $ q $
--| @abstract r p q x $ ¬ (A ∧ B) $ $ ¬ A ∨ ¬ B $
--| @fresh x
axiom DeM {x: wff} (A B: wff) (r: wff x):
  $ sb (¬ (A ∧ B)) x r $ > $ sb (¬ A ∨ ¬ B) x r $;
```

The walk tries the plug pair at each position before descending, so the
outermost site wins, and one substitution is shared by every site. The
binders the patterns solve are committed to the view state and carried
to the rule binders as usual. A bare name is the trivial pattern of one
already-solved binder, so existing `@abstract` rules behave as before.

### Manual

The manual's prose was revised throughout, and it documents `sorry!`
under "Admitting a line" and pattern plugs under "Plugs as patterns".

## Compatibility

Two exit statuses change. `abc` exits with status 3, after writing its
output, when a proof line is admitted with `sorry!`; a build without
`sorry!` is unaffected. `mm0-zig` exits with status 3 rather than 1 on an
MMB whose only defect is an admitted statement, and it now reports every
admitted theorem rather than the first. A malformed proof still exits 1.

The compiler package's result now includes warnings in `diagnostics` on a
successful compile, where the field was previously empty. The verifier
package reports an admitted statement as `ok: false` with `error:
"SorryUsed"` and a `sorry` count, where it previously reported the same
error without the count.

Everything else is additive. `!` is not an identifier character, so no
existing rule name is shadowed by `sorry!`, and a bare-name `@abstract`
plug is unchanged. The MMB format and the MM0 parser are unchanged. Source
builds still require Zig 0.15.2.

Aufbau remains pre-1.0 software; APIs and proof syntax may still change.

---

# Aufbau 0.0.8

Aufbau 0.0.8 closes three soundness holes in the verifier, makes
`@conversion` rules conditional, and adds Cardano's formula to the demo
zoo.

## Highlights

### The verifier checks the statement it was given

`verifyThm` ran a theorem's proof stream and confirmed the result was a
proof of *something*, but never replayed the theorem's own unify stream
against it. The conclusion was therefore never compared with the one the
`.mm0` file declares, and `Hyp`-introduced hypotheses were never
compared with the declared hypotheses. Both `verifyThm` and
`verifyAxiom` now run a statement-end unification pass mirroring mm0-c's
`UThmEnd` mode: `UHyp` pops the hypothesis list LIFO, `UDummy` is
rejected, and the stream must leave both the hypothesis list and the
unify stack empty.

Two smaller holes closed with it. A statement could cite itself, because the
loop passed the current term and theorem counts plus one as the
available count. mm0-c bumps its counters only after a statement verifies, and 
now so does this verifier. And `sorry` in a conversion position passed 
unrecorded: `ConvSorry` discharged its obligation without setting the flag that
fails the statement, so an admitted conversion could complete a proof
that then verified. The flag is now set before the stack is touched,
and `sorry` in a definition is rejected outright.

Each fix carries synthetic stream tests plus a hand-mutated MMB fixture
under `tests/mmb_mutants/`, paired with the `.mm0` it claims to prove
and with mm0-c as the oracle for the verdict.

### `@conversion` rules may be conditional

A direction-annotated theorem can now carry hypotheses:

```
--| @conversion ltr
axiom div_self (x: nat): $ x ≠ 0 $ > $ x / x = 1 $;
```

A match fires only once every premise is already established in the egraph, 
similar to egglog, so saturation stays a fixpoint computation rather than a 
proof search and a saturated miss is still a forced negative. An equational 
premise discharges when its two sides share an e-class, with the extracted 
chain as its proof. Any other premise discharges when its class is *proven*. 
`@congr` propagates provability, so under `a ≠ 0` and `a = b` the premise `b ≠ 
0` counts as proven once congruence on `≠` merges the two.

### Cardano's formula

The new `cardano` theory proves Cardano's formula for the depressed
cubic, with `conversion?` doing the algebra. There are no
root-extraction operations (the radicals are variables pinned by
hypotheses) so what the theorems check is the algebra behind the
formula: the sum of cubes, the resolvent product, and the formula
itself. Every proof body came from a one-line `conversion?` goal, which
each block keeps in a comment. The fixture ships in the web demo.

This showcases some low-level egraph improvements. Routes are now rendered 
through classes that contain themselves, def leaves open into ACUI bags during 
line checking, structured pattern members claim sub-bags of a seeded bag, and a 
bare-binder fold target is no longer misclassified as a self-loop that consumes 
its own redex.

### Annotations from other tools pass through

An unrecognized annotation is now a warning rather than an error. `@syntax` is 
accepted everywhere without being read, so grammar metadata for an external 
front end travels with the file. Only `@acui` and `@conversion` reach the
rewrite registry.

## Compatibility

Because of improvements to the verifier, an MMB file that a previous release 
accepted may in princple be rejected by this one. Proofs the compiler produced 
are not affected.

One source-level change: a token may be declared infix only once.  A `.mm0` 
file that reuses an infix token needs one of the two renamed — the `church` 
fixture's `bic` alias moved from `<->` to `<=>`. Constants shared between 
`notation` commands are unaffected, since interior constants are matched 
positionally rather than dispatched on.

Everything else is additive: conditional `@conversion` rules are a
relaxed enrollment check, and unrecognized annotations that were errors
are now warnings. Source builds still require Zig 0.15.2.

Aufbau remains pre-1.0 software; APIs and proof syntax may still change.

---

# Aufbau 0.0.7

Aufbau 0.0.7 adds alpha renaming to `conversion?`, closes the
last places where a binder had to be supplied by hand in a theory that
distinguishes variables from names, and publishes the manual. The
verifier is unchanged; the MM0 parser is stricter in one respect, noted
under compatibility.

## Highlights

### `conversion?` renames bound variables

A `@conversion` annotation takes a third role token, `alpha`, which enrolls
an alpha-renaming lemma:

```
--| @conversion alpha
axiom all_alpha {x y: nat} (p: wff x): $ (all x p) <-> (all y (sb x y p)) $;
```

A pairing scheduler compares same-head binder instances already in the egraph 
and, when one denotes the other under a lexical renaming of bound atoms, fires 
the lemma with `y` instantiated to the partner's atom. `y` always comes from an 
instance already present, so the egraph doesn't blow up too badly. Renamings 
nested several binders deep close outside-in, as substitution rules push each 
image through the next binder; alpha closure is only as complete as the 
enrolled substitution calculus, and where the image stalls the search reports a 
saturated miss rather than a forced negative. The `herbrand` fixture now proves 
bound-variable renamings next to its rules of passage, each from a one-line 
`conversion?` goal.

### Variables and names as separate sorts

A theory can keep quantifiable variables and proper names in distinct sorts
that both coerce into terms. `@recover` and `@abstract` hoist terms through the 
coercion: the recovery walk compares a quantifier body on the variable side 
against a concrete instance on the name side and re-sorts what it finds through 
the coercion graph. And the eigenvariable of a two-premise elimination, which 
occurs only in the discharged premise and never in the conclusion, is recovered 
from the premise's context split rather than guessed.

The new `zach` theory demonstrates this capability: first-order natural 
deduction after *forallx: Calgary*, which distinguished bound and eigenvariable 
sorts.

### The manual is online

The user manual is published at <https://grahamlk.me/Aufbau/manual>. 

## Compatibility

The MM0 parser is slightly stricter: hypothesis binders must now
follow all variable binders. This follows a convention that mm0-c enforces.

Everything else is additive: `@conversion alpha` is a new role token, and
the coercion-aware recovery and eigenvariable inference only supply
bindings that previously had to be written out — proofs that write them
still compile. Source builds still require Zig 0.15.2.

Aufbau remains pre-1.0 software; APIs and proof syntax may still change.

---

# Aufbau 0.0.6

Aufbau 0.0.6 is a small release with two `auto?` fixes and two new demo
theories. The verifier and the trusted kernel are unchanged.

## Highlights

### `auto?` finds witnesses the instance erases

A vacuous quantifier elimination, e.g. `⊢ (∀ x s0) → s0`, where the bound
variable does not occur in the body, needs a witness term, and nothing
about the goal can determine which one, precisely because substituting it
changes nothing. The search minted the witness metavariable, observed that
the resulting goal was already fully solved without it, and then carried
every branch into a validation failure for the binder it had never
assigned; the goal missed at any budget. Such a witness is now recognized
as genuinely underdetermined and taken from the theory's `@vars` pool. 

### Searches cannot take down the WebAssembly instance

The three wasm executables link with an 8 MiB stack, matching a native
thread, and the search's recursive descent carries a call-stack guard: a
branch that recurses close to the limit is abandoned and reported as an
exhaustion, naming the ladder phase and depth it stopped in and advising a
smaller goal or an intermediate lemma, since no search parameter raises
this bound. Previously a branching search could overrun the much smaller
default wasm stack. The guard is set above what real proofs reach; the deepest 
corpus in the test suite peaks at roughly a tenth of it.

### Linear logic and System F join the demos

`girard` is intuitionistic linear logic. It turns on the contrast the other 
sequent demos leave implicit: leaving the context's idempotence slot empty 
makes a context a multiset rather than a set, so every hypothesis is consumed 
exactly once, weakening and contraction are inadmissible, and they come back 
only under `!`. `reynolds` is System F as typing rules. Both are in the browser 
demo's theory picker, as is `diaconescu` (choice implies excluded middle), 
which the corpus already carried.

See the [changelog](CHANGELOG.md) for the complete list.

## Compatibility

The verifier and trusted kernel are unchanged; MMB files from earlier
releases verify as before, and existing `.mm0`/`.auf` sources compile
unchanged. The `auto?` change only adds proofs where the search
previously reported a miss, and a search stopped by the new call-stack
guard reports a budget-style exhaustion rather than a definitive negative.
Source builds still require Zig 0.15.2.

Aufbau remains pre-1.0 software; APIs and proof syntax may still change.

---

# Aufbau 0.0.5

Aufbau 0.0.5 makes `conversion?` write proofs the way a person would —
chains that ran to hundreds of lines now come out at hand-written length —
and teaches the compiler to speak German. The verifier and the trusted
kernel are unchanged: everything new lowers through ordinary proof lines
the 0.0.1 verifier already accepts.

## Highlights

### `conversion?` writes short chains

Emitted conversion chains are dramatically shorter. Extraction prefers
routes that traverse directed rules in their reducing direction; big-step
groups absorb whole rewrite cascades instead of being split mid-cascade by
a sibling subtree's reduction; a line identical to one already emitted
cites the earlier label; consecutive steps compose with their own sort's
transitivity at the deepest position they share and transport through the
enclosing congruences once, the way a person composes equalities with
`eq_trans`; and when an AC operator is also declared `@acui`, pure
rearrangement steps are elided outright — the line check's normalized
validation re-derives them. On the manual's lambda-calculus examples: the
Y-combinator fixpoint chain drops from 35 lines to 12 (the hand-written
proof's shape), Church `2·succ` application from ~185 to 16, Church
`1 + 1 = 2` from ~2160 to ~100, and the 16-digit carry cascade from ~1670
to ~120.

### Diagnostics in German

One binary embeds a complete message catalogue per language. Select with
`--lang de` (or the `ABC_LANG` environment variable) on the CLI, or pass
`locale: "de"` to `loadCompiler`, `loadLspServer`, or
`loadLspServerWorker` in the WebAssembly packages; `setLocale` switches at
runtime. Everything the compiler says is localized — error and note
prose, context lines, and the error/warning/note framing labels. A
missing translation is a compile error, so a locale cannot ship partially
translated.

Underneath, the diagnostic pipeline was reworked for the purpose: one
renderer and one catalogue serve the CLI, the language server, and the
WebAssembly compiler; the web compiler's JSON `message` field carries the
fully rendered diagnostic (it was summary-only, so detail lines never
reached the web editor); and every error that can reach a diagnostic now
has written prose — raw Zig error identifiers no longer leak.

### Fixes

- A normalizer failure inside `conversion?`'s big-step commit gate no
  longer kills the whole search: the gate declines the group and falls
  back to elementary proof steps, and its acceptance test now replays the
  checker's exactly.
- Big-step `@rewrite` normalization opens redexes buried inside
  already-concrete subtrees instead of reporting "no reduction" on
  expressions it could reduce.
- An equation goal whose sides converge during seeding no longer stops
  saturation for good when the direct proof cannot be lowered, and a
  degraded extraction is reported as "conversion found, proof not
  extracted" rather than a flat miss.
- The def_ops unit-test suite runs under `zig build test` again — it had
  silently run zero times since an April test reorganization — with its
  accumulated rot repaired.

See the [changelog](CHANGELOG.md) for the complete list.

## Compatibility

The verifier and trusted kernel are unchanged; MMB files from earlier
releases verify as before, and existing `.mm0`/`.auf` sources compile
unchanged. Locale selection is opt-in and defaults to English. Embedders
that display the WebAssembly compiler's JSON `message` field now receive
the full rendered diagnostic rather than the summary line alone.
`@aufbau/lsp`'s worker protocol gained a `locale` message type, backward
compatibly. Source builds still require Zig 0.15.2.

Aufbau remains pre-1.0 software; APIs and proof syntax may still change.

---

# Aufbau 0.0.4

Aufbau 0.0.4 ships the Aufbau Manual, lets proofs cite hypotheses by name,
teaches `conversion?` to prove equations outright and to take big steps
through computations, and makes `auto?`'s witness invention standing policy
rather than an annotation-gated retry. It is also the first release to
change the trusted kernel since 0.0.1 — three fixes, each making it
stricter.

## Highlights

### The Aufbau Manual

[The Aufbau Manual](https://gleachkr.github.io/Aufbau/manual/) is a
book-length guide with live proof-editor cells throughout: the examples
compile in the browser as you edit them. It runs from a first proof through
the MM0 and `.auf` languages and a section on designing theories, to five
worked theories — a Hilbert calculus, natural deduction, Peano arithmetic,
the lambda calculus, and program correctness — plus embedding guidance and
reference appendices for the annotations, search parameters, and grammars.
CI compiles every live cell and diffs the outcome against a recorded
baseline, so the examples cannot silently rot.

### Cite hypotheses by name

`#h` refers to the hypothesis declared by a named binder in a theorem or
lemma header (`(h: $ a $)`), anywhere a positional reference like `#2` is
legal, with language-server validation, hover, and completion. Positional
references keep working; arrow-form hypotheses have no name and stay
positional.

### `conversion?`: equation goals and big steps

A goal that is itself an equation — `$ 2 + 2 = 4 $ by conversion?` — now
proves itself. The search seeds both sides, rewrites one into the other,
and grounds the chain with `refl`: no reference line, and no transport rule
required of the sort's `@relation` bundle.

When the theory also enrolls `@rewrite` rules, emitted chains take big
steps: a fold step whose result sets off a rewrite cascade becomes one line
stating its conclusion in rewrite-normalized form, the same way a
hand-written proof cites `beta` with the reduced conclusion. Steps that
cannot be re-derived that way keep the elementary form, so mixed chains are
fine. The same directed normalization also runs as a semantic step inside
`auto?`, so goals blocked behind an unreduced redex can match after
normalizing.

### Witness invention as standing policy

An `@auto`-enrolled rule may now be applied with the binders the goal does
not determine opened as existential metavariables — in the main search
phases, at every depth, with the metavariable carried into nested
sub-goals. Un-enrolled rules get a constrained last-resort form that
invents nothing, and principal enumeration no longer needs an annotation
at all.

### Clearer diagnostics

Diagnostics were reworked against a graded battery of beginner mistakes.
Citing a term as a rule, citing a line label as a rule, citing a later
line, and leaving a search placeholder in a finished proof each name the
misunderstanding; a conclusion mismatch states what the theorem concludes
against what the last line proves; and math-string parse failures are
sort-aware — text that parses under a different sort is reported as
exactly that.

### Three strictness fixes in the trusted kernel

- More than 55 bound variables in scope is now an explicit error instead
  of silent dependency-bit truncation, which could let a
  dependency-violating proof verify.
- Definition dependency masks are emitted in the MMB spec's index space.
  Definitions declaring a dummy before a bound binder previously produced
  masks that mm0-c rejects; recompile MMBs built from such definitions.
- Result-sort dependency lists on `term` and `def` declarations are
  honored end-to-end, so a definition can no longer launder away a
  dependency its body actually has.

### Fixes

- `prefix` and `notation` declarations with a trailing argument at the
  operator's own precedence now register the level right-associative, as
  mm0-c does, rejecting a grammar ambiguity abc previously accepted.
- Alpha-freshening repair handles several blocked binders at once.
- Hypothesis references resolve correctly through multi-name binder groups
  (`(h1 h2: $ a $)`), which the language server previously paired one
  hypothesis per formula — sliding every name after the first onto the
  next formula.
- A proof line that does not parse no longer costs the rest of its block:
  the language server recovers line by line, in indexing and analysis
  both.
- `@aufbau/lsp` can be loaded straight from a CDN: the worker now boots
  through a same-origin `blob:` shim in the cross-origin case.
- The symbolic search engine no longer leaks memory on every rewrite-rule
  instantiation.

See the [changelog](CHANGELOG.md) for the complete list.

## Compatibility

This release tightens the trusted kernel; nothing previously rejected is
newly accepted. Now rejected: theories with more than 55 bound variables
in scope, grammars pairing a trailing-argument notation with an `infixl`
at the same precedence level, and definitions whose bodies have free
variables their result type does not declare. MMB files from earlier
releases verify unchanged with one exception: definitions declaring a
dummy before a bound binder produced off-spec dependency masks (mm0-c
always rejected them), and those files should be recompiled. Proof syntax
is additive — named hypothesis references are opt-in — and existing
`.mm0`/`.auf` sources compile unchanged unless they relied on a newly
rejected shape. Source builds still require Zig 0.15.2.

Aufbau remains pre-1.0 software; APIs and proof syntax may still change.

---

# Aufbau 0.0.3

Aufbau 0.0.3 teaches `conversion?` to compute, and makes it considerably
harder to break. It adds `@compute`, a directed-computation counterpart to the
`@conversion` equality-saturation rules, and a substantial batch of fixes to
saturation, proof extraction, and failure reporting. The verifier and the
trusted kernel are unchanged: everything new lowers through ordinary proof
lines that the 0.0.1 verifier already accepts.

## Highlights

### `@compute` — directed computation inside `conversion?`

A `@compute ltr` (or `rtl`) annotation enrolls a hypothesis-free theorem
concluding `rel(lhs, rhs)` as a *computational* rule. Compute rules are
excluded from general equality saturation; instead, a directed fold scheduler
inside the same egraph reduces each node's first fresh match once, running to
fixpoint before each saturation iteration. For a terminating rule set this
makes computation cost linearly many folds where undirected saturation
explores an exponential closure: the motivating digit-addition table with
carries folds 16-digit sums to a found, verified chain at plain defaults,
where the same rules as `@conversion` grind a widened search to a
budget-limited fixpoint.

Theorem variables are inert constants to the fold — `x + 0` reduces by an
enrolled zero law just as a constant sum does — and rules with bound binders
enroll too, provided the chosen direction binds every binder from the matched
term (a fold may consume a quantifier, never invent one), with their
variable-dependency side conditions enforced by the same match-admission gate
as `@conversion` rules. That combination is enough to run an equational
lambda calculus: the test suite evaluates beta-reduction through an explicit
object-level substitution operator, with capture avoidance falling out of the
dependency conditions, and folds applied lambda terms down to numerals.

Fold steps lower as ordinary rule citations, so the verifier sees nothing
new. Because the fold commits to one reduction order, a saturated miss with
compute rules enrolled is reported as *not* a forced negative, and
declaration order is the fold's redex priority — `docs/rewrite_system.md`
covers how to order a rule table.

### Sturdier saturation, extraction, and failure reports

Most of the release is `conversion?` keeping its promises under stress. The
search no longer stalls permanently when a dense equation cluster floods rule
matching (the applied-match ledger now persists across iterations), no longer
exhausts memory when rules build nested results over AC-absorbed operators,
and a budget-capped run that changes nothing now ends as a *budget-limited
fixpoint* — the report says outright that raising `iters:` cannot help,
instead of suggesting a larger value that would burn minutes reaching the
same place.

Proof extraction — the step that turns a convertible egraph into a verified
rewrite chain — was hardened against three classes of self-referential
structure: e-classes merged with compounds of themselves (which previously
recursed without bound and could crash the language server), classes that
contain their own children via vacuous rewrites like `x + 0 = x` (which
could fail to extract, or worse, miscite a rule instance), and rule
instances whose nested sums canonicalized differently at explanation time
than when the rule fired. Provably convertible goals in all three shapes now
emit ordinary verified chains.

### Fixes

- `conversion?`'s dependency gate now honors *declared* variable
  dependencies, not just structural ones: a theorem variable `(m: tm y)`
  depends on `y` through its binder declaration alone, and a rule match
  whose side condition required avoiding `y` was previously admitted anyway
  — the search could claim a capture-unsound goal proven and emit a chain
  the verifier rejects. Such matches now defer honestly, in both match
  admission and extraction.
- Explanation extraction terminates on cyclic ground-sum classes instead of
  overflowing the stack mid-session in the language server.
- Bag-member claiming falls back to structure-matching the rule pattern
  against recorded members when re-instantiation lands in a class the union
  never touched (carry rules hit this on every chain).

See the [changelog](CHANGELOG.md) for the complete list.

## Compatibility

MMB proof files produced by earlier releases remain valid. Proof syntax is
additive: `@compute` is opt-in, and existing `.mm0`/`.auf` sources compile
unchanged. Source builds still require Zig 0.15.2.

Aufbau remains pre-1.0 software; APIs and proof syntax may still change.

---

# Aufbau 0.0.2

Aufbau 0.0.2 is a feature release focused on proof automation. It adds an
equality-saturation tactic, richer feedback from the existing search, and a
substantial rework of the compiler's error messages. The verifier and the
trusted kernel are unchanged: everything new lowers through ordinary proof
lines that the 0.0.1 verifier already accepts.

## Highlights

### `conversion?` — an equality-saturation tactic

A new search placeholder, `conversion?`, proves a goal by rewriting. It builds
an egraph from the goal and the surrounding proof context, saturates a set of
rewrite rules under congruence, and — when the goal becomes convertible to a
hypothesis or an earlier line — replaces the placeholder with an ordinary
proof: the rewrite chain, its congruence lifts, and a final transport. A
saturated miss is reported as a genuine negative; a run stopped by its budget
says so and suggests wider limits.

Rules come from three places:

- `@conversion` annotations enroll a hypothesis-free theorem concluding
  `rel(lhs, rhs)` for a registered `@relation`, with a direction token.
- `@conversion assoc` / `comm` role tokens certify a theorem *is* an
  operator's associativity or commutativity law. An operator with both (and
  `@congr` coverage) is absorbed into the term representation itself:
  applications intern as flattened, sorted multisets, so AC reasoning costs no
  saturation work and large conjunctions stay tractable where a plain tree
  representation blows up exponentially.
- `@conversion unfold` / `fold` / `both` on a definition enrolls its own
  defining equation, so goals split across a definition boundary close without
  a hand-written bridge. Definitions with hidden dummy binders may enroll only
  `fold`, which is sound by construction.

Local equations participate automatically: a hypothesis or earlier line of the
form `rel(lhs, rhs)` acts as a ground rewrite between its sides (the `simp [h]`
analogue), no annotation needed. With no `@conversion` rules present at all,
`conversion?` degrades to a congruence-closure prover over those local
equations.

Rules with bound binders — quantifier rules of passage, vacuous-quantifier
drops — respect their variable-dependency side conditions by construction: a
match enters the egraph only when the verifier's disjointness conditions are
satisfiable, and the emitted chain cites a representative that satisfies them.
The new `herbrand` demo fixture exercises this end to end, with prenexification
proofs generated entirely by `conversion?`.

### Richer `auto?` feedback and per-call tuning

A failed `auto?` search now explains *how* it failed: a definitive exhaustion
of the space up to the depth limit versus a truncation by the work budget or
per-phase fuel (naming the ladder phase and depth it died in), how many
candidates were validated versus accepted, and the most-tried rules. Any
search placeholder accepts per-call parameters — `auto? (depth: 8, nodes: 512,
fuel: 8192, budget: 13)` — to widen one search without moving the engine
defaults.

### Logical error messages

The compiler's diagnostics for failed rule applications were reworked to
explain failures in logical terms — which premise or conclusion region does not
line up, expected versus found shapes pretty-printed in the theory's own
notation, which constraint ruled out every remaining match, and dependency
clashes stated as constraints on variables ("bound variables x and y must be
assigned distinct variables") rather than as raw dependency bitmasks.

### `unpack` code action

The language server offers to rewrite a proof line containing inline rule
applications into separate labeled lines, one per hidden application, with each
new assertion filled in from the checked conclusion.

### Fixes

- The WebAssembly compiler escapes all string values in its JSON result, so a
  diagnostic that echoes a source token containing a JSON-special character no
  longer produces output that `JSON.parse` rejects.
- `conversion?` tree-mode matching is memory-bounded: a pathological rule set
  terminates as a capped miss instead of exhausting memory.
- Capture-unfolding of a hidden-dummy definition is rejected at compile time
  rather than producing a proof the verifier later rejects with `DepViolation`.

See the [changelog](CHANGELOG.md) for the complete list.

## Compatibility

MMB proof files produced by 0.0.1 remain valid. Proof syntax is additive: the
new annotations and search placeholders are opt-in, and existing `.mm0`/`.auf`
sources compile unchanged. Source builds still require Zig 0.15.2.

Aufbau remains pre-1.0 software; APIs and proof syntax may still change.

---

# Aufbau 0.0.1

Aufbau 0.0.1 is the first experimental release of the Aufbau Metamath Zero
verifier and proof compiler.

## Included

- `abc`, a native compiler from MM0 source and Aufbau proof scripts to MMB.
- `mm0-zig`, a native verifier for MM0/MMB proof pairs.
- WebAssembly packages for the compiler, verifier, and language server:
  `@aufbau/compiler`, `@aufbau/verifier`, and `@aufbau/lsp`.
- `@aufbau/editor`, browser custom elements for editable theories, proofs, and
  statement indexes, with local compilation and optional language-server
  support.
- The hosted [web demo](https://gleachkr.github.io/Aufbau/).

The npm WebAssembly loaders support browsers and Node. The language server's
worker transport and `@aufbau/editor` require a browser environment.

Source builds require Zig 0.15.2. See the
[README](https://github.com/gleachkr/Aufbau#readme) for build and usage
instructions.

## Status and known limitations

This is pre-1.0 software. APIs and proof syntax may change in later releases.

Aufbau is licensed under the Apache License 2.0.
