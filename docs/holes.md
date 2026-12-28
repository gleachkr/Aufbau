# Proof holes

Holes let an Aufbau proof line omit a subexpression that the compiler can
recover from the cited rule, refs, and surrounding context. They are a
frontend elaboration aid: the trusted MMB verifier never sees a hole, and
neither does the checked theorem IR. Successful elaboration always emits an
ordinary fully-concrete proof.

## Mental model

A hole is a placeholder for **one concrete theorem-local subexpression**.
The user writes a registered token in place of that subtree, and the
compiler fills it from whatever the selected rule application produces.

```mm0
--| @hole _wff
provable sort wff;
axiom and_elim (a b: wff): $ a ∧ b $ > $ b $;

theorem t (p r s: wff): $ p ∧ (r ∨ s) $ > $ r ∨ s $;
```

```proof
t
-

l1: $ _wff $ by and_elim [#1]
```

The user writes `_wff` in place of `r ∨ s`. After matching `and_elim`
against the cited reference `p ∧ (r ∨ s)`, the compiler binds `b` to
`r ∨ s`, instantiates the conclusion, and fills `_wff` from that concrete
subtree.

The same idea covers more interesting cases:

- a witness that `@view` / `@recover` / `@abstract` extract from a
  normalized rule shape;
- a context expression (`_ctx`) on every line of a natural-deduction
  derivation, so the user does not have to retype the context;
- ordered fallback rule chains, where the first candidate to fully
  succeed is the one that fills the holes.

Holes themselves are *not* a proof-search facility. Each hole is
filled by one selected rule application, by reading the concrete subtree
that the application's binders force into that position. For inline rule
applications, a parent passes each child an expected-conclusion hint built
from the binders the line's visible parts determine, but there is still no
global backtracking across parent and child choices. To have a proof
*found* that fills the holes, write `auto?` as the line's justification
(see [Proof search](proof_search.md)).

---

## `@hole`

Holes are opt-in per sort. Attach a `@hole` annotation to a sort
declaration with exactly one raw math token after the tag:

```mm0
--| @hole _wff
provable sort wff;

--| @hole _ctx
sort ctx;
```

The token is any single raw math token that does not collide with
existing syntax. It does not have to be derived from the sort name —
`?` would be valid if it is otherwise unused.

A sort without `@hole` does not have a hole token. `_wff` and `_ctx`
remain ordinary math tokens unless explicitly registered.

### Validity rules

- exactly one token follows `@hole` (errors: `InvalidHoleAnnotation`);
- at most one `@hole` per sort (`DuplicateHoleAnnotation`);
- the token must not already be claimed by another sort
  (`DuplicateHoleToken`);
- the token must not collide with a `@vars` token, term name,
  notation token, or formula marker (`HoleTokenNameCollision`).

### Anonymous identity

Each occurrence of a hole token is a **fresh, independent hole**. So:

```proof
$ _wff -> _wff $
```

is two holes, not one shared hole. A hole shared across lines is a
named unknown (below).

The other lines of the proof may still fix a hole. The pre-pass that
solves named unknowns (below) runs on every proof with a hole, and gives
each anonymous hole a variable of its own: a line that cites the hole's
line, a binding, or the theorem's conclusion when the hole's line is the
last, may force its value. A hole forced in full is written as that value
before its line is checked, so with `theorem t: $ P $` the proof

```proof
l1: $ _wff $ by exact?
```

searches for `P`. A hole the pre-pass forces only in part is read as
its forced shape, the open parts holes again, as a named unknown is (see
**How names are solved**), to infer the rule's variables: for a context
hole whose line a later `G , p ⊢ …` premise cites, they are inferred from
`_ctx , p`. The line still states what the rule concludes at the hole, in
the rule's own order and with its repeated members. Whatever is left open
is filled by the line's own check, as described under **Elaboration**:
only that check may fill a hole by preference (the smallest context, the
unit) where the lines force nothing, since no other line shares the hole.

---

## Named unknowns: `@unknown`

A named unknown is a hole with an identity that spans the lines of one
proof: `_wff` means "fill this from this line", `?a` means "fill this from
anywhere in the proof". They are opt-in per sort, and the theory chooses
the prefix:

```mm0
--| @hole _wff
--| @unknown ?
provable sort wff;

--| @hole _ctx
--| @unknown ?Γ
sort ctx;
```

A math token that starts with a sort's prefix and is longer than it is a
named unknown of that sort; the rest of the token is the name. Where
prefixes overlap, the longest wins (`?Γa` is a context), and a token that
is itself a prefix names nothing (`?Γ` alone is an unknown token).

```proof
l1: $ G , ?h ⊢ ?h $ by ax []
l2: $ G ⊢ p → p $ by imp_intro [l1]
```

Nothing on `l1` fixes `?h`; `imp_intro` on `l2` does, so `l1` checks as
`G , p ⊢ p`.

A named unknown may also stand where a term takes a bound variable
(`∃ ?x ?p`), and the proof must fix it as a variable: one of the
theorem's, or a name from the sort's `@vars`. Lines that fix it as
anything else clash, as lines that give a name two values do. An anonymous
hole may not stand there, since nothing else could name the variable it
stands for.

A rule's bound variable can face only holes on the line that applies it:
with `le_unfold (g: ctx) (a b: nat) {k: nat}: $ g ⊢ a ≤ b $ > $ g ⊢ ∃ k
(a + k = b) $`, the line `$ g ⊢ ∃ ?x ?φp $ by le_unfold [#1]` has `?x`
where `k` is and `?φp` around its other place, no premise mentions `k`,
and no argument of the rule may depend on it. Nothing then fixes `k`, and
any variable the line doesn't use does as well as another, so the checker
names it as for `@fresh`, from its sort's `@vars` pool
(`hiddenBoundBinders`): `?x` becomes `k` and `?φp` becomes `a + k = b`. A
sort with no pool leaves the variable to be named, by an explicit binding
or another line. So does an argument that may depend on it: with `gen {x:
nat} (p: wff x): $ p $ > $ ∀ x p $`, `$ _wff $ by gen [#1]` from `P x`
could state `∀ x P x` or `∀ k P x`, which are not renamings of each other.

### Validity rules

- exactly one token follows `@unknown`, at most one per sort
  (`InvalidUnknownAnnotation`, `DuplicateUnknownAnnotation`);
- no two sorts share a prefix (`DuplicateUnknownPrefix`);
- the prefix holds no delimiter character (`?a` would split);
- no math token declared before the annotation may start with the prefix
  (`UnknownPrefixCollision`), nor any declared after it
  (`HoleTokenNameCollision`), and no later delimiter may occur in it
  (`UnknownPrefixCollision`); only the sort's own `@hole` token may equal
  the prefix.

### How names are solved

A name belongs to one theorem's proof. Before the lines are checked, a
pre-pass solves the names, and the anonymous holes with them, from all
the lines at once: each rule
application's conclusion equals its statement, each premise equals what
its reference states, each explicit binding equals its binder, and the
last line equals the theorem's conclusion.
Only the lines a hole reaches take part: a line that holds a hole, a line
that cites one, and a line with a hole in a binding. Any other
line says nothing about a name, so a mistake in it is reported as that
line's own error.
The pre-pass unifies these first-order and commits only what every
successful check must agree with:

- an equation under a `@rewrite` head is solved by the normal forms of its
  sides, once both are headed by a term that is neither a definition nor a
  `@rewrite` head; until then it waits for other equations to fix more.
  The pass's unknowns count as possibly mentioning every variable, so a
  rewrite that needs one to avoid a variable (a vacuous substitution, or a
  substitution pushed under a binder) does not fire on it. When `ex_intro`
  proves `∃x (F x ∨ G x)` from a line that ∨-introduction left as
  `F a ∨ ?q`, its premise `[x := ?t] (F x ∨ G x)` normalizes to
  `F ?t ∨ G ?t`, which fixes `?t` and `?q`. An equation still waiting
  when nothing else is left to solve, between a term under a `@rewrite`
  head and a term whose head decides it, holds only if the first rewrites
  at the top, so each rewrite rule of that head is tried as a `@fallback`
  rule is (below). The rule's other binders must avoid the bound variables
  it does not let them depend on, and an unknown there is narrowed to one
  that does. Swapping `∀x ∀y P(x, y)` with two ∀-eliminations, the first
  line's `[x := ?t] (∀y P(x, y))` must equal the `∀` the second cites, which
  only the rule pushing the substitution under `∀y` gives, with `?t`
  avoiding `y`;
- an equation between two applications of one definition equates their
  arguments, when the definition's body fixes each of them. Any other
  equation under a definition unfolds the later definition, with a
  fresh unknown for each of its hidden variables, and equates the body
  with the other side. A line `$ ?a ∉ 0 $` cited where a rule expects
  `¬ p`, with `p` fixed to `c ∈ 0` by another premise, fixes `?a` as `c`.
  A definition that ignores an argument fixes nothing there. A definition
  standing for a whole `@acui` bag unfolds before the bag is read; one
  that is a member of a bag waits, as a member under a `@rewrite` head
  does;
- two applications of an `@acui` combiner are solved as bags under the
  combiner's laws, and only where the answer is forced (a member that can
  equal one member of a side with no rest, a single rest taking what is
  left). Whether two members can be equal is read off their normal forms:
  an ∃-elimination's minor premise `Δ , [x := a] (F x) ⊢ χ`, with `Δ` left
  out, against a line's context `R , ?h` fixes `?h` as `F a`, which `R`
  cannot be. A symmetric split (`{g, p, q} = {Γ, ?a, ?b}`) stays open. A unit
  is dropped only where unit laws remove it from both sides, and a rest
  keeps the units its side writes;
- a rule with `@view`, `@recover`, `@abstract` or `@fresh` is checked
  through its view, but the proof applies the rule itself, so the rule's
  own conclusion and premises are equated (a substitution in them is a
  `@rewrite` head, solved as above). With `ex_elim` read this way, a line
  `$ Γ ⊢ ?c $` cited as its minor premise takes the goal's conclusion. A
  rule with `@freshen` may rename the bound variables inside the arguments
  it names, so each of its statements takes those arguments as unknowns of
  their own, and only its other arguments tie the statements together:
  `ex_elim`'s `@freshen c x` leaves `x`, `p` and the contexts forced;
- a line whose rule has `@fallback` checks by one rule of the chain. Each
  rule is tried against everything else the pre-pass solved; a rule that
  clashes, or takes another number of premises, cannot be the one that
  checks. When one rule is left, its equations are committed; when several
  are, a name takes a value only if every one of them gives it that value.
  A `↔E` pair with an open conclusion is decided by its minor premise; a
  `∧E` pair whose side is open still fixes the context both rules share;
- when the equations clash, the first line by which they do (found by
  solving ever longer runs of lines from the first) gives none of its own:
  its statement still stands for the lines that cite it. The block is
  solved again without them, and so on until the lines left agree; what
  they force is bound, and each line that clashes is checked with it and
  fails its own check.

Then the lines are checked in order. A solved name, or a solved anonymous
hole, is written as its value. A name the pre-pass solved only in part is written as its forced
shape, with the parts still open as holes: a part that stands for another
name as that name, any other part as an anonymous hole. With a later
conjunction elimination `l2: $ P u $ by and_l [l1]`, the line
`l1: $ ?f $ by all_elim [#1]` is checked as `$ P u ∧ _ $`, so
`all_elim`'s `@recover` can read `u` off the visible conjunct. A part of
a shape under a `@rewrite` head that still has open parts shows nothing,
and is written as one hole: `[a / x] ?r` may rewrite to anything once `?r`
is known. In an `@acui` combination with a unit or an idempotent
law, the open parts that stand for no name are written as one hole, and
the unit is dropped: several holes there could share the members out any
way, and say no more than one. So `or_elim [n1, …]` with `n1: q ⊢ …`
forces `G , H , K` on its conclusion's context, with `H` and `K` open, and
`?Γ` is written as `q , _ctx`; when `n1`'s context is `_`, nothing is left
but a hole, and `?Γ` stays as written. Without commutativity only
neighbouring holes are merged. The line still binds the name itself, to
all of what it checked as. An unsolved name is a hole whose first fill
binds it: every later
occurrence takes that value, and a later line that fills it differently is
an error (`NamedUnknownConflict`), as is one line filling it twice
differently. The occurrences of a name in one line are filled alike: in
an ACUI context the members that hold names are paired with the context's
members so that each name takes one value, so `G , ?a , ?b , ?a` against
`G , p , p , q` fills `?a` with `p` and `?b` with `q`. That pairing is a
search; it stops after 1,000,000 tries with `NamedUnknownPairingLimit`.
A line that checks through a rewrite that changes its shape binds
nothing.

A line that fails while it still holds names the proof does not determine
yet, with no value and no forced shape, or an open part of one, keeps its
error and gains a note listing them: "the proof does not determine ?h yet;
this line may check once it does". The note says "may": the compiler does
not check the line again, so a line that is wrong for every value of its
names gets the note too. Errors no value could change, such as a malformed
reference or an unknown rule, get no note.

When the lines' equations clash, the note says so instead, on a line that
still holds names the proof does not determine and on the first line by
which they clash, naming that line and, when two terms could not be equal,
the two: "the proof does not solve ?f: the lines up to l3 give the named
unknowns values that disagree (v cannot equal u)".

In the wasm compile result every note carries its `kind` and its fields
beside the rendered `message`, so a host need not read the English:
`{kind: "names_not_determined", names: ["?h"]}`, and
`{kind: "names_clash_terms", names, line, lhs, rhs}` (`names_clash` without
the terms). Field names are camelCase.

A name may also stand in an explicit binding, so that a rule application
says which unknown a binder is: `imp_intro (a := $ ?h $)` discharges the
assumption `?h`. A binding whose names are all known by the time its line
is checked is an ordinary binding; a name in it stands for its value with
the value's substitutions carried out (`P(c, y)`, not `[x := c] P(x, y)`),
as the rule variable would be inferred. One that still has holes leaves its
binder to inference, and once the line checks, the binder's value must
fit what the binding writes (`HoleyBindingMismatch` otherwise); the names
it fills are bound as a statement's are.

```proof
l1: $ ?x → ?x $ by triv
l2: $ p → p $ by triv (a := $ ?x $)
```

Only `l2`'s binding ties `?x` to `p`; the pre-pass writes it into `l1`.

An open goal line (`by ?`) is reported once the whole block is checked,
so its goal shows what any line fixed of its names: a solved name as its
value, a partly solved one as its shape, and an open one as its name.

```proof
l1: $ ?c $ by ?
l2: $ (p → p) → q $ by ?
l3: $ q $ by mp [l1, l2]
```

Here `l1`'s goal is `p → p`. An inline `?` still shows the goal its own
line fixed.

---

## Where holes may appear

### Allowed

- proof-line assertions in `.auf` files;
- ordinary expression positions, including subexpressions under an
  object-language binder (e.g. `sb a x _wff`);
- whole-context positions on sorts that have ACUI metadata
  (e.g. `_ctx ⊢ A`);
- explicit binding formulas like `(name := $ _wff → q $)`: the binder is
  inferred, then checked against the written shape (see named unknowns
  above).

### Rejected

- inside `.mm0` source — holes are a proof-side feature only;
- anonymous holes in bound-variable positions of a binder (e.g.
  `sb a _wff x` where the second argument is a bound variable); a named
  unknown may stand there (see named unknowns above);
- in refs (only the assertion may contain holes);
- an anonymous hole in a binding for a bound binder, for the same reason.

A line whose holes can be filled in more than one non-structural way is
rejected as ambiguous. Structural ACUI contexts have a ranked preference
order described below.

---

## Elaboration

### Parse once, fill late

A holey assertion is parsed once into a surface `Expr` tree (the trusted
parser exposes a hole-aware entry point that admits registered hole
tokens). Hole identity belongs to the user's line, not to any one
candidate rule, so the same parsed surface expression is shared across
the entire `@fallback` chain.

The checked lines stay concrete: a holey surface expression never
reaches the checked IR until every hole has been filled, so the checked
IR and MMB emitter remain unchanged. A holey expression is interned only
as something to match against, with a line hole for each hole: the line
itself during inference, and an inline sub-proof's expected goal
(below), which is only a hint.

### Hole-free fast path is preserved

If the parsed assertion has no holes, the compiler keeps using the
existing pipeline unchanged — including strict unify replay where it
already applies. Hole-aware machinery activates only when the assertion
actually contains a hole.

### Candidate-local fill

For a holey line, every candidate (the named rule plus any
`@fallback` rules) goes through this loop:

1. match the candidate's hypotheses against the cited refs;
2. match the visible (non-hole) structure of the user's assertion
   against the candidate's conclusion template, using `@view`,
   `@recover`, `@abstract`, and automatic normalized comparison where
   needed. A rule variable facing a part with a hole takes nothing from
   it, but the value it gets elsewhere must fit that part's visible
   structure: `$ p , p -> q |- _wff -> q $ by ax []` takes `a := p -> q`,
   not the smaller split `a := p`. An ACUI combination with a hole in a
   member fixes no rule variable by position, since its members line up
   with the template's only modulo order: in `$ p , q -> _wff |- p $` by
   `ax`, `a` is `p` from the right, and `g`, which must hold
   `q -> _wff`, stays open in either member order;
3. instantiate the candidate's concrete conclusion;
4. compare that concrete conclusion against the holey surface
   assertion: every visible position must match (exactly or via
   transparent-def conversion); each hole position records the
   concrete subtree it covers;
5. each hole's recorded sort must match the concrete subtree's sort
   (`HoleSortMismatch`);
6. if any hole is unresolved or any constraint disagrees, reject
   the candidate.

The first candidate that fully succeeds wins. Its concrete conclusion
is what the rest of the checked-line pipeline sees, and holes are
gone from that point on.

### Inline sub-proofs

An inline sub-proof gets the part of the line its rule's premise
covers as its expected goal. When that part has a hole in it, or a
rule variable the holes leave open, the sub-proof still gets it, with
an anonymous meta hole in each such place:

```text
l1: $ (Q \/ P _obj) /\ P c $ by and_intro [or_r [pc []], pc []]
```

Here `or_r` expects `Q \/ P ‹hole›`, reads `a := Q` from the visible
part, and its own premise `pc` gives `b := P c`. The sub-proof solves
against the goal as against a holey line, with the structural solver: a
rule variable facing a part with a hole takes nothing from it, though
the value it gets elsewhere must fit that part's visible structure, and
the hole-free parts match as usual. Meta holes spend no dependency slot,
so a theorem can hold any number of holey lines. A hole the proof does
not determine still fails: `or_l [q []]` in place of `or_r [pc []]`
leaves `or_l`'s `b` open (`MissingBinderAssignment`).

A rule variable that occurs more than once in the line takes what every
occurrence shows. Under `both (a): $ a $ > $ a /\ a $`, the line
`$ (Q \/ _wff) /\ (_wff \/ P c) $` gives `a := Q \/ P c`. Parts under
an ACUI combiner are not combined, since their order is not fixed; the
first occurrence stands there, unless a later one has no hole.

The rest of the hint (the refs to the sub-proof's left, explicit
bindings, fallback to plain inference) works as on a line without holes;
see `docs/proof.md`, "Chained rule applications".

### Diagnostics surface for failed lines

When no candidate succeeds, the compiler raises one of:

- `HoleyInferenceMismatch` — the visible structure of the line
  could not be reconciled with any candidate's conclusion or
  hypotheses;
- `HoleConclusionMismatch` — visible structure agreed, but the
  candidate's instantiated conclusion does not actually fit the
  holey assertion;
- `HoleyBindingMismatch` — the line checked, but a binder's value does
  not fit the explicit binding written for it with holes;
- a hole-specific failure such as `HoleSortMismatch`, recovered with
  enough span information to point at the offending hole token.

`@fallback` diagnostics still walk every candidate, so a failure
report includes which rule was attempted and where filling failed.

---

## Interaction with view/recover/abstract

Holes do not change how `@view`, `@recover`, or `@abstract` work; they
just give the matcher fewer concrete starting positions. The user's
visible structure still drives the view match, the cited refs still
provide concrete witness data, and derived bindings still consume the
resolved view state.

The new piece is that some surface positions are deferred. When the
candidate's concrete conclusion is finally instantiated, the holes are
filled from whatever subtree sits at each hole position — including
witnesses that `@recover` extracted from refs or that `@abstract` rebuilt
as a one-hole context.

Worked example with `@recover`:

```mm0
--| @hole _obj
sort obj;

term rel (a: obj): wff;
term all {x: obj} (p: wff x): wff;
prefix all: $A.$ prec 41;

def hidden_rel {.a: obj}: wff = $ A. a (rel a) $;
axiom hidden_rel_ax: $ hidden_rel $;

--| @view {x: obj} (t: obj) (p: wff x) (q: wff): $ A. x p $ > $ q $
--| @recover t q p x
axiom pick_hidden (t: obj) (q: wff):
  $ hidden_rel $ > $ q $;
```

```proof
l1: $ rel _obj $ by pick_hidden (q := $ rel u $) [#1]
```

`@view`/`@recover` recover `t = u` from the explicit binding for `q`
and the hidden body of `hidden_rel`. The hole `_obj` is then filled
from the resulting concrete conclusion `rel u`.

A `@recover` source may itself be a part of the line that holds holes.
The target is then read off the visible parts only: with `all_elim`'s
view `$ nd g (A. x p) $ > $ nd g q $` and the premise `A. x (P x /\ Q x)`,
the line `$ nd g (P u /\ _wff) $` recovers `t = u` from `P u`, and the
hole is filled with `Q u`. A target that only a hole could fix stays
unsolved.

---

## Interaction with automatic normalization

Holey surface expressions are **not** normalized directly. The compiler
can normalize the candidate's instantiated conclusion during final
validation. Hypothesis references may also be transported by normalized
conversion when the checker can prove the expected and actual forms
equivalent. The holey assertion is then compared against the concrete
result chosen for the line.

If the visible, non-hole part of the assertion is already in the form the
user wants to write, but a hole covers a normalized position such as an
ACUI context, the compiler may fill the hole from the raw candidate and
then let the ordinary normalized conclusion check validate the filled
line. This keeps the normalized proof line user-shaped while still
requiring the final checked line to be a concrete, verifier-justified
rule application.

This avoids inventing rewrite semantics for `.hole`, and it lines up
with user intent: a hole means "fill whatever subtree belongs here
once the rule has been elaborated", not "normalize a placeholder".

## Interaction with definitions

A holey line may keep a definition folded where the rule's conclusion has
it unfolded. With `def img (f B: set) {.y: set}: set = $ sep y B (R f y) $`
and a rule concluding `t e. sep x A p`, both of these check:

```proof
l1: $ _wff -> c e. img f B $ by sep_in_imp [#1]
l2: $ c e. B -> c e. img f _set $ by sep_in_imp [#1]
```

Hole-free parts of the line are matched with definition unfolding, as on
a concrete line. When that walk fails, the line's holes are interned as
wildcards and the rule is matched against the whole line by transparent
matching: a hole matches anything, and a rule variable facing a part with
a hole in it stays unbound, so the other parts and the cited premises must
fix it. The rule's bound `x` takes `img`'s hidden `y`, which gets a fresh
variable from the `@vars` pool. The holes are then filled through the
definition: `img`'s body is matched against the instantiated conclusion,
and each argument is filled from the value its variable took. The filled
line must equal the conclusion up to unfolding.

The other direction works too: a line may write out a definition the
rule's conclusion keeps folded, as in `$ c e. sep x _set (R f x) $` for a
rule concluding `t e. img f B`. The fill matches the definition's body,
with the conclusion's arguments, against the line to name its hidden
variable (`x`), then fills from the unfolded conclusion.

An inline sub-proof whose expected goal has a hole under a definition
(`mp [sep_in_imp [#1], #1]` on `$ c e. img f _set $`) gets the same
wildcard matching when the structural solver cannot use its goal.

Hover and the **Fill in the holes** action report the line as written,
with only its holes filled: the checked conclusion may have a definition
unfolded where the line keeps it folded.

One limit: a rule variable that faces only parts with holes stays open,
even when a `@recover` could read it back from a cited premise. With
`has_preimage f X y` defined as `∃ x (x ∈ X ∧ maps f x y)`,
`$ has_preimage f _set y $ by ex_intro [l1]` fails: `ex_intro`'s `p` meets
`x ∈ _set ∧ maps f x y`, so it stays unbound, and the `@recover` that
would find `t` from `l1` needs `p`. Writing the line out in full works.

---

## Interaction with ACUI contexts

Context holes such as `_ctx` are especially convenient for
natural-deduction-style systems where the context combiner is annotated
with `@acui`. Each line can omit the context entirely:

```proof
l1: $ _ctx ==> _ctx $ by pair_cut [#1, #2]
l2: $ _ctx ==> a , b $ by discharge [#1]
```

A hole can also stand for part of a context, and the visible members need
not come in the order the rule builds the context in. When the line does
not match by position, the hole takes the members the visible ones leave
over: the fewest, under idempotence, and the unit when none are left. With
`dup (g): $ ok g $ > $ ok2 g g $` and a premise `ok (A , B)`,

```proof
l1: $ ok2 (A , _ctx) (_ctx , A) $ by dup [ok_ab []]
```

checks, with each `_ctx` standing for `B`. Order is ignored only under a
commutative combiner. Without commutativity the visible members must be the
context's first and last ones, in order, and the hole takes the run between
them. A member that holds a hole, such as `wk _ctx`, is paired with a
context member it fits (in a sequence, with the one at its place). Only
one hole may stand for whole members: two could share out the leftover
members in any way, so such a context is filled by position only, and
when the line then fails the error names the second hole.

ACUI matching can sometimes admit more than one valid context
binding — for example, both `g = ∅` and `g = P` may satisfy
`g ⊢ P → Q` when the cited ref is `P ⊢ Q`. The compiler does not
treat that as ambiguity. Instead the matcher applies a preference
order to the *rule binder* before filling the hole:

1. prefer a subset-minimal residual context;
2. break ties by smaller canonical context size;
3. if multiple equally preferred fills remain, pick the first stable
   solver result and emit an ambiguity warning.

So `_ctx` ordinarily resolves to the discharged context the user
expects (e.g. `∅` for `imp_intro`), and an explicit user-written
binder can still override the chosen residual.

The same structural solver can run when the visible hole is not itself a
context. A whole-line `_wff` may hide a conclusion whose rule has an
omitted ACUI context binder; in that case the solver uses the rule's
hypotheses and conclusion shape to recover the minimal residual context.

This preserves the principle that holes do not introduce new ACUI
search beyond what the matcher already does for the rule itself.

---

## Interaction with `@fallback`

Holey lines respect declared fallback order. The compiler:

- tries the named rule first, with hole filling as part of "did this
  candidate fully succeed";
- on failure rolls back and tries each fallback in turn;
- accepts the first candidate whose elaboration succeeds end-to-end,
  including hole filling.

There is no separate "best candidate" search. Fallback order matters
more for holey lines than for hole-free lines, which is the right
semantics for ordered rule families such as

```text
$ Δ , q ⊢ p $ > $ Δ ⊢ q → p $
$ Δ ⊢ p $     > $ Δ ⊢ q → p $
```

where the first rule should always win when it applies and the second
should fill the holes only when the first cannot.

---

## Interaction with `@fresh` and hidden witnesses

A hole is not an existential theorem variable. The compiler does **not**
allocate a fresh theorem-local dummy merely because a hole is present.
When holey matching has produced enough information to instantiate a
candidate, hidden-witness finalization uses the same dependency-aware
`@vars`-pool path used by ordinary advanced inference.

For a holey line, freshness is computed from the visible surface
assertion, the cited refs, explicit bindings, and any concrete data
collected during matching. The holes themselves do not contribute dummy
variables or dependencies.

If a hidden witness escape genuinely needs a theorem-local variable,
that allocation goes through the same `@vars`-pool path used by
`@fresh` and view escape. Holes never silently turn into fresh vars.

---

## Editor support

The language server reports what each hole was filled with on hover,
whether the pre-pass solved it or its line filled it, and each occurrence
of a named unknown with the value it stands for. A name the pre-pass only
partly solved shows its forced shape as a "partly inferred expression",
with the parts still open printed as their own names or, when anonymous,
as their sort's hole token (`_` for a sort without one); a name the check
has not fixed says so. A named unknown is a name of its proof to the
editor: highlighting one marks its occurrences in that proof, and renaming
it renames them all, provided the new name has the same prefix and is not
another unknown of the proof. On
a line with anonymous holes it also offers a **Fill in the holes** code
action, which writes the line's checked conclusion over the assertion, each
hole as a hover shows it. A named unknown keeps its name, as another line may
name it and have its value from this one; the action below writes names. It
reprints the whole assertion rather than splicing each filling, so the
printer adds whatever parentheses the surrounding notation needs. The
action is not offered when the conclusion mentions a variable with no
source name, such as an anonymous dummy, since no text would parse back
to it. Both come from `HoleInferenceSink`, which the check memo records
and replays with the block.

Anywhere in a proof that names an unknown, the **Fill in available
unknowns** action writes every name the proof has fixed as its value,
wherever the proof names it, in one edit: each assertion and explicit
binding that names one is reprinted with the fixed names written in and
the open ones kept, so `?Γh , ?φp ⊢ ⊥` becomes `?Γh , ¬ P x ⊢ ⊥` once
another line fixes `?φp`. A name the pre-pass only shaped is written as
its shape: when `and_r [l1]` proves `q`, `l1: $ ?f $` becomes
`l1: $ ?f1 ∧ q $`. An open part that stands for another name is written as
that name, any other as a new one, the unknown's own with a number, the same
wherever the part occurs (`PartNames`). The name is left as written when an
open part's sort has no `@unknown` prefix. The values are the ones the walk
wrote into the lines it checked (`writeBoundUnknowns`), less the units of their `@acui` bags where
the unit laws remove them (`AcuiBag.withoutUnits`): `ax`'s `g , a` with `g`
left to the empty context `_` fixes a name as `_ , p`, written and shown
as `p`, the same context up to those laws. So the proof checks the same
after the edit. Hovers on holes and named unknowns show values the same
way, and the **Apply** action writes them so into an open goal. The check behind it is the action's own, run with
`HoleInferenceSink.fixed_unknowns`; the check memo does not record it.

The **Apply** actions on an inline `?` are those of a line that states its
goal, with a hole for each part the position leaves open: in
`l1: $ b $ by and_r [?]` the goal is `_wff ∧ b`. Each is checked in the line
first, and left out when the line would fail with it, such as a rule that
leaves the open part to nothing that could determine it. That check stops at a
goal still open in part, so beside another such `?` an offer may be one the
rest of the line refuses.

On an open goal (`by ?`), the **Apply** action writes the goal with the
names earlier lines bound already written as their values. A rule variable
that stands where the goal has a part with a hole takes that part, names
included, so `l1: $ ?c /\ q $ by ?` becomes `andi [l1_1, l1_2]` with
`l1_1: $ ?c $ by ?`. A rule whose conclusion must fill the goal's holes
instead is offered as it would check on that line: `l1: $ p ∧ q ⊢ ?p ∧ q $`
gets `ax` (`G , p ⊢ p`), and the walk then reads `?p` as `p`. Such a rule
still takes a part with a hole for the variable standing there, and leaves
only the bare holes to fill: on `?Γ ⊢ ¬ ?a`, `ax`'s `a` is `¬ ?a` and `?Γ`
is filled with `G , ¬ ?a`. Inside a context the walk takes nothing by
position, since members line up only modulo order. Any other
variable the goal leaves open, in a sort
with an `@unknown` prefix, becomes a new name: the prefix and the rule's
name for the variable (`?a`), numbered (`?a1`, …) when a statement or
binding of the proof uses that name already. The premises that mention it share it, and a context premise
keeps the context's other members (`p ∨ q , ?p ⊢ r`, where a hole token
would stand for the whole context). A variable that is a member of an
idempotent bag in the conclusion, beside a member that is not empty, is
named too, whatever the probe bound it to, unless a premise the `?` cites
or another part of the conclusion mentions it: it may take its siblings'
members as well as the rest of the goal's, so the goal does not fix it
(`openShares`). A bound variable neither the goal nor a premise the `?`
cites fixes is named as well: on `∃ x ¬ P x , ∀ x P x ⊢ ⊥`, `ex_elim`'s
major premise is `?Γg ⊢ ∃ ?x ?φp`, and closing it with `ax` fixes `?x` as
`x` and `?φp` as `¬ P x`. The `@vars` pool names a `@recover` hole only
once something fixes the pattern it is read from, so it names none here.
A rule with a `@view` is offered when the view's conclusion meets the
goal, even where the rule's own conclusion waits on its premises:
`all_elim`'s `[x := t] p` gives `?Γ ⊢ ∀ ?x ?φp` on any goal, and the line
check reads `t` off the goal once a fact states the premise. The parts
of the rule's conclusion its variables fix are still compared with the
goal. With no fact cited, a view conclusion whose context is made of
shares that nothing else fixes (`g , h ⊢ c`, where `g` and `h` are
unbound and appear nowhere else in it) leaves the split open when a unit
law lets any context split: it meets any context, one member or a bare
context variable as well, and the shares stay unbound, except on the
empty context, which splits only one way. Apply names them (`?Γg`, `?Γh`), whether the context
is a set or a multiset, and an inline step under such a rule gets no
context from it. Without an `@unknown` prefix for the variable's sort, a rule
whose premise would need a hole where a term takes a bound variable
(`∃ _obj ?p`) is not offered: no hole token can stand there. The edit ends with the cursor on the
first `?` it added: a command (`aufbau.showOpenGoal`) that the server runs
as `window/showDocument` for clients that support it, and that the web
editors run themselves.

Hosts without a language server read the names from the wasm compile
result instead. Its `unknowns` field lists, for each theorem the compile or
its failure analysis checked, every name the proof fixes at least in part:
`{theorem, name, value, partial}`, sorted by name, with `value` printed as
an open goal's report prints it and `partial` set when it is only the
forced shape. A name the proof equates with an earlier open name has that
name as its shape (`{name: "?b", value: "?a", partial: true}`); a name the
proof does not fix at all is left out. A value is listed with its
substitutions carried out, so `?f` solved as `[x := ?t] P x` is listed as
`P ?t`. It comes
from `UnknownValueSink`, which keeps the check memo off.

---

## What never sees a hole

The trust boundary holds:

- checked lines are concrete; a holey line or hint enters the theorem DAG
  only as a match target, with a meta line hole (no dependency slot) per
  hole;
- `checked_ir.zig` and `compiler/emit.zig` reject any leftover
  surface placeholder, so a bug that lets a hole survive surfaces as a
  loud frontend error rather than as suspect MMB output;
- the trusted MMB verifier and MM0/MMB cross-checker are unchanged.

Holes are an elaboration aid that disappears at the boundary between
checked IR and proof emission.

---

## Limits and non-goals

This is the v1 surface. The following are deliberately out of scope:

- holes in `.mm0` source;
- a generic untyped `_`;
- anonymous holes in bound-variable positions;
- proof search during elaboration beyond existing inference, view,
  normalization, and fallback machinery (`auto?` searches, but only
  when asked, and its suggestion then elaborates like any other line);
- theorem-local dummy creation triggered by a hole.

These restrictions keep holes a local, line-scoped elaboration step
that fits the existing frontend without changing trusted proof
emission.
