# Rewrite System and Annotation Syntax

The compiler includes a proof-producing rewrite system that automates
normalization of expressions during theorem application. It is entirely a
frontend concern: the verifier and the MMB binary format are unchanged.
Every rewrite step the system takes is compiled down to ordinary theorem
applications that the verifier checks in the usual way.

## Mental model

### Axiom instantiation

Every proof line in the Aufbau script applies a named rule — an axiom,
a previously proved public theorem, or an earlier local lemma — to
produce a new assertion. Before the rewrite system enters the picture,
the compiler first determines the *concrete arguments* to that rule
application: which expressions to substitute for each binder declared
by the rule.

Several mechanisms can supply these arguments, and they compose:

1. **Explicit bindings.** The proof line names arguments directly:
   `(x := $ x $, t := $ S zer $, p := $ x = zer $)`. These take precedence
   over everything else.

2. **Unification replay.** If some arguments are omitted, the compiler
   replays the rule's unify stream against the expression the user wrote and
   the expressions they cited as references. This is the standard MM0
   unification mechanism: the compiler walks the rule's conclusion and
   hypotheses in parallel with the user's line and refs, solving for any
   unspecified binders. This path is exact: it does not open defs or do
   rewrite / canonicalization search.

3. **Transparent fallback.** If exact replay fails without producing a hard
   diagnostic, the compiler may retry the same local matching problem through
   transparent definitions, seeded by the partial replay result.

4. **`@view` matching.** A `@view` annotation provides an alternative surface
   shape for the same rule. The compiler matches this alternate shape against
   the user's line and refs in a def-aware rule-match session, then maps the
   solved binders back to the underlying rule's argument list. `@recover` and
   `@abstract` run on that resolved view state and can derive additional
   binders from it. See `docs/view_recover.md` for the details.

5. **`@fresh` annotations.** For omitted bound binders that serve only as
   fresh local variables (no inference can solve them), `@fresh` tells the
   compiler to choose a theorem-local variable from the binder sort's `@vars`
   pool rather than requiring the user to name one.

Once all arguments are known, the compiler *instantiates* the rule: it
substitutes the concrete expressions for each binder throughout the rule's
conclusion and hypotheses, producing fully concrete expressions. If raw and
transparent comparison do not already match the user's proof line, the
instantiated conclusion and hypotheses can be reconciled by normalization.

If the application still fails, the compiler may retry with a fallback
rule. A rule annotated with `@fallback other_rule` says: "if applying
this rule to a proof line fails, try the same proof line again using
`other_rule`." This retry happens after ordinary binding inference and
line checking have been attempted for the original rule.

### How normalization fits in

An instantiated conclusion may be in a "raw" form that differs from what the
user wrote. After exact and transparent comparison fail, the compiler can
normalize both the raw instantiated conclusion and the user's assertion using
the registered rewrite and congruence rules. The two *normalized* forms must
match. The compiler then emits the full chain of proof steps — the raw rule
application, every intermediate rewrite and congruence step, and a final
transport step — so the verifier can confirm the whole thing.

To make this concrete, consider `ax_inst`:
```
axiom ax_inst {x: nat} (t: nat) (p: wff x):
  $ A. x p $ > $ sb_f t x p $;
```

The shape of this rule is: given a proof of `A. x p`, produce `sb_f t x p`
— a raw substitution term with `p` not yet reduced.

Now suppose you write:
```
l1: $ S zer = zer $ by ax_inst (x := $ x $, t := $ S zer $, p := $ x = zer $) [#1]
```

Three distinct expressions are in play:

| Stage | Expression |
|-------|------------|
| **Instantiated conclusion (before normalization)** | `sb_f (S zer) x (x = zer)` |
| **User assertion (before normalization)** | `S zer = zer` |
| **Both sides after normalization** | `S zer = zer` |

The normalizer reduces `sb_f (S zer) x (x = zer)` by applying `sb_f_eq`,
`sb_t_var`, and `sb_t_zer` with their associated congruence rules, arriving
at `S zer = zer`. The user's assertion `S zer = zer` is already in normal
form. The two normalized forms agree, so the line is accepted.

## Overview of the annotation vocabulary

| Annotation  | Attaches to       | Purpose |
|-------------|-------------------|---------|
| `@relation` | MM0 assertion / lemma | Declares a relation bundle |
| `@rewrite`  | MM0 assertion / lemma | Registers an oriented rewrite |
| `@conversion` | MM0 assertion / lemma / def | Enrolls a rewrite (or a def's equation) for `conversion?` search |
| `@compute`  | MM0 assertion / lemma | Enrolls a rewrite for `conversion?`'s directed fold |
| `@congr`    | MM0 assertion / lemma | Registers a congruence rule |
| `@acui`     | `term`            | Enables ACUI-style normalization |
| `@conversion hypothesis` / `weaken` | MM0 assertion / lemma | Marks the rules giving a context's facts to `conversion?` |
| `@fallback` | MM0 assertion / lemma | Retries through another rule |
| `@alpha`    | MM0 assertion / lemma | Registers an alpha-renaming rule |

Here "MM0 assertion" means an MM0 `axiom` or `theorem`. A `.auf`
`lemma` accepts these annotations when the `--|` line is placed
immediately before the lemma block. Local lemma metadata is registered
only after the lemma has been proved and added to the rule environment.
It is available only to later proof lines and later proof blocks.

Transparent def unfolding at theorem-application boundaries is covered
in `docs/transparent_defs.md`. `@view`, `@recover`, and `@abstract` are
covered in `docs/view_recover.md`. `@fresh` and `@freshen` are covered in
`docs/fresh_binders.md`.

---

## `@alpha`

### Purpose

`@alpha` registers a theorem as an alpha-renaming lemma that the frontend
may use when a rule application fails a binder dependency check. The
trusted verifier does not gain any new primitive here: the compiler is
just allowed to reuse an ordinary proved relation such as
`∀ x p ↔ ∀ y ([x/y] p)` or `∃ x p ↔ ∃ y ([x/y] p)` as a targeted rewrite.

This is used together with `@freshen`. A `@freshen g x` annotation says
that if a concrete binding for regular argument `g` depends on bound
binder `x`, the compiler may try to alpha-rename `g` to a fresh binder.
`@alpha` supplies the relation proof that justifies that rewrite.

### Syntax

```
--| @alpha <old-binder> <new-binder>
```

Example:

```
--| @alpha x y
axiom all_alpha {x y: obj} (p: wff x):
  $ ∀ x p ↔ ∀ y ([x/y] p) $;
```

The same annotation may be placed before a local `lemma` block in an
`.auf` file when the alpha rule is proof-local.

### Requirements

The annotated rule must satisfy these frontend checks:

- both named arguments exist
- both are bound binders
- both have the same sort
- the rule has no hypotheses
- the conclusion is `rel(lhs, rhs)` with `rel` the registered `@relation`
  term of the operand sort, as for `@rewrite`
- the left-hand side has a visible head term, so the compiler can index
  the rule as a rewrite candidate for that constructor

The rule must also be sound, which the compiler does not check: no other
argument may depend on the new binder. Declare the body as `(p: wff x)`,
not `(p: wff x y)`. With the second, `p` may mention `y` freely, and
renaming `x` to `y` captures it: `all_alpha` would prove
`P y → ∀ y (P y)`.

### Operational model

When the freshening helper inspects a concrete expression, it only looks
at `@alpha` rules whose left-hand side head matches the expression's head
constructor. It then instantiates the annotated old binder with the
blocked binder and the annotated new binder with the chosen fresh binder.
If the left-hand side matches, the compiler emits an ordinary theorem
application of the alpha lemma, then uses the existing congruence and
transport pipeline to lift that local rewrite through the surrounding
formula.

This search is intentionally narrow:

- no broad rewrite search
- no backtracking over many alpha rules in v1
- no new trusted alpha primitive

---

## `@relation`

### Purpose

Before the normalizer can emit any proof steps, it needs to know which
equivalence relation governs each sort — which axioms are reflexivity,
transitivity, symmetry, and (optionally) a modus-ponens-style transport rule.
`@relation` supplies that information.

### Syntax
```
--| @relation <sort> <rel_term> <refl> <trans> <symm> <transport>
```

The annotation line may appear before an MM0 assertion or before a local
`.auf` lemma. The named relation rules may be declared before or after it;
a name that no statement declares is an error at the annotation, reported
once every statement is in.

| Field | Meaning |
|-------|---------|
| `sort` | The sort this relation operates on |
| `rel_term` | The binary relation term (e.g. `bi` for biconditional) |
| `refl` | Reflexivity: `(a): rel(a, a)` |
| `trans` | Transitivity: `(a b c): rel(a, b) > rel(b, c) > rel(a, c)` |
| `symm` | Symmetry: `(a b): rel(a, b) > rel(b, a)` |
| `transport` | Modus ponens: `(a b): rel(a, b) > a > b`, or `_` if not applicable |

The normalizer instantiates these rules positionally, so each must have
exactly the shape in the table: its binders in that order, all regular
binders of `sort`, and those hypotheses and that conclusion. A rule is
checked once both it and the annotation exist, and a mismatch is an error
on whichever of the two comes second.

### Provable sorts, non-provable sorts, and why transport matters

**For a provable sort** (like `wff`), normalization ultimately needs to
deliver a *proof* of the user's assertion, not merely a proof that the raw
conclusion is equivalent to it. After normalization the compiler holds two
things: a proof of the raw conclusion (from the rule application) and a proof
of `rel(raw, normalized)` (from the normalization chain). Transport is the
axiom that combines these — `rel(a, b) > a > b` — to produce a proof of the
normalized form. Without transport there would be no way to cross from "I
know `raw` and I know `raw <-> normalized`" to "I have proved `normalized`".

**For a non-provable sort** (like `nat`), the situation is different in a
fundamental way. There is no notion of "a proof of a nat". The relation
`nat_eq(a, b)` lives in `wff`, not in `nat`, so you cannot write an axiom of
the form `nat_eq(a, b) > a > b` — the `a` and `b` are terms, not
propositions. But this is fine: nat-level normalization is never the *final*
step in a proof. It always feeds upward into a congruence rule that lifts the
nat-level equivalence into a `wff`-level proof. For example, `eq_congr` takes
two `nat_eq` proofs and produces a `bi`-level proof about `wff`. The `wff`
relation has transport, so the chain can be completed at the `wff` level.
Write `_` as the transport sentinel for any sort where this pattern applies.

**Example — provable sort with transport:**
```
term bi (a b: wff): wff;
--| @relation wff bi biid bitr bisym mpbi

axiom biid (a: wff): $ a <-> a $;
axiom bitr (a b c: wff): $ a <-> b $ > $ b <-> c $ > $ a <-> c $;
axiom bisym (a b: wff): $ a <-> b $ > $ b <-> a $;
axiom mpbi (a b: wff): $ a <-> b $ > $ a $ > $ b $;
```

**Example — non-provable sort without transport:**
```
term nat_eq (a b: nat): wff;
--| @relation nat nat_eq nat_eq_refl nat_eq_trans nat_eq_sym _
```

`nat_eq` produces a `wff`, not a `nat`, so no transport axiom exists or is
needed. Nat-level equivalences are always consumed by a congruence step that
lifts them into the `wff` level, where `mpbi` can close the proof.

A provable sort declared with `_` gets no conversions of its facts: a line
whose statement differs from what its rule derives only by the sort's laws
fails with `MissingTransport`, naming the sort.

A relation may also be stated under a context, as `G ⊢ a = b`. See
*Relations in a frame* below; such a relation serves `conversion?` only.

### A relation that is a definition

A theory may define the relation of one sort through that of another:
two sets are equal when the classes they name are.

```
term cv (a: set): class;
def seq (a b: set): wff = $ cv a = cv b $;
--| @relation set seq seq_refl seq_trans seq_sym _
```

`seq a b` and `cv a = cv b` are then one statement, and the line check
accepts either where the other is asked for. `conversion?` reads the
relation the same way:

- A line stating `cv a = cv b` makes `a` and `b` equal, and is cited
  where `seq a b` is wanted.
- A line stating `seq a b` is cited where `cv a = cv b` is wanted, so
  `cv` needs no `@congr` rule.
- When several lines together make `cv a` and `cv b` equal, the proof
  writes the line that states it and cites that.

```
h1: $ cv a = C $
h2: $ cv b = C $
h3: $ a ∈ A $
l1: $ b ∈ A $ by conversion?
```

```
l1_1: $ C = cv b $ by ceq_sym [h2]
l1_2: $ cv a = cv b $ by ceq_trans [h1, l1_1]
l1_3: $ a ∈ A ↔ b ∈ A $ by el_congr [l1_2, ceq_refl []]
l1: $ b ∈ A $ by mpbi [l1_3, h3]
```

No annotation asks for this. The definition must have the shape
`rel(f a, f b)`: `rel` the relation of the sort of `f a`, `f` one term of
one argument, and `a`, `b` the definition's two arguments in that order.
A relation defined any other way is used as it is declared and no
further.

---

## `@rewrite`

### Purpose

`@rewrite` marks an axiom as an oriented rewrite rule. The axiom's conclusion
must have the form `rel(lhs, rhs)` where `rel` is a relation previously
declared with `@relation`, and the axiom must have no hypotheses; both are
checked when the annotation is processed. The normalizer interprets this as "whenever you
see an expression matching `lhs`, replace it with `rhs`."

### Syntax
```
--| @rewrite
axiom sb_im (a b c: wff): $ sb a (b -> c) <-> (sb a b -> sb a c) $;
```

### How the normalizer applies rewrite rules

Rules are indexed by the *head term* of the LHS — that is, the outermost
function symbol of the left-hand side. When the normalizer encounters an
expression, it looks up all rules whose head term matches the top-level
constructor of that expression and tries them in declaration order. The first
rule whose LHS pattern unifies with the expression fires. After a rule fires,
the normalizer recursively normalizes the resulting RHS and then re-checks
the same expression for more applicable rules from the beginning. This
continues until no rules apply (fixed-point normalization).

This lookup is driven by the **visible** head of the current expression. The
normalizer does not generally unfold defs first in order to expose more rewrite
redexes. Transparent def comparison is a separate mechanism.

There is no backtracking: if the first matching rule leads to a form that
doesn't match the user's assertion, the compiler does not retry with a
different rule. See *Rule Selection and Ordering* for guidance on rule
ordering when rules overlap.

### Multi-sort example

Rewrite rules are not restricted to a single sort. A single `.mm0` file can
have rules for both wff-level and nat-level relations:
```
-- wff-level rule: sb_f distributes over equality (uses bi)
--| @rewrite
axiom sb_f_eq {x: nat} (t: nat) (a b: nat x):
  $ sb_f t x (a = b) <-> (sb_t t x a = sb_t t x b) $;

-- nat-level rule: sb_t distributes through successor (uses nat_eq)
--| @rewrite
axiom sb_t_suc {x: nat} (t: nat) (a: nat x):
  $ nat_eq (sb_t t x (S a)) (S (sb_t t x a)) $;
```

The normalizer selects the correct relation for each subexpression based on
its sort, so wff-level and nat-level rules interoperate transparently.

An important limitation is that this still works on visible syntax. If a
rewrite would become available only after exposing a def, ordinary
normalization will not discover it automatically.

---

## `@conversion`

### Purpose

Enrolls a theorem as an *equality-saturation* rewrite for the `conversion?`
search placeholder (see `docs/proof_search.md`). Where `@rewrite` feeds the
normalizer — a directed, terminating reduction toward a normal form —
`@conversion` feeds an egraph, which explores rewrites in every direction at
once and never commits to an orientation. Rules that cannot be oriented
(commutativity, distributivity both ways) are natural `@conversion` rules
and would loop the normalizer.

The two systems never interact: annotating a theorem `@conversion` changes
nothing about compilation or the other searches, and a theorem may carry
both `@rewrite` and `@conversion`.

### Syntax

```
--| @conversion ltr|rtl|both
axiom an_comm (a b: wff): $ (a /\ b) <-> (b /\ a) $;
```

The direction token is required. Since the relation is symmetric, direction
does not change what is provable — it controls which side is *matched* and
which side is *instantiated* during saturation, i.e. which new terms the
egraph is allowed to build. Enroll `x <-> (x /\ x)` as `rtl` and the egraph
only ever contracts; enroll it `both` and it floods.

Two *role* tokens join the direction tokens:

```
--| @conversion comm
axiom an_comm (a b: wff): $ (a /\ b) <-> (b /\ a) $;
--| @conversion assoc
axiom an_assoc (a b c: wff): $ ((a /\ b) /\ c) <-> (a /\ (b /\ c)) $;
```

A role annotation certifies the operator's algebraic law instead of picking
a match direction, and its conclusion must be *exactly* that law:
`rel(t(a, b), t(b, a))` for `comm`, `rel(t(t(a,b), c), t(a, t(b,c)))` (in
either orientation) for `assoc` — distinct bare binders, no bound binders,
no hypotheses. Each operator may carry at most one certificate per law, but
any number of operators may be certified (unlike `@acui`, which names one
structural combiner per sort).

An operator certified **both** `assoc` and `comm` (and covered by a
`@congr` rule) is *absorbed*: `conversion?` interns its applications as
flattened, sorted multisets, so every reassociation and permutation of the
same operands IS one e-graph node and the two laws cost zero saturation
work. The certificates are cited by the emitted proof chains wherever a
canonical form meets a written one (the goal, the reference, a rule
instance's own shape). This is what keeps large conjunctions tractable:
the tree representation's AC closure grows as `3^n` e-nodes and starts
losing forced negatives around seven atoms, where the absorbed
representation stays linear. An operator with only one of
the two certificates (or without `@congr` coverage) enrolls for ordinary
`both`-ways saturation, unchanged — note this enables *both* orientations
even if the law was previously annotated with a single direction token;
`conversion?` failure reports call out such partially-certified operators.

A registered `@relation` term itself cannot take a role certificate (a
hard error): local equations cite `rel(lhs, rhs)` applications directly,
and an absorbed relation would intern them as multisets instead.

A third role token, `alpha`, enrolls an alpha-renaming lemma:

```
--| @conversion alpha
axiom all_alpha {x y: nat} (p: wff x): $ (all x p) <-> (all y (sb x y p)) $;
```

The fresh binder `y` appears only on the right, so the lemma cannot
enroll as an ordinary rule (the match side must bind every binder the
target uses). Instead a pairing scheduler compares same-head binder
instances already in the egraph and, when one denotes the other under a
lexical renaming of bound atoms, fires the lemma with `y` instantiated to
the partner's atom — a literal theorem instance; the enrolled
substitution rules and gated congruence close the remaining gap. Nothing
is ever invented: `y` always comes from an existing instance, so alpha
enrollment cannot flood the graph the way blind saturation of a fresh
binder would. The capture side condition is the lemma's own dependency
restriction (`p` independent of `y`), enforced by the usual dep gate.
Requirements: both conclusion sides apply one head, with exactly one
argument position — a bound argument position of that head — holding two
different bound binders of the same sort, and the right-hand binder
absent from the left side.

Nested renames close outside-in. A pair differing at several binder
depths (`∀x ∀y (R x y)` against `∀z ∀w (R z w)`) fires only the
outermost lemma instance; once a binder-commutation rule
(`[x/a](∀y p) ↔ ∀y ([x/a] p)`, enrolled `@conversion ltr` like any other
substitution rule) pushes the image through the inner binder, a later
pass discovers the materialized inner pair as an ordinary one-level
candidate. Shadowing is lexical: an atom rebound inside its own scope
refers to the inner binder, and the comparator tracks that explicitly.
Alpha closure is only as complete as the enrolled substitution
calculus — without commutation for a nestable binder head the image
stalls at the inner binder and the pair simply never merges; with no
`sb`-erasure rule for vacuous images, likewise. The scheduler's firing
filter is exact in the common case; when a pass actually resolves a
comparison approximately (cyclic classes, multiset alignment under an AC
head, renaming environments nested past the depth cap, or a budget cap),
a saturated miss is reported as `budget_exhausted` rather than a forced
negative.

### Requirements

Checked at annotation time:

- The conclusion has the shape `rel(lhs, rhs)` where `rel` is a
  registered `@relation` term for its operand sort (extraction needs the
  bundle's `refl`/`trans`/`symm`/transport vocabulary). It may stand in
  that relation's frame; every hypothesis then stands in the same frame at
  the same parameter variables (see *Relations in a frame*).
- For each enrolled orientation, the matched side must be a term
  application and must bind every binder the instantiated side uses (an
  egraph rule cannot invent fresh variables) and every binder a
  hypothesis uses (a premise is checked by lookup once the match is in
  hand, never searched for — see *Conditional rules* below).
- A role certificate (`assoc`/`comm`/`alpha`) has no hypotheses: it
  describes term representation, which cannot carry a side condition.

### Conditional rules

A direction-annotated theorem may have hypotheses. They enroll as
*premises*, and a match fires only once every premise is already
established in the egraph — the egglog discipline, so saturation stays a
fixpoint computation rather than a proof search, and a saturated miss is
still a forced negative. Two premise kinds:

- An **equational premise** — `rel(s, t)` for the operand sort's
  registered `@relation` — is discharged when `s` and `t` share an
  e-class. Its proof is the extracted conversion chain between them (a
  `refl` when they already coincide).
- Any other **fact premise** is discharged when its e-class is *proven*:
  every hypothesis and earlier proof line seeds its own class as proven,
  and congruence spreads the property, so under `h1: a ≠ 0` and
  `h2: a = b` the premise `b ≠ 0` counts as proven the moment `@congr` on
  `≠` merges it with `a ≠ 0`. The lowering carries the fact across the
  class exactly as `conversion?` closes any provable-sort goal from the
  pool — lift the conversion through `@congr`, then transport with the
  sort's `mpbi`-style rule — and cites the entry directly when the
  instance is the hypothesis verbatim.

A match whose premises do not all hold is *deferred*, not consumed: it is
re-checked on later iterations as more unions land, so a premise that
becomes provable only after another rule fires still licenses the
rewrite. Premise instances are added to the egraph (they count against
the node cap), because class-level discharge needs the instance node to
exist for congruence to reach it.

Consequences worth knowing:

- The real gate is `@congr` coverage. Without a `@congr` rule for the
  premise's head, `P a` and `P b` never merge and the premise discharges
  only against a syntactically identical pool entry.
- A sort whose bundle declares `_` for transport discharges fact
  premises by exact node only — there is no way to carry a fact across
  the class.
- A premise is explained with edges recorded *before* the rule fired, so
  a rule never discharges its premise through its own conclusion.
- A conditional step lowers as its own line group (premise lines, then
  the rule line citing them).
- A binder occurring only in a hypothesis (`a * b = e ⊢ inv a = b`) is
  rejected at enrollment: after the match the premise would not be
  ground, and discharging it would be a join. Such rules remain usable by
  `auto?`/`exact?`, whose backward unification handles them natively.

For example, with `--| @conversion ltr` on `div_self (x: nat): $ x ≠ 0 $
> $ x / x = 1 $` and hypotheses `h1: a ≠ 0`, `h2: a = b`, the goal
`b / b = 1` lowers to

```
goal_1: $ a ≠ 0 ↔ b ≠ 0 $ by ne_congr [#2, eq_refl []]
goal_2: $ b ≠ 0 $ by mpbi [goal_1, #1]
goal_3: $ b / b = 1 $ by div_self [goal_2]
...
```

`conversion?` proofs also lean on `@congr`: congruence closure inside the
egraph is *gated* on the rewritten positions' head terms having `@congr`
rules, because those rules are exactly the proof steps the extracted chain
emits. A sort or connective without `@congr` coverage simply contributes no
congruence merges — the search stays sound but finds fewer conversions.
When a conversion is found but its chain rewrites under an operator with
no `@congr` rule, the failure report names that operator; the fix is to
annotate a congruence theorem for it (which may first require a
`@relation` on an argument's sort, so the unchanged slots can discharge
by that relation's `refl`). When the chain needs a lift that a `@congr`
rule's dependencies forbid, the report names the rule and the binder it
keeps apart from the variable (see the `@congr` section below).

One rewrite source needs no annotation at all: a hypothesis or earlier
proof line whose formula is `rel(lhs, rhs)` for a registered `@relation`
is already a proof that its sides convert, and `conversion?` uses every
such **local equation** as a ground rewrite automatically, citing the
reference directly in the emitted chain. `@conversion` enrolls *schemas*
(theorems matched against every subterm); local equations contribute only
the one ground fact they state.

### Variable dependencies

`@conversion` rules may have bound binders and dependency-restricted term
binders — the classical rules of passage enroll directly:

```
--| @conversion both
axiom pass_al_or {x: var} (a: form) (b: form x):
  $ iff (al x (or a b)) (or a (al x b)) $;
```

The side condition (`a` must not mention `x`) is enforced *inside the
egraph*: a match is admitted only when the verifier's disjointness
conditions have a satisfiable instantiation — bound binders map to
pairwise-distinct variables, and each restricted binder's e-class can
denote at least one term avoiding the bound variable. Proof extraction
then cites exactly such a representative. A local equation can discharge
the side condition: with `h1: $ iff (Pr x) p $` in scope, `al x (Pr x)`
*can* be pulled out of the quantifier as `p`. Matches with no admissible
instantiation are simply refused (and the failure report says so), so
`conversion?` never emits a chain the checker rejects on dependencies —
and never claims an unsound instance like `Pr x ⊢ al x (Pr x)` from a
vacuous-quantifier rule.

### Definitions

A `def` can enroll its own equation `rel(definiens, head args)` with an
*orientation* token:

```
--| @conversion fold
def le {.k: nat} (a b: nat): wff = $ ∃ k (a + k = b) $;
```

`fold` e-matches the definiens shape and folds it to `head args`; `unfold`
matches applications of the head and expands them; `both` enrolls both
directions. Since unions are symmetric, orientation only controls which
new terms saturation may *build* — a fold-enrolled def still meets its
unfolded form whenever that shape already exists anywhere in the graph.
Defs are never enrolled implicitly; an unannotated def stays invisible to
`conversion?`.

For a def with **hidden dummy binders, only `fold` is legal** — `unfold`
or `both` there is an enrollment-time error. Unfolding such a def would
have to invent a fresh dummy witness at every match, and under the MM0
variable model two inventions can never be identified afterwards. The
fold direction instead *binds* the dummy to a variable already written in
the matched term, and admits the match only when that variable can avoid
every arg instantiation (the same dependency gate as rules of passage;
a captured witness like `ex u (eq u u)` for `someeq u` is refused as a
deferred miss).

A def step has no line in an emitted chain. The line check reads a term
through its definition, so the line that spans the step — a `trans`
joining what comes before to what comes after, a congruence above it,
or the goal itself — is accepted with the folded form on one side and
the unfolded form on the other, as in a hand-written proof. From
`h1: a + a = b` and `h2: b = c`, the goal `dbl a = c` is
`trans [h1, h2]`. The matched dummy witness is the variable the unfolded
form names. Where the definiens is an application of a head declared
`@conversion assoc` or `comm`, the step still writes a `refl` line
stating `rel(definiens-instance, head-instance)`. Requirements mirror the
theorem checks: a registered `@relation` for the def's return sort, an
application-shaped definiens for `fold` (a bare-binder body would match
everything), and definiens coverage of every arg for `fold` (folding
`def fst (a b) = a`-style projections would have to invent `b`).

## `@compute`

### Purpose

`@compute` enrolls a hypothesis-free theorem concluding `rel(lhs, rhs)`
as a **computational** rule for `conversion?`. Where `@conversion` rules
saturate — every match fires, in every direction the annotation allows,
against every regrouping of an AC bag — a `@compute` rule is excluded
from general saturation and applied only by a directed fold scheduler
that runs *inside* the same egraph.

Undirected saturation is the wrong engine for computation. A digit
addition table with carry rules

```
--| @compute ltr
axiom addc_F_1 (a b: bv):
  $ (a :x hF) + (b :x h1) = ((a + b) + (hZ :x h1)) :x h0 $;
```

is a terminating, confluent rewrite system: directed rewriting adds two
k-digit numerals in O(k) steps. Saturating the same rules explores
every application order and every sub-multiset regrouping — a closure
exponentially larger than the computation — and grinds to a
budget-limited fixpoint. The fold instead:

- reduces each e-node's redex **once**: the first fresh match in rule
  declaration order, with the cascade continuing through the nodes each
  fold mints — alternative regroupings of an already-reduced shape
  never fire;
- runs to fixpoint before each saturation iteration, under its own
  round budget (cascade depth) and the shared enumeration step pool.

There is no groundness restriction. `conversion?` matches — it never
instantiates anything in the goal — so a theorem variable of the
enclosing theorem is an inert constant to the fold, and `hZ + x`
reduces by the zero law exactly like `hZ + h7` does. What the fold
gives up relative to saturation is not symbolic reasoning but
*alternative reduction orders*.

Fold steps are ordinary rule unions with ordinary justifications, so
emitted proof chains cite the `@compute` theorems exactly like
`@conversion` rules — no new proof machinery, and the verifier sees
nothing new.

When the theory also enrolls rules with `@rewrite`, the emitted chain
is stated in **reduced form**. A step the `@rewrite` registry redoes by
itself (a substitution pushed one level down) gets no line, and every
other line states its two sides with the pending rewrites carried out:
a `beta` line states the substituted term, the way a hand-written proof
cites `beta` with the reduced conclusion. Each line is checked as it is
written, and one the checker does not accept in reduced form keeps more
of the chain's own terms: a congruence through a substitution, whose
bound variable the checker reads off the stated head, shows the
substitution. A chain grounded by a reduced-side reference (the usual
`refl` line — unnecessary when the goal is itself the equation, whose own
sides then anchor the chain; see `docs/proof_search.md`) is lowered in
the reducing direction and flipped with one `symm` at the end. Steps
the `@rewrite` registry cannot redo (the fold steps themselves,
`@conversion` citations, pool equations) each keep a line.

Five measures keep the emitted chain near the proof a person would
write. Extraction routes through the recorded equalities prefer
traversing directed rules in their reducing direction — a backward
step needs the relation's `symm`. A statement the proof already makes,
in a line before the search marker or in a line of the chain, is cited
by its label instead of being derived again. Once the
`@compute` fold reaches its fixpoint, a consumed redex whose operand
was meanwhile out-reduced re-fires on the reduced form (only when the
redex is at most half its original size — Y-combinator-style cyclic
classes never qualify), so the recorded graph keeps forward routes
through reduced members instead of forcing backward detours through
stale ones. And instead of lifting every step to the formula root and
joining there, consecutive steps compose with their own sort's
`trans` at the deepest position they share, and each composed run is
lifted through the enclosing congruences once, when the chain leaves
that subtree — two betas in the same redex cost one `eq_trans`, not
two full congruence towers. A term's congruence line is likewise
written once, when the chain leaves the term, and cites every argument
that changed: `a + c = b + d` from `a = b` and `c = d` is one line. A
term written with an `@acui` or AC operator is still lifted through one
member at a time. Finally, when the AC operator is also
declared `@acui`, rearrangement proofs are elided outright: re-treeing
seams, assoc/comm splices, and unit-law clears emit nothing, because
the line check's own normalized validation re-derives them wherever a
join or congruence spans the gap. The emitted chain then contains
essentially just the computation — on the 16-digit carry cascade this
cuts the emission from ~600 lines to ~120.

Reduced statements need the formula-level machinery the line check
uses to accept them: a `@relation` for the formula's sort with a
non-`_` transport, and a `@congr` rule lifting the equation head into
that relation (`eq_congr` producing `iff`, in the lambda fixtures). In
a theory without the wff bundle every step keeps its own line, stated
as the chain has it — longer, but they always check.

### Syntax

```
--| @compute ltr
axiom addd_3_4 (a b: bv):
  $ (a :x h3) + (b :x h4) = (a + b) :x h7 $;
```

Exactly one direction token, `ltr` or `rtl`, selecting which side is
the redex. There is no `both`: a fold is directed by definition.

### Requirements

- The conclusion must be `rel(lhs, rhs)` for a registered `@relation`
  on the operand sort.
- No hypotheses (unlike a direction-annotated `@conversion` rule, a fold
  cannot carry a side condition yet).
- The match side must be a term application binding every binder the
  target side uses (same coverage rule as `@conversion`). Bound binders
  are allowed under that rule — a fold direction may consume a binder
  (`iff (al x a) a` as `ltr`) but never mint a fresh one — and their
  dependency side conditions are enforced by the same match-admission
  gate as `@conversion` rules: an illegal instance is deferred, never
  fired.
- One enrollment per theorem: a rule is saturated *or* folded, never
  both.

### Choosing the rule set

Declaration order is the fold's redex priority: each class reduces its
first fresh match in rule order. For a computational theory this
should be confluent (any reduction order reaches the same value); the
fold then computes the normal form regardless of ordering
quirks. A non-confluent set is never unsound — the fold just commits to
one order, and a goal reachable only along another order is reported as
a miss that is explicitly NOT a forced negative. For the same reason a
saturated `conversion?` miss never claims a forced negative when any
`@compute` rule is enrolled: the fold is a strategy, not a closure.

Zero/unit laws (`hZ + a = a`) belong in the compute set — carry rules
accumulate zero atoms that the digit table alone cannot clear. Their
position in the declaration order only picks which reduction order the
fold commits to (zero laws first clear debris as it forms; last, after
the digit redexes); either ordering extracts and lowers.

## `@congr`

### Purpose

Rewrite rules reduce the head of an expression, but they cannot descend into
the arguments of a compound expression on their own. `@congr` provides the
axioms that justify rewriting *inside* a term constructor: given proofs that
each argument changed, a congruence rule combines them into a proof that the
whole application changed.

### Syntax
```
--| @congr
axiom im_congr (a b c d: wff):
  $ a <-> b $ > $ c <-> d $ > $ (a -> c) <-> (b -> d) $;
```

### Binder pairing convention

The binders of a congruence axiom follow a specific interleaved pattern that
the normalizer depends on: for each *regular* (non-bound) argument of the
term constructor, provide the *before* value and then the *after* value. Bound
arguments appear once (they cannot change). This gives the pattern
`a1, b1, a2, b2, ...` for a binary constructor with two regular arguments.

For `im_congr` above, `a` is the before-value of the first argument, `b` is
the after-value of the first argument, `c` is the before-value of the second,
and `d` is the after-value of the second.

When an argument does not change, the normalizer supplies a reflexivity proof
for it automatically; you do not need a separate congruence axiom for every
possible combination of changed and unchanged arguments.

For a binder-headed constructor, the before/after binders must declare
every dependency the constructor's argument permits (`(p q: form x)` for
`al {x: var} (p: form x)`, not `(p q: form)`). A congruence lift
instantiates them with arbitrary child terms, which may mention the bound
variable; an under-dependent binder would make every such lift violate
the rule's disjointness conditions, so the annotation is rejected at
declaration time. For the same reason, the four `@relation` bundle rules
(`refl`/`trans`/`symm`/transport) must not have bound binders.

An argument the constructor places outside its binder, such as the
replacement `a` of `sb {x: tm} (e: tm x) (a: tm)`, imposes no such
requirement, and its binders may leave the variable out
(`(a1 a2: tm)`). Doing so forbids every lift through a term whose
argument there mentions the variable, as in `[x := x + a] e`: nothing
inside such a term can be rewritten. That argument reads the variable
from outside the binder, so `a1 = a2` gives `[x := a1] e = [x := a2] e`
whether or not `a1` mentions `x`, and `(a1 a2: tm x)` is sound. Keep
the restriction only when the constructor depends on the variable's name
there.

### Cross-sort congruence

A congruence axiom for a wff-level term constructor can have nat-level
hypotheses. The normalizer resolves the appropriate relation for each argument
based on its declared sort:
```
--| @congr
axiom eq_congr (a b c d: nat):
  $ nat_eq a b $ > $ nat_eq c d $ > $ (a = c) <-> (b = d) $;

--| @congr
axiom suc_congr (a b: nat):
  $ nat_eq a b $ > $ nat_eq (S a) (S b) $;
```

Here `eq_congr` justifies rewriting inside `=` (a wff-level term) when
nat-level arguments change, and `suc_congr` justifies rewriting inside `S`
(a nat-level term) when its nat-level argument changes.

---

## `@acui`

### Purpose

Some term constructors are used to build structured "collections" — contexts,
multisets, resource environments — where the proof-relevant notion of equality
is not syntactic identity but equivalence modulo associativity, commutativity,
unit elements, and possibly idempotence. `@acui` marks such a constructor so
the normalizer can canonicalize it structurally rather than relying solely on
rewrite rules.

### Syntax
```
--| @acui <assoc> <comm-or-_> <unit> <idem-or-_>
```

The positional order is **A C U I** (Assoc, Comm, Unit, Idem).

| Field | Meaning |
|-------|---------|
| `assoc` | Axiom proving `(a ∘ b) ∘ c ~ a ∘ (b ∘ c)` |
| `comm-or-_` | Axiom proving `a ∘ b ~ b ∘ a`, or `_` if the combiner is not commutative |
| `unit` | The nullary unit term |
| `idem-or-_` | Axiom proving `a ∘ a ~ a`, or `_` if no idempotence |

**Example:**
```
term emp: ctx;
term join (g h: ctx): ctx;
--| @acui ctx_assoc ctx_comm emp ctx_idem
```

The combiner must take two arguments of its own result sort, and the unit
must be a constant of that sort declared before the annotation. The laws may
follow it, but a law no statement declares is an error at the annotation,
reported once every statement is in. Each law is
checked against the shape the normalizer cites it at, with `f` the combiner
and `rel` the `@relation` term of its sort, once the law, the annotation,
and that `@relation` all exist:

| Law | Shape |
|-----|-------|
| `assoc` | `(a b c): rel(f(f(a, b), c), f(a, f(b, c)))` |
| `comm` | `(a b): rel(f(a, b), f(b, a))` |
| `idem` | `(a): rel(f(a, a), a)` |

### What the normalizer does with an ACUI combiner

When the normalizer encounters an expression built from an ACUI combiner, it
performs the following steps:

1. **Normalize children first.** Each element is normalized using the
   appropriate rules before the structural pass begins.
2. **Flatten nested uses.** `(a ∘ b) ∘ c` and `a ∘ (b ∘ c)` are treated as
   the flat list `[a, b, c]`.
3. **Remove supported unit elements.** The normalizer drops a left unit
   only when a declared rule proves `unit ∘ a ~ a`, and drops a right unit
   only when one proves `a ∘ unit ~ a` (either side of `~` first). A unit
   law has exactly one regular argument and no hypotheses; it is found when
   it is declared, and a second one for the same side is an error. If the
   combiner is commutative, either side can be derived from the other by
   first commuting.
4. **Sort deterministically** (if commutativity is declared). Elements are
   ordered using a canonical comparison, making the normal form
   order-independent.
5. **Deduplicate** (if idempotence is declared). Equal adjacent elements in
   the sorted list are merged.
6. **Rebuild right-associated.** The canonical list is reassembled as a
   right-associated binary tree: `a ∘ (b ∘ (c ∘ ...))`.

A proof is emitted for every structural step — associativity rearrangements,
unit eliminations, commutativity swaps, and idempotence merges — and composed
via transitivity into a single relation proof `rel(original, canonical)`.

Sorting a bag of `n` members this way costs about `n²` steps, however close
to sorted it already is. So when two statements differ only in how the
members of their commutative bags are ordered, grouped and (for an
idempotent bag) repeated, the checker does not sort either side: it moves
each member that is out of place to where the other side has it, and the
proof's size follows how far the members move. A member is moved on the
side where it is out of place, so one row written back into the middle of a
context costs one move rather than a move for every row after it. Members
that differ by a rewrite, as a rule's `Γ ; {x/t} φ` beside a line's
`Γ ; φ[t]`, are first normalized where they stand, each on its own, and the
members then out of place moved. A bag with a unit member, or bags that
still differ in more than their members' order, go through the normal
forms. For the same reason, a rule argument inferred up to member
order keeps the order it was matched at rather than the sorted one, so a
line that restates its context in the order it was written costs little to
check against the next. Where the rule states the argument under a term
with no `@congr`, no conversion reaches inside that term, so the argument
takes the order the line writes there. Inference, which needs no proof,
reaches a commutative bag's normal form by normalizing each member and
sorting once, unless a `@rewrite` rule is headed by the combiner itself or
a member folds into an equal def member.

In the current implementation, the ACUI path is also more def-aware than plain
head-rewrite lookup. It can do exact cancellation of common items, same-side
absorption by def-bearing items, and non-ACUI common-target search inside
wrapped leaves. But this still falls short of a general "rewrite through defs"
engine. Same-side absorption folds each member into the least def member
of its bag that equals it, in the order the normal form sorts by, and a def
member into a lesser one with the same unfolding (`i2 a` into `i1 a` when
both are `hyp a`). Two orders or groupings of one bag therefore name their
members alike, and an idempotent bag holds such twins once.

### Supported subsets

Associativity (A) is mandatory, because flattening is unjustified without
it. The `unit` field names the nullary term to use for empty rebuilt lists,
but unit *elimination* is structural only when matching unit laws are
available. Commutativity (C) and idempotence (I) are optional and independent:

| Declared | Behavior |
|----------|----------|
| AU   | Flatten; eliminate only the discovered left/right unit sides |
| ACU  | Flatten; eliminate supported units; sort canonically |
| AUI  | Flatten; eliminate supported units; deduplicate |
| ACUI | Flatten; eliminate supported units; sort; deduplicate |

For non-commutative AU and AUI combiners, left and right unit support are
distinct. A theorem of shape `unit ∘ a ~ a` does not justify dropping
`a ∘ unit`. For commutative ACU and ACUI combiners, one side can be derived
from the other using the declared commutativity theorem.

**Example — AU (non-commutative monoid):**
```
term id: mor;
term comp (f g: mor): mor;
--| @acui comp_assoc _ id _
```

This is suitable for morphism composition: `(f ∘ g) ∘ h` normalizes to
`f ∘ (g ∘ h)`. If the file contains a theorem of shape `id ∘ f ~ f`, then
`id ∘ f` normalizes to `f`; if it also contains `f ∘ id ~ f`, then trailing
identities normalize away as well. The order of distinct morphisms is
preserved.

### Required companions

A term annotated with `@acui` must also have:
- A `@relation` declared for its result sort (so the normalizer knows which
  relation to use for the proof steps).
- A `@congr` rule (so the normalizer can justify rewriting inside a larger
  expression that contains the combiner).

---

## Relations in a frame

### Purpose

A theory with sequents states most of its equalities under a context:
`G ⊢ A = B`, `G ⊢ p ↔ q`. Such a statement is a relation term (`A = B`)
inside a **frame** (`G ⊢ □`), and the frame's other arguments (`G`) are
its **parameters**. A relation stated bare, `A ≐ B`, has the empty frame.

A relation in a frame serves `conversion?` only. The normalizer and the
line check use bare relations, as described in the rest of this document,
and a framed declaration changes nothing about them.

### Declaring one

`@relation` has the same six fields. The second names the relation term,
and the frame is read from the laws:

```
--| @relation mor eq eq_refl eq_trans eq_sym _
axiom eq_refl (G: ctx) (f: mor): $ G ⊢ f = f $;
axiom eq_trans (G: ctx) (f g h: mor):
  $ G ⊢ f = g $ > $ G ⊢ g = h $ > $ G ⊢ f = h $;
axiom eq_sym (G: ctx) (f g: mor): $ G ⊢ f = g $ > $ G ⊢ g = f $;
```

- Every law states each of its hypotheses and its conclusion in the same
  frame, at the same parameter variables. The relation term occurs once in
  a statement, applied to the law's binders.
- A sort may have one bare relation and one in each frame. `wff` can hold
  `p ⟺ q` and `G ⊢ p ↔ q` together.
- A transport law, `G ⊢ rel(a, b) > G ⊢ a > G ⊢ b`, exists only when the
  frame holds a statement of the relation's sort. `G ⊢ □` holds a `wff`,
  so `↔` has one; `=` on `mor` declares `_`.

`@congr` rules, `@conversion` rules and `@compute` rules may be stated in
a frame in the same way: the conclusion and every hypothesis in the frame
of a declared relation, at the same parameter variables. A `@congr` rule
may mix relations of one frame:

```
--| @congr
axiom comp_eq (G: ctx) (f g h k: mor):
  $ G ⊢ f = g $ > $ G ⊢ h = k $ > $ G ⊢ f ∘ h = g ∘ k $;
--| @congr
axiom all_bi (G: ctx) {x: mor} (p q: wff x):
  $ G ⊢ p ↔ q $ > $ G ⊢ ∀ x p ↔ ∀ x q $;
```

Framed congruences are kept apart from bare ones. A term may have one of
each.

### Facts of the context

Two modes of `@conversion` say where facts at a context come from. Both
are optional:

```
--| @conversion hypothesis
axiom ax (G: ctx) (p: wff): $ G , p ⊢ p $;
--| @conversion weaken
axiom weaken (G H: ctx) (p: wff): $ G ⊢ p $ > $ G , H ⊢ p $;
```

- `hypothesis`: no premises, and the conclusion is the frame around a bare
  binder that is also a member of the parameter. Each member of the goal's
  context then counts as a fact, and a member that is an equation joins
  its two sides.
- `weaken`: one premise, the frame around the same binder at a smaller
  parameter. A line stated at fewer members than the goal's context can
  then be cited.

The combiner joining the context (`,` above) must be an `@acui` term.

A rule serves every frame it has this shape in, and it may be declared
before the `@relation` stated in that frame: a logic can annotate its
`ax` and `weaken` where they stand, ahead of the equality defined later.
A wrong number of premises is an error at the annotation. A rule with the
shape in no frame of the theory gets a warning, and `conversion?` does not
use it.

### What a call does

One `conversion?` call runs at one frame and one value of its parameters,
both read from the goal. A goal that states a relation of that frame
(`G ⊢ f = g`) is proved as an equation; any other goal in the frame
(`G ⊢ p`) is proved from a line or hypothesis stating something
convertible to `p`.

**Which lines count.** A line or hypothesis of the theorem is a fact when
it is stated in the call's frame and its context is the goal's:

- the same context, up to the laws of the context's `@acui` combiner:
  order and grouping always, repeats when the combiner is idempotent, the
  unit when its unit laws are declared;
- a context with fewer members, when a `weaken` rule is declared.

A line at a context with a member the goal's lacks is not a fact.

A bare relation may be defined as a statement of the frame, as `A ≐ B`
for `∅ ⊢ A = B`. A line stating it is a fact at the context its
definition gives: here the empty one, which a `weaken` rule lifts to any
other.

A line at another spelling of the goal's context is cited as it stands,
and the line check has to accept it there. That takes what any conversion
of a fact takes: a relation with transport on the statement sort, and
`@congr` rules through the frame and the combiner. Without them the found
proof does not check and the search reports a miss.

**Which rules apply.** The rules stated in the call's frame, and the bare
rules that are both `@rewrite` and `@conversion` or `@compute`. A step by
one of the latter is not written out: the line check normalizes with it,
so it is absorbed into the framed line before it, or becomes one
reflexivity line. This needs bare `@congr` rules through the relation
term and the frame's own head, and a miss names the missing one.

**Under a binder.** A framed `@congr` rule for a binding term keeps its
context apart from the bound variable (`G` does not depend on `x` in
`all_bi`). Beneath such a binder the context is the goal's less the
members that mention the variable, and what is proved there is brought
back by `weaken`. So a hypothesis about the bound variable is not used
under its binder, and without a `weaken` rule a context that mentions the
variable keeps the binder closed. The same holds for a framed rule that
binds a variable its context may not depend on.

A found proof states every line in the frame:

```
l1: $ G , A = B ⊢ a ∈ A ∧ p $ by …
l2: $ G , A = B ⊢ a ∈ B ∧ p $ by conversion?
```

```
l2_1: $ G , A = B ⊢ A = B $ by ax
l2_2: $ G , A = B ⊢ a ∈ A ↔ a ∈ B $ by mem_bi [eq_refl [], l2_1]
l2_3: $ G , A = B ⊢ a ∈ A ∧ p ↔ a ∈ B ∧ p $ by an_bi [l2_2, bi_refl []]
l2: $ G , A = B ⊢ a ∈ B ∧ p $ by bi_mp [l2_3, l1]
```

An argument that does not change (`a`, `p`) is cited by reflexivity in
place. The congruence line fixes what that reflexivity states, so it
takes no line of its own. Bare relations are written the same way.

### Limits

- One call has one context. A step that needs a larger context beneath a
  binder, such as rewriting under `λ x : A` with the hypothesis `x : A`,
  is out of reach.
- A frame has one relation term. A typed equality `G ⊢ a ≡ b : T`, whose
  type is a further argument, cannot be declared.
- Nothing rewrites inside the context itself.
- A bare rewrite on a sort with no relation in the call's frame takes no
  part.

---

## Automatic normalized validation

After raw and transparent comparison fail, the checker may normalize the
instantiated conclusion, the user assertion, and referenced hypotheses.  If
the normalized forms are equivalent, the compiler emits the raw rule
application, every rewrite step needed for the conversion proof, and a final
transport step.

Given:
```
axiom ax_inst {x: nat} (t: nat) (p: wff x):
  $ A. x p $ > $ sb_f t x p $;
```

When you write a proof line like:
```
l1: $ S zer = zer $ by ax_inst (x := $ x $, t := $ S zer $, p := $ x = zer $) [#1]
```

the compiler performs these steps:

1. **Instantiate** `ax_inst`'s conclusion with the given bindings:
   `sb_f (S zer) x (x = zer)`.
2. **Normalize** the instantiated expression using the registered rewrite and
   congruence rules.
3. **Compare** the normalized result to what you wrote (`S zer = zer`).
4. **Emit** the full proof chain: the raw `ax_inst` application, each
   intermediate rewrite step as a theorem application, and a final transport
   step that converts the raw conclusion to the normalized form.

The same fallback is available for hypothesis references.  If the cited line
and the expected hypothesis normalize to equivalent forms, a transport step is
emitted before the reference is fed into the theorem application.  This matters
for chained and holey proofs, where a referenced line may be stored in a raw
producer form while the consuming rule expects the normalized form.

---

## `@fallback`

### Purpose

`@fallback` lets one rule delegate theorem application to another rule when
its own application fails. This is useful when several rules have the same
hypotheses but different conclusions or different inference behavior, and you
want to expose them under one user-facing rule name.

A typical use is to group several elimination rules under a single entry
point. For example, `and_elim` can fall back to `and_elim_right` if applying
`and_elim` itself does not match the user's proof line.

### Syntax
```
--| @fallback <other-rule>
```

The target must be the name of an axiom, theorem, or earlier lemma already in
scope at the annotation site.

### Semantics

When a proof line cites a rule `R`, the compiler first tries to apply `R`
normally, including:

- explicit argument bindings
- omitted-binder inference
- `@view`, `@recover`, and `@abstract`
- `@fresh`
- automatic normalization
- inline reference elaboration, including nested chained applications

If that whole attempt fails, and `R` has `@fallback S`, the compiler throws
away the failed tentative state and retries the same proof line using `S`.
The proof line text, explicit bindings, and references are unchanged; only the
candidate rule changes.

Fallbacks can chain:
```
--| @fallback and_elim_right
axiom and_elim_mid (a b: wff): $ and a b $ > $ fst a b $;

--| @fallback and_elim_mid
axiom and_elim (a b: wff): $ and a b $ > $ fst a b $;
```

A line such as
```
l1: $ snd a b $ by and_elim [#1]
```
first tries `and_elim`, then `and_elim_mid`, and finally
`and_elim_right`.

If every candidate in the chain fails, the diagnostic from the **first**
failed attempt is reported. This keeps the error anchored to the rule name the
user actually wrote.

### Constraints

- `@fallback` takes exactly one rule name.
- Only one `@fallback` annotation may be attached to a rule.
- The target is resolved eagerly while processing MM0 metadata, so forward
  references are not allowed.
- Cycles in the fallback chain are rejected when the chain is used.

`@fallback` affects theorem application only. It is unrelated to rewrite-rule
selection inside the normalizer.

---

## Mixed and multi-sort normalization

The normalizer supports multiple active relations simultaneously — one per
sort. When normalizing a compound expression, each child is normalized using
the relation for its own sort, determined from the parent term's argument
declarations. This allows seamless composition across sort boundaries.

**Example — normalizing `sb_f t x (S x = S x)`:**

1. The top-level expression has sort `wff`, so the `bi` relation governs head
   rewrites.
2. `sb_f_eq` fires, rewriting to `sb_t t x (S x) = sb_t t x (S x)`.
3. The normalizer descends into each argument of `=`, which have sort `nat`,
   so the `nat_eq` relation is used there.
4. `sb_t_suc` and `sb_t_var` reduce each `sb_t t x (S x)` to `S t`.
5. `suc_congr` and `eq_congr` assemble the nat-level and wff-level congruence
   proofs.

If no relation is registered for a sort, the normalizer leaves children of
that sort unrewritten and does not require a congruence proof for them.

---

## Proof generation

The normalizer is proof-producing: every transformation it performs becomes
a sequence of ordinary theorem applications in the MMB output. The verifier
sees no normalization opcodes — only axiom/theorem invocations it can check
independently.

The components of a generated normalization proof are:

| Component | When emitted |
|-----------|--------------|
| **Rewrite step** | Each successful `@rewrite` rule application |
| **Reflexivity** | For unchanged subexpressions inside a congruence step |
| **Congruence** | Combining child-level proofs via a `@congr` axiom |
| **Transitivity** | Composing sequential steps into a single relation proof |
| **Symmetry** | Used when normalizing a hypothesis (the proof direction reverses) |
| **Transport** | Converting `rel(a, b)` plus a proof of `a` into a proof of `b` |

For ACUI combiners, the structural steps (associativity rearrangements, unit
eliminations, commutativity swaps, idempotence merges) each emit their
respective axiom applications and are composed via transitivity in the same
way as rewrite steps.

---

## Rule selection and ordering

When multiple `@rewrite` rules share the same LHS head term, the normalizer
tries them in **declaration order** — the order the `@rewrite` annotations
appear in the `.mm0` file. The first rule whose LHS pattern matches the
current expression fires. After it fires, the normalizer recursively
normalizes the RHS, then returns to check for further applicable rules on the
resulting expression. There is no backtracking.

This means **more specific rules should come before more general ones:**
```
-- Specific: sb_t on the bound variable itself yields the substitution term
--| @rewrite
axiom sb_t_var {x: nat} (t: nat): $ nat_eq (sb_t t x x) t $;

-- General: sb_t distributes through successor
--| @rewrite
axiom sb_t_suc {x: nat} (t: nat) (a: nat x):
  $ nat_eq (sb_t t x (S a)) (S (sb_t t x a)) $;
```

In practice, overlapping rules are uncommon because rules are indexed by their
head term — `sb_t_var` and `sb_t_suc` both match `sb_t` at the head, but
their LHS substructure (`x` vs `S a`) already disambiguates them via pattern
matching. Still, when genuine overlap exists, declaration order is the
tiebreaker.

---

## Termination and step limits

The normalizer does **not** guarantee termination. A set of rules that cycle
(`a ~ b` and `b ~ a`) or that expand indefinitely will not terminate on their
own.

A cycle is an error. When a rewrite step leads back to an expression that is
still being normalized, the compiler stops with `RewriteCycle` and names the
rule whose step closed the cycle. A commutativity law such as `add a b ~ add b
a` is the usual cause; register it with `@acui` instead.

Rules that expand without repeating an expression run into a **step
limit** of 1000 rewrite steps per normalization invocation. Each successful
rule application counts as one step. A rule that would take step 1001 stops
the compiler with `RewriteStepLimit`, naming that rule: an expression cut
short by the limit is not a normal form, so nothing is compared against it.

The step limit is shared across all recursive normalization within a single
validation attempt: descending into children and assembling
reflexivity/transitivity proofs do not consume steps, but every head rewrite
rule application does.

---

## Worked example

### The axiom
```
axiom ax_inst {x: nat} (t: nat) (p: wff x):
  $ A. x p $ > $ sb_f t x p $;
```

The rule takes a proof of `A. x p` and produces the raw substitution term
`sb_f t x p` — `p` with `t` substituted for `x`, not yet reduced.

### The theorem and proof line
```
theorem inst_suc {x: nat}:
  $ A. x (S x = S x) $ > $ S (S zer) = S (S zer) $;
```
```
l1: $ S (S zer) = S (S zer) $
      by ax_inst (x := $ x $, t := $ S zer $, p := $ S x = S x $) [#1]
```

### The three expressions

| | Expression |
|-|------------|
| **Instantiated conclusion (raw)** | `sb_f (S zer) x (S x = S x)` |
| **User assertion** | `S (S zer) = S (S zer)` |
| **Both after normalization** | `S (S zer) = S (S zer)` |

### Normalization trace
```
sb_f(Sz, x, eq(suc(x), suc(x)))

  -- sb_f_eq (wff level, bi relation) -->
     eq(sb_t(Sz,x,suc(x)), sb_t(Sz,x,suc(x)))

  -- left child (nat level, nat_eq relation):
     sb_t(Sz, x, suc(x))
       -- sb_t_suc --> suc(sb_t(Sz, x, x))
       -- sb_t_var --> suc(Sz)
     proof: suc_congr assembles nat_eq(sb_t(Sz,x,suc(x)), suc(Sz))

  -- right child: identical steps, same result

  -- eq_congr assembles:
     bi(eq(sb_t(Sz,x,suc(x)), sb_t(Sz,x,suc(x))),
        eq(suc(Sz), suc(Sz)))
  -- i.e.: sb_f(Sz,x,S x = S x) <-> S(S zer) = S(S zer)
```

The user's assertion `S (S zer) = S (S zer)` is already normal. Both sides
agree, so the compiler emits:

1. The raw `ax_inst` application, producing `sb_f (S zer) x (S x = S x)`
2. `sb_f_eq`, `sb_t_suc`, `sb_t_var` as rewrite steps
3. `suc_congr` and `eq_congr` as congruence steps, composing via transitivity
4. A transport step via `mpbi`: from the `bi`-proof and the proof of the
   raw conclusion, derive a proof of `S (S zer) = S (S zer)`
