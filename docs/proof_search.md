# Proof search: `auto?`, `exact?`, `ref?`, `conversion?`, and the `@auto` annotations

Aufbau can fill in proof steps for you. Where you would normally write a
concrete rule application like

```text
l3: $ a -> a $ by ax_id (a := $ a $) []
```

you can instead write a **search placeholder** and let the compiler
propose the finished line:

```text
l3: $ a -> a $ by auto?
```

This document explains what the four placeholders do, how you use them
while editing, and how the `@auto` annotations let a theory teach the
search which of its rules to reach for.

Related docs:

- `docs/proof.md` — the `.auf` proof-script format (rule applications,
  references, inline applications)
- `docs/rewrite_system.md` — `@relation` / `@rewrite` / `@congr` and how
  the compiler infers omitted rule arguments
- `docs/view_recover.md` — `@view` / `@recover` / `@abstract`, which the
  search uses when a rule's written form differs from its raw conclusion

## What the search is (and is not)

The search is **untrusted automation**. It never proves anything by
fiat. Its only job is to *write a proof line for you* — an ordinary
`by RULE (...) [...]` application, exactly the kind you could have typed
yourself. That line is then checked by the normal compiler pipeline like
any other. So a bug in the search can only ever produce a *rejected* or a
*missing* suggestion; it can never produce an unsound proof.

Two consequences follow:

- **A placeholder is scaffolding, not a finished step** (a [tactic
  call](#tactic-calls-auto) is the exception). The compiler
  will not emit MMB for a theorem whose proof still contains an `auto?`,
  `exact?`, `ref?` or `conversion?`. You replace the placeholder with
  the concrete line the search proposes, in the editor or with
  `abc search --fill` (see *Searching from the command line*), and
  *that* line is what gets compiled and verified.
- **Anything the search can do, you could have written by hand.** The
  placeholders are a convenience for finding the right rule and its
  arguments, not a separate proof language.

## The four placeholders

All four are written with a trailing `?`, most often in the rule
position of a proof line (they can also go in an argument slot — see
*Placeholders in argument positions* below). They differ in how hard they
look.

### `exact?` — close the goal with rules already in reach

`exact?` looks for a single rule whose conclusion matches your goal and
whose hypotheses are all discharged by things you *already have* — the
theorem's hypotheses (`#1`, `#2`, …) and earlier proof lines (`l1`,
`l2`, …), collectively the *reference pool* — or by a rule with no
premises of its own (`and_intro [#1, true_intro []]`). It
does **not** prove a premise with a rule that needs premises. Proofs come
fewest nested steps first, then in the order the theory declares their
rules.

Use it when you know the goal follows in one step from facts on hand and
you just don't want to spell out the rule name and its argument bindings:

```text
l12: $ nd G Target $ by exact?
```

To apply one rule and leave the premises nothing in reach proves for
later, write an open goal `?` instead of a placeholder. Its editor action
lists the rules whose conclusion matches the goal and writes each open
premise as a new `?` (manual chapter *Proof blocks and lines*).

### `ref?` — cite what is already in reach

`ref?` fills a premise slot of a rule application with a hypothesis or an
earlier line that states what the slot needs, compared as the checker
compares a cited reference. It applies no rule, so it costs no more than
looking through the reference pool, and its miss says only that nothing
in reach fits:

```text
l5: $ … $ by box_o [l1, ref?]
```

It is for a premise whose proof is always a line already written, such as
a side condition that some line in reach shows. There `exact?` would also
try every rule whose premises the pool discharges, and when the goal of
the slot is open and nothing fits, that can be a great many. A line's own
proof applies a rule, so `ref?` searches nothing there.

### `auto?` — search for a multi-step proof

`auto?` is `exact?` plus the ability to **synthesize the missing
sub-proofs**. When a candidate rule needs a hypothesis that nothing in
the pool satisfies, `auto?` recursively tries to *prove that hypothesis
too*, and so on, with iterative deepening and a work budget. This is what
lets it discover proofs several steps deep from just the goal:

```text
l1: $ S $ by auto?
```

`auto?` is the most capable and the most expensive of the three. It is
bounded (see *Budgets and determinism* below), so on a goal it cannot
prove it will give up rather than run forever — but a hard goal can still
take a couple of seconds before it does.

**Two searches, one budget.** `auto?` first hands the goal to the *search
core*, which tries the one-step proofs `exact?` would find before it
deepens. The core leaves a quantifier witness it has not chosen as an unknown
shared by the whole proof and fills it in when a later step needs a
particular term, as tableau provers do. A premise variable a rule's
conclusion leaves open, such as the middle formula of a transitivity
rule, is such an unknown too; while a goal holds it unchosen, only a
hypothesis, an axiom, or a rule whose conclusion fixes it may prove that
goal. Once the core has run out of proofs to try under that limit at
every depth, it searches once more without it, so such a goal may also
go to a rule that leaves the unknown to its own premises. `cuts: 1`
starts the search without the limit; a miss the budget cut short
suggests it. The core
unfolds a definition where a rule or another formula needs what it
stands for, in a goal, a hypothesis, or a rule's own statement (except a
definition with dummies there). It also tries a goal
in its `@rewrite` normal form, so a premise a rule states as a redex (an
induction rule's `sb_f x 0 p`) meets the hypotheses and rules for the
form it reduces to. A part that holds a witness the core has not chosen
is normalized with the witness standing for a fresh variable, which
fixes the witness where the goal says what it is (`∀ x P x` gives `P C`
by taking `t` to be `C`); a witness still open after that is kept clear
of the formula's bound variables, as the fresh one was. A definition's
bound variable counts as a fresh one too. A quantifier rule's premise is
the instance its `@view` states, the formula with the witness in place
of the bound variable. A schematic formula that may depend on that
variable (`p: wff x`) has no such instance to write, so only a hypothesis
or axiom proves the premise then, and the core reads the witness off it
as the checker reads the rule's `@recover` (`[x/u] p` gives `u`). So
does a premise whose formula only another premise fixes: `ex_elim_sub`
reads `u` off the hypothesis `[x/u] p` of its second premise once its
first, `∃ x p`, is proved. An eigenvariable a rule's `@freshen` lets an
argument hold under a binder of that argument's own may take a name the
argument binds (`ex_elim`'s `x` in `c`), as the checker renames it, when
that binder's term has an `@alpha` rule. A
rule's conclusion gives an
unknown the structure the rest of the conclusion fixes: `R a (f a)`
against `R C ?t` makes `?t` be `f C`. It never invents one, so a
conclusion part with a variable nothing else fixes does not meet an
unknown. A rule whose
conclusion states such a redex itself (an eliminator's type `[k/n] C`)
meets the goal's normal form once the rest of the conclusion has fixed
the redex; a variable that occurs only inside the redex is chosen like
the middle formula of a transitivity rule, by a hypothesis or a premise's
proof, and the redex is checked once the premises are proved. A rule whose
conclusion joins several contexts (`or_elim`'s `G , H , K ⊢ r`, over a
set-like `@acui` context) splits the goal's context between its premises
without trying the ways to split it: a hypothesis that proves a premise
fixes that premise's part, and a premise proved by rules gets what the
other parts leave or the whole context. Besides the hypotheses, the core
closes goals with the facts the `@auto forward` pass derives from them
(those with no quantifier witness left open), so a rule it cannot apply
backward, such as an `@auto bridge`, still reaches the proof through its
forward instances. A context that is a sequence (an `@acui` combiner with
neither commutativity nor idempotence, as in `martin_lof`) is matched in
order: a rule's `g , x : A` takes the last entry as `x : A` and the
entries before it as `g`. A goal with [proof holes](holes.md) is
searched with each hole as an unknown the proof fills, by whatever
proof is found first: a typing goal's type hole takes the structure the
typing rules give it, and a context hole takes the members the proof
needs, so `_ctx ⊢ a` may come back as `ax` with `_ctx := a`; a part of a
context nothing fills is the empty context. Write the context out when
the proof must use a particular one. The search sees only its own line,
so a proof for a line with a hole, in its statement or in a binding, is
checked in the whole proof before it is offered: one that gives a named
[unknown](holes.md#named-unknowns-unknown) two values, or makes a line
that cites this one fail, is passed over, and the search goes on to the
next. A line that failed before, other than one waiting for the
search's line or for an unknown's value, may still fail. The core deepens until it finds a proof,
the budget runs out, or a pass reaches no goal the limit stops, since a deeper
pass would then find nothing either. A `depth:` the call sets ends it there. A
goal the core does not take (one with an idempotent but non-commutative `@acui`
combiner) is not searched.
The checker validates a proof before it is offered.

A suggestion from `exact?` or `auto?` names a rule argument only when the
checker cannot infer it from the goal and the cited references, as with
the witness in `ex_intro (t := $ 0 $) [eq_intro_nd []]`. Each omitted
argument is checked before the suggestion is offered, so the suggestion
compiles as printed.

**Which to reach for.** Start with `exact?` when you expect a one-step
close; it is fast and its answer is unambiguous. Use `auto?` when the
step is genuinely a small proof and you want the compiler to find the
chain.

**Holes in the goal: type inference.** The goal may contain
[proof holes](holes.md). `auto?` then searches for a proof that fills
them too, so on a typing judgment whose type is a hole it infers the
type:

```text
l1: $ g ⊢ (λ f : b → c. λ n : a → b. λ x : a. f · (n · x)) : _ty $ by auto?
```

suggests `t_lam [t_lam [t_lam [t_app [t_var [], t_app [t_var [], t_var []]]]]]`;
hovering the hole shows the type the line gets, and the **Fill in the holes**
code action writes it in. A suggestion is offered only if the line checks
with it in place. The search returns *a* type, the one
its first proof fixes; when a theory's types are not unique (subtyping,
conversion rules), that need not be the most general one.

### `conversion?` — rewrite the goal to an existing reference

`conversion?` answers a different question from the other two: is the
goal formula **convertible** — by a chain of enrolled `@conversion`
rewrites, applied anywhere, in any direction — to a hypothesis or an
earlier proof line? It builds an egraph seeded with the goal and every
pool formula, saturates it under the `@conversion` rules (with congruence
closure gated on `@congr` coverage), and on success replaces the line
with an *ordinary proof*: one line per rewrite step, `@congr` lines
lifting each step through the surrounding structure, `refl`/`trans`/
`symm` glue, and a final transport application citing the reference.

```text
goal: $ or r (an q p) $ by conversion?
```

with `h: $ or (an p q) r $` in scope and commutativity of `an`/`or`
enrolled `@conversion both` produces something like:

```text
goal_1: $ iff (or (an p q) r) (or r (an p q)) $ by or_comm
goal_2: $ iff (an p q) (an q p) $ by an_comm
goal_3: $ iff r r $ by iff_refl
goal_4: $ iff (or r (an p q)) (or r (an q p)) $ by or_congr [goal_3, goal_2]
goal_5: $ iff (or (an p q) r) (or r (an q p)) $ by iff_trans [goal_1, goal_4]
goal: $ or r (an q p) $ by mpbi [goal_5, #1]
```

Everything it emits is checked the ordinary way — the search is untrusted
and its output is just proof text.

Beyond the enrolled rules, **local equations rewrite too**: any
hypothesis or earlier line whose formula is `rel(lhs, rhs)` for a
registered `@relation` — an `iff` hypothesis, an `eq` fact proved three
lines up — acts as a ground rewrite between its two sides, no annotation
needed (the analogue of Lean's `simp [h]`). Such a step cites the
reference directly in the chain instead of emitting a rule line (through
one `symm` line when used right-to-left). With relation and congruence
coverage but no `@conversion` rules at all, `conversion?` still runs as a
pure congruence-closure prover over the local equations.

**Goals under a context.** A goal `G ⊢ f = g` or `G ⊢ p` is searched at
its context `G` when the theory declares a relation in that frame: the
rules stated under `G`, the lines stated at that context, and (with
`@conversion hypothesis` and `@conversion weaken`) the context's members
and lines at a smaller context. See *Relations in a frame* in
`docs/rewrite_system.md`.

**Equation goals prove themselves.** When the goal line is itself
`rel(lhs, rhs)` for a registered `@relation`, the two sides are also
seeded as terms in their own right, and joining *them* proves the line
with no reference at all: the chain rewrites `lhs` into `rhs` and the
goal is restated as `trans [refl, chain]` (one `symm` instead when the
chain lowers in the reverse orientation). A converged reference still
wins when both are available, but a computation like
`$ 2 + 2 = 4 $ by conversion?` no longer needs a grounding
`$ 4 = 4 $ by refl` line — and since no transport is involved, this form
works even for sorts whose relation bundle declares no transport rule
(`_` in the `@relation` line).

What it needs from the theory: a `@relation` bundle for the goal's sort —
*with a transport rule* to cite a reference; an equation goal uses only
`refl`/`trans`/`symm` — plus `@congr` rules for the connectives the
rewrites must pass through, and `@conversion` annotations on the rewrite
theorems (see `docs/rewrite_system.md`). Three properties are worth
knowing:

- **A saturated miss is a forced negative.** If the egraph reaches a
  fixpoint without connecting the goal to any reference, no chain of the
  enrolled rules exists at all — not "the search gave up", but "there is
  no such conversion". The failure report says which of the two happened,
  and hedges the claim honestly when the fixpoint itself was approximate:
  an AC bag-match enumeration that hit its budget, or a self-containing
  class (idempotence/absorption union) kept atomic during AC
  canonicalization, each append their own "NOT a forced negative" caveat.
- **Variable dependencies are respected by construction.** Rules with
  bound binders (quantifier rules of passage, vacuous-quantifier drops)
  only fire when their dependency side conditions have a satisfiable
  instantiation in the egraph — a rule requiring `x` not free in `a`
  never fires with an `a`-class that can only denote `x`-containing
  terms, and the extracted chain cites a representative the verifier
  accepts. A local equation can unlock such a match (an in-scope
  `iff (Pr x) p` lets `al x (Pr x)` leave the quantifier as `p`). When
  dependency constraints refused matches, the failure report says so.
- **Found chains return as soon as the goal converges.** Saturation stops
  the moment the goal shares a class with a reference, so a hit doesn't
  pay for the rest of the budget. This matters in theories whose rules
  keep generating — absorption laws like `x ∨ (x ∧ y) = x` make e-classes
  cyclic, after which the AC rules mint new nodes up to any cap — where a
  genuine miss uses the full iteration/node budget but a hit stays fast.
- **v1 restrictions**: top-level proof lines only (no argument-slot
  `conversion?`), concrete goals only (no holes).

### Placeholders in argument positions

A placeholder need not be the whole line's rule. You can also drop one
into an **argument slot** of a named rule application — the inline-
application syntax from `docs/proof.md` — to pin the outer rule and ask
the search to fill only the slot you left open:

```text
l3: $ b $ by mp [auto?, #1]
```

Here you have committed to `mp` and to discharging its second premise
with `#1`; the `auto?` fills just the first premise. The search works out
that slot's goal from the outer rule and the sibling references, then
searches for it exactly as it would a top-level placeholder. `exact?` fills
the slot with a single rule or reference; **`auto?`
additionally synthesizes a multi-step sub-proof for the slot**, the same
recursive generation it runs at the top level — so `mp [auto?, #1]` can
grow a whole chain in that first premise, and existential witnesses inside
that chain are grounded just as they are for a top-level goal.

The outer rule and its sibling references usually **determine the slot's
goal**: `mp [auto?, #1]` pins the antecedent from `#1` and the consequent
from the line goal. Where they do not, the slot's goal has an unknown that
the rest of the line shares, and `exact?` and `auto?` search the line as a
whole. In

```text
l3: $ b $ by mp [auto?, auto?]
```

`mp`'s antecedent is in neither the goal nor a reference, so the two slots
ask for `?a → b` and `?a`. They are proved together: the proof found for
the first fixes `?a` for the second. The code action then replaces the
line's whole application, `mp [auto?, auto?]`, whichever of its `auto?`
slots it was asked on, and that slot's parameters are the ones that apply.
When the line has no other placeholder, only the slot is filled and the rest
of the line stays as you wrote it, unless the proof does not check that way:
the line may lack a binding, or have one that the proof found needs otherwise.
A slot whose own goal is determined is searched with the line too while
another `auto?` slot is open: no proof of it alone checks beside that one.
So is a slot whose goal mentions a bound variable that a definition hides.
With `every a` defined as `∀ y (P a y)`, the slot of
`l: $ every a $ by all_intro [auto?]` asks for `P a y`, and that `y` has a
name only where the line unfolds the definition. A reference that fills
such a slot as it stands is offered first, for the slot alone.
The search keeps to the rules and bindings written beside the slots,
nested ones too: `mp [mp (a := $ r $) [auto?, auto?], auto?]` is proved
with both `mp`s and with `r` for the inner `a`. As in any suggestion, a
binding is written out only where the checker cannot infer it. A
relation's transport rule, which the search never applies of its own
accord, is applied when the line writes it, as in `mpbi [auto?, auto?]`.

`exact?` searches the line whole the same way, with one step at each of
its slots, so what fills a slot must fit what the rest of the line leaves
it. With

```text
side (G H K: ctx) (p q: wff): $ G ⊢ p $ > $ H ⊢ q ∧ q $ > $ G , H , K ⊢ p $
l2: $ Q ⊢ Q $ by side [l1, exact?]
```

the slot asks for `?H ⊢ ?q ∧ ?q`, and the line's context `Q` leaves `?H` no
member but `Q`. `exact?` proposes only proofs in such a context, such as
`and_intro [l1, l1]`; one from a hypothesis `R ⊢ R`, which states a goal
of the slot's shape in a context the line has no room for, is never tried.
The references that fill such a slot come first. A proof by a rule fills
the slot alone, or replaces the line's whole application, as `auto?`'s does.
Each way to fill the slots, by its rules and references, is proposed once,
though the steps around them may check with several choices of bindings.

Another marker on the line, a tactic call or a `?` is left as it is: the
search takes its slot for proved, whatever its goal comes to. What it finds
is then offered for its own slot alone, and only when it checks there with
the line as written. What it took for a value the slots share is one choice
among others, so it is not written into the line's own steps, where the
other slot might need a different one.

A line is not searched whole when a binding in it has a hole, or when the
marker stands among another marker's references. There an `exact?` or
`auto?` in a slot the rule leaves open is searched with the slot's own goal,
one step deep. When you need generation there, lift the sub-goal onto its
own top-level `auto?` line and reference it.

One kind of slot takes a reference only, however the line is searched: a
premise that an [`@abstract`](view_recover.md#abstract) rule reads its
abstraction off. Such a rule works out its abstraction by comparing the
proved premise with the line, so until the premise is proved the slot says
nothing about what to prove. Write that statement on a line of its own and
cite it.

## Tactic calls: `auto!`

Written with a `!`, a tactic is run by the compiler:

```text
l1: $ a $ by exact!
l2: $ b $ by mp [#1, auto! (depth: 3)]
```

The search runs, and the line is checked with the proof it finds, as if you
had written that proof. The verifier sees only the finished proof. `auto!`,
`exact!`, `ref!` and `conversion!` take the parameters their `?` forms take,
and go wherever those go.

Use a call for a step whose proof is of no interest, such as a side
condition. Keep in mind:

- **It costs its search on every compile.** The editor keeps the proof it
  found, and searches again only when an edit changes the call or its goal,
  or the kept proof no longer checks. So the editor can accept a line whose
  search would now fail. The compile, which keeps nothing, decides.
- **It finds what `auto?` would.** To see the proof, or to write it out for
  good, change the `!` to `?` and take the suggestion, or run
  `abc search --fill`.
- **A later version may search differently**, and miss a proof this one
  finds, or find another. A proof written out does not have this problem.
- **It fails like any other step.** The error gives the goal of a call in a
  reference slot, and says whether the search was complete or which limit it
  reached.
- Calls on one line are proved from left to right. A call may take its goal
  from any premise that is written out, on either side of it.
- A call does not help determine a [named unknown](holes.md): those are
  worked out from the rules the proof names, before any search runs.

A theory can define tactics of its own, in a Lua script beside its `.mm0`
file; they are called the same way. The scripts of the theories it imports
run before its own, in the same environment, so it can use and change what
they define. That does not reach the proofs of the imported theories, whose
tactics do the same whichever file is compiled. But two theories imported
side by side share the environment: give their globals different names.

`sorry!` is not a tactic. It admits its line without a proof.

## The editing workflow

The search runs in your editor through the language server. The loop is:

1. Write a placeholder line, e.g. `l1: $ a -> a $ by auto?`. The three
   tactics are offered by completion wherever a rule name is — in the
   rule position after `by`, and in an argument slot — so typing `au`
   and accepting gives you `auto?`. They lead the completion list, ahead
   of the theory's own rules, and completing over one replaces its
   trailing `?` as well (swapping `auto?` for `exact?` leaves one `?`).
   Typing the `?` itself narrows the list to just the three: no rule name
   contains one, so a token holding a `?` can only be a placeholder.
2. The editor shows a status on that line while the search runs, then a
   lightbulb (a code action) if it found something.
3. Open the code action. Each suggestion appears as
   **"Replace auto? with …"** (or `exact?`), showing the
   concrete rule application it found. A proof of a line's whole
   application names that application in place of the marker.
4. Accept one. The placeholder is rewritten to the real line, and the
   proof recompiles and re-verifies.

The lines below a placeholder are still checked. A placeholder line whose
assertion has no holes counts as proved for them, and later searches can
cite it. One with holes in its assertion has no statement to stand for,
so a line that cites it gets a warning naming it.

If the search finds nothing, the line reports that it has no suggestion
rather than silently doing nothing — so a failed search is
distinguishable from one still in progress. The failure diagnostic also
explains *how* the search failed and what to do about it — see the next
two sections.

> The web demo hosts the language server in a background worker, so even a
> slow `auto?` search never freezes the editor. A search in flight can't
> be interrupted mid-flight, but the page stays responsive and the search
> stops itself when it hits its budget.

## Reading a failure report

A failed `auto?` is not one thing. The placeholder diagnostic
distinguishes the cases, because they call for different responses:

- **"no proof found within depth N (… goals expanded) …"**: the search
  ran every candidate it had, to completion, up to the call's depth
  limit. Nothing it can build within that depth closes the goal. That does not prove the goal
  unprovable, since the search does not try every possible proof. The
  report suggests a deeper retry, e.g. `Try 'auto? (depth: 8, budget: 6)'`;
  the budget grows with the depth because a deeper search spends more.
  If that fails too, make the space richer: prove an intermediate lemma
  line for the pool, or enroll rules with `@auto` annotations.
- **"no proof found. The search core ran out of alternatives at every
  depth (… goals expanded) …"**: the search core tried every rule it can
  use at every depth, and no limit cut it short, so no retry is
  suggested: a larger search would find nothing more. Make the space
  richer as above.
- **"the search was cut short: …"**: one or more limits stopped the
  search before it finished, so the empty result is *inconclusive*. The
  report names every limit that was hit, and usually there are several:
  - *the per-call work budget (~Ns of work) ran out at depth D*, with
    *of N* when a limit applies: the whole call stopped there;
  - *forward saturation stopped before reaching a fixpoint*: the
    theory's `@auto forward` rules left the derived-fact pool incomplete.

  A search stopped this way has rarely lifted its limit on goals holding
  an unchosen cut, which it does only once it runs out of proofs to try
  under it. The report then suggests the same search without the limit,
  `try 'auto? (cuts: 1)'`: the proofs the limit hides are mostly short,
  so this retry is tried first. When a search without the limit is cut
  short too, the report suggests going back under it with the limits that
  were hit raised, e.g. `try 'auto? (budget: 6, cuts: 0)'`, and after
  that the search without it at that budget. If the call set a depth
  limit and the search core searched every depth below it in full, the
  report adds "Every depth below N was searched", and that retry raises
  depth too, e.g. `try 'auto? (depth: 8, budget: 6)'`.
- **"stopped by the nesting guard …"**: one branch of the search nested
  more than 512 goals deep, or found a proof nested deeper than the
  checker can check. No parameter raises this guard; try a smaller goal or
  prove an intermediate lemma first. When the guard stopped the search
  before it lifted its limit on cuts, the report also suggests
  `auto? (cuts: 1)`: a goal with a branch that has no end keeps the
  limited search deepening, and the search without the limit may find a
  short proof.
- **"stopped by the memory guard …"**: the goals the search had open and
  the proofs it remembered took more than 256 MiB. No parameter raises
  this guard either, and the advice is the same.

In an editor, a failed `auto?` with a suggested retry also offers a
**Retry with …** code action. It rewrites the placeholder's parameters to
the suggested values, keeping its bindings and any other parameters;
request code actions on the placeholder again to run that search.
If that search fails too, its report suggests the next step.
`abc search --retry N` takes up to N of these steps by itself.

A program need not parse the report. Once a placeholder has been searched,
its language-server diagnostic carries `data`. `outcome` is `found`,
`missed`, `cut_short` or `not_searched`. After a miss, `exhaustive` is true
when the search tried every alternative, so larger limits would not help,
and `stop` names the limit it reached: `depth`, `budget`, `nesting`,
`memory`, `forward`, or `conversion?`'s `iters` and `nodes`; it is null
when none was. A placeholder not searched because an earlier line of its
block does not check has `blocked_by`, that line's label. `abc search
--json` reports `exhaustive` and `stop` as well.

Either kind of miss can add **"Some branches ran out of `obj` variables:
all N names of its `@vars` pool were in use there"**. A branch that needs
a variable (a witness, or the fresh eigenvariable of a quantifier rule)
takes it from the sort's `@vars` pool, and dies when every name is
already used; no limit reaches it. A deep search can use up any pool in
some branch, so this is not always the cause of the miss, but if the
proof needs more distinct variables than the pool has, declare more.

`exact?` misses are simpler — it is single-shot. An `exact?` miss reports
how many pool references were in reach and reminds you that `auto?` can
additionally synthesize sub-proofs. A `ref?` miss reports how many
references were in reach.

An `auto?` in a slot of a rule application can also miss without a full
search, and its report says so:

- **"nothing was searched: the goal holds a bound variable that a
  definition hides …"**: the slot's goal comes from unfolding a
  definition on its line, and mentions a variable bound inside it. The
  variable has no name outside that unfolding, so the slot is searched
  with its line, and this report means the line could not be searched as
  a whole. State the goal on a line of its own, with a name for the
  variable, and put `auto?` there.
- **"the rest of this slot's line leaves its goal open, and the line
  could not be searched as a whole, so only proofs of one step were
  tried …"**: the rule's other arguments do not fix the slot's goal, and
  the line holds something a search of the whole line does not follow,
  such as a hole in a binding. State the goal on a line
  of its own to search for it in full.
- **"nothing was searched: the goal is outside what the search reads"**
  and **"this slot's line fixes no goal for it"** are the rare remaining
  cases.

## Tuning a single search (per-call parameters)

`auto?` accepts per-call parameters in its parenthesized argument list,
written `name: INTEGER` (alongside any ordinary `name := $ … $`
bindings):

```text
l1: $ hard goal $ by auto? (depth: 8, budget: 6)
```

The parameters (`depth`, `budget`, `cuts` and `new` for `auto?`; `budget` for `exact?`;
`iters` and `nodes` for `conversion?`), their defaults and their ranges are listed in the manual's
[search parameters appendix](../manual/src/appendix-search-parameters.md).

The parameters scope to **that one placeholder** — the engine defaults
never move. This is deliberate: the defaults are tuned so that the
common case (goals the search can crack) stays fast *and* the miss case
(goals it can't) fails quickly; raising them globally makes every doomed
search on every line pay the higher ceiling. A hard goal you are
actively working on is exactly the place to spend more, so you raise
the ceiling there and nowhere else. To try a whole file at larger
limits without editing it, use `abc search --depth N --budget N`.

Rules of thumb:

- Start from the retry the failure report suggests rather than raising
  one parameter. The limits share one work budget, and a miss usually hits
  several: raising one alone mostly exposes the next, or spends the budget
  before the search reaches the proof.
- A larger search finds only some of the proofs a smaller one misses: on
  the bench corpus the suggested retry found about one missed proof in
  ten. If the retry fails too, an intermediate lemma or better `@auto`
  annotations usually help more than a third, larger search.
- Depth is the exponential knob; go up in small steps and expect the
  miss case to get slower. `budget: 0` removes the cap entirely, for a
  goal you are willing to wait on.

A typo'd parameter name or an out-of-range value gets its own error
diagnostic immediately (no search needed), and is otherwise ignored —
it never silently changes what the search does. The same goes for a
parameter the tactic does not take: `ref?` takes none, and a theory's own
tactics take `work` and `budget`.

## Searching from the command line

`abc search` runs every placeholder of a unit without an editor: those
in the root `.auf`, in the files it includes, and in the `.auf` files
paired with imported theories. It runs them in checking order and prints
one record per placeholder searched, then a count; the `auto?` slots of a
line that were proved together share one record. For a file with two
`auto?` lines:

```text
$ abc search hello.mm0 hello.auf
hello.auf:3  weaken l1  auto?  found
  h1
hello.auf:7  imp_id l1  auto?  missed
  retry: auto? (depth: 8, budget: 6)
1 found, 1 missed
```

Each record names the placeholder's file and line, its theorem and line
label, and the outcome:

- **found**: the proof, followed by the value of each of the line's
  holes the proof determines. The proof is put in place for the searches
  after it, so they can cite the line.
- **missed**, or **missed (search cut short)** when a limit stopped it:
  the retry the failure report suggests, if any. The line stays as
  written and counts as proved for the lines and searches below it, as in
  the editor.
- **not searched**: an earlier line of the block does not check, so the
  search has no goal to work from. The record names that line.

The exit status is 0 when every placeholder found a proof, 4 when one
missed, and 1 on an error. Errors in the unit
are printed, but the searches still run.

**Options:**

- `--fill` writes the root `.auf` to standard output with every proof put
  in place and its line's holes filled. A named unknown keeps its name, as
  other lines may use it. Misses are left as written. The
  report goes to standard error. A proof found in another file is not
  written, and a warning names it. The output compiles once no
  placeholder is left in the unit:

  ```text
  abc search --fill x.mm0 x.auf | abc compile x.mm0 - x.mmb
  ```

- `--only THEOREM` searches only that theorem's placeholders, and
  `--only THEOREM:LABEL` only those on one of its lines. The other
  placeholders are left as written, not searched and not reported. An
  `--only` that matches no placeholder is an error.
- `--depth N` sets the depth limit of every `auto?` that does not set
  it itself, and `--budget N` the work budget of every search, `exact?`
  and a theory's own tactics included. A placeholder's own parameters win.
  `--budget 0`, no limit, is refused where a theory has tactics of its own,
  which need one.
- `--retry N` searches a missed `auto?` again with the parameters its
  report suggests, up to N times. A proof found that way is reported as
  `found after 1 retry` (or `after N retries`), and replaces the whole
  placeholder, parameters included. A placeholder still missed after
  the last round is left as written.
- `-v` adds what each search cost: its work ticks, which repeat from run
  to run, the number of candidates validated, the wall time, and the
  depth the search ended at, which for a find is the one that found the
  proof. With `--retry`, each round's cost is listed, followed by the
  retry it led to. `-vv` also prints why the search missed.
- `--json` prints each record as one line of JSON with every field,
  whatever the verbosity: the proofs or candidates, hole values, retry,
  failure detail, cost, and the earlier rounds of a retried search. A
  miss also has `exhaustive` and `stop` (see *Reading a failure report*).

## The `@auto` rule annotations

Left alone, the search applies every rule backward, leaving a binder the
goal does not fix as an unknown for a later step to fill in (see the
search core under `auto?` above). Some proofs also need the engine to run
a rule **forward** (deriving new facts before it even looks at the goal),
to take a step without considering alternatives, or to keep from
searching through a rule at all. A theory opts specific rules into that
with an `@auto` annotation — a `--|` doc-comment placed immediately
before the rule's declaration in the `.mm0` file:

```mm0
--| @auto forward
term all_elim ...          -- run this rule forward, before backward search

--| @auto eager
axiom rim ...              -- an invertible step, taken without alternatives
```

Each `@auto` line names exactly one mode — `forward`, `eager` (with an
optional priority), `bridge`, `cases`, or `trigger` (with a pattern);
anything else on that line is a compile error. The modes are *per line*, not
per rule: a rule may carry several `@auto` lines. One more mode,
`judgement`, goes on a term, not a rule: it marks the theory's turnstile
(see below).

Enrollment is **entirely manual** — there is no automatic classifier that
guesses which rules to promote. What the search does with a rule
unannotated follows from the rule's statement alone (see
[Implications applied ahead of time](#implications-applied-ahead-of-time)
and [Rules the goal does not determine](#rules-the-goal-does-not-determine)).
Annotating a rule never affects *validity* (every proposed line is still
re-checked); it only changes *what the search will try*.

### `@auto forward` — enrich the fact pool first

Put `@auto forward` on **elimination / destructor** rules: the ones that
*consume* a hypothesis and yield something smaller or more concrete —
universal instantiation, conjunction projections, and similar
"decreasing" rules. Before the backward search starts, the engine fires
these rules over your reference pool, deriving new facts and adding them
as extra references. In a theory with contexts it can also fire them, goal
by goal, over what the goal assumes (see
[`@auto trigger`](#auto-trigger-pattern--forward-rules-from-what-a-goal-assumes)).

**Family facts (the metavariable part).** A forward rule often can't fully
determine its own output. Universal instantiation is the standard case:

```mm0
--| @auto forward
axiom all_elim {x: nat} (g: ctx x) (t: nat x) (p: wff x):
  $ g ⊢ ∀ x p $ > $ g ⊢ [x/t] p $;
```

Fired forward on a fact `g ⊢ ∀ x p` from the pool, this wants to produce
the instance `g ⊢ [x/t] p` — but the witness `t` appears *only in the
output*, so nothing in the premise pins it. Rather than guess a value,
forward saturation leaves `t` as a **universal metavariable** and stores a
*family* fact: not "P at some particular `t`" but the schematic "P at every
`t`", standing in for all of its instances at once.

The metavariable is filled in later, by a **join**. When another forward
rule's premise needs `P` at a specific value that a known fact supplies,
it unifies against the family and reads off exactly the matching instance;
the meta is solved *at the point of use*, not guessed up front. Families
stay inside forward saturation: backward search takes only the derived
facts with no metavariable left, never a family. And because each layer
of saturation can join against the previous layer's families, forward
chaining composes buried witnesses that backward search would otherwise
have to invent from nothing. A forward rule that never joins
anything is simply inert — it wastes a little budget, it does not corrupt
anything.

Saturation runs until it derives nothing more. It has no limit on how many
steps a derivation takes, so a chain of twenty modus ponens steps through
the hypotheses is found as readily as a chain of two. What stops it is a
test on what each new fact *says*. A fact is kept when its statement
already occurs in the facts saturation started from: as a subformula of
one of them, as what a definition in one of them stands for, or as a
subformula under a quantifier taken at a term written in them (from
`∀ x (p x → q x)` and `p c`, the statement `q c`). A relation among terms
that were written occurs too: `a = c`, from `a = b` and `b = c`, is not a
new statement, where a connective over formulas (`p ∧ q`) is. A formula
here is anything of a `provable` sort, or of the sort a marked judgement
states (see [`@auto judgement`](#auto-judgement--say-what-the-turnstile-states)).
A fact that states
something else is kept too, but only ten such facts may follow one
another: the next fact on that derivation must state something that
occurs, and the count then starts again. So a rule that feeds its own new
results back to itself, such as an induction step applied to ever larger
terms, stops after ten rounds, where elimination steps through what was
written do not stop at all. The ten is `auto?`'s `new:` parameter:
`auto? (new: 1)` allows one such fact at a time, `auto? (new: 0)` none.

Forward saturation is charged to the same work budget as the rest of the
search. If the budget runs out during it, the miss report says that
forward saturation stopped before reaching a fixpoint.

### `@auto judgement` — say what the turnstile states

A theory with contexts states its theorems under one: `g ⊢ p` says that
`p` holds under `g`. Mark the term that does this, and name the arguments
that are the statement. Every other argument is context:

```mm0
--| @auto judgement p
term nd (g: ctx) (p: wff): wff;
infixl nd: $⊢$ prec 0;
```

The mark lets the search tell a premise that states something from one
that states nothing. Only a disjunction meets the premise `g ⊢ a ∨ b`.
Every fact meets the premise `g ⊢ a` while `a` is unknown, as every fact
meets the bare premise `a` of modus ponens in a theory without contexts.
A theory whose theorems are bare formulas needs no mark.

Forward saturation reads the mark too. Its test on what a fact says
(above) takes a fact `g ⊢ p` to state `p`, under a context that must be
made of assumptions already written. Without the mark the whole of
`g ⊢ p` is the statement, and that is seldom written anywhere. The mark
also tells the test which sort holds formulas when the judgement has a
sort of its own (`term nd (g: ctx) (p: wff): seq`).

The annotation takes one or more argument names, each once, none a bound
variable. A term may be marked whatever its sort.

### `@auto trigger PATTERN` — forward rules from what a goal assumes

In a theory with contexts, what a goal assumes is in no reference pool.
The goal `p , p → q ⊢ q` has no hypotheses: `p` and `p → q` are members
of its context, and it is the axiom rule that states them. Mark that
rule:

```mm0
--| @auto trigger (hyp a)
axiom ax (g: ctx) (a: wff): $ g , a ⊢ a $;
```

The mark goes on a rule with no premises. Its pattern is written in prefix
form over term names, the rule's binder names and `_`, which fits anything.
For each part of a goal the pattern fits, the forward rules start from the
rule at that part as well as from the pool. Here `hyp` is the coercion that
makes a context of a formula, so the pattern fits each assumption `a` of
the goal, and the rule gives `a ⊢ a`. A binder the pattern leaves out
takes the unit of its sort's `@acui` term (`g` above is the empty context),
so it must be of a sort that has one, and not a bound variable.

Each goal of the search then has, as facts, what follows by the forward
rules from the pool and from its own assumptions. A chain of modus ponens
steps through a context is one step of the search, and a goal reached by
discharging an assumption has what follows from that assumption too. The
facts of a set of assumptions are worked out once. When a goal's
assumptions include those of the goal it came from, saturation goes on
from that goal's facts and matches only what is new. A goal that still
holds an unknown gets no facts of its own; it keeps those of the goal above
it.

What the rule gives stands under one assumption, `a ⊢ a`. A forward rule
joins two such facts only if it merges their contexts:

```mm0
--| @auto forward
theorem imp_elim_m (g h: ctx) (a b: wff):
  $ g ⊢ a → b $ > $ h ⊢ a $ > $ g , h ⊢ b $;
```

A rule whose premises share one context (`g ⊢ a → b`, `g ⊢ a`) joins
facts that stand under the same assumptions only.
A fact that stands under some of a goal's assumptions closes the goal
through the theory's weakening rule, marked
[`@auto bridge`](#auto-bridge--apply-only-to-facts-already-in-hand).

A theory wants `@auto judgement` beside this mark. The test on what a fact
says takes `g ⊢ p` to state `p` only under the judgement mark; without it
nearly every fact that comes of an assumption states something new, and
saturation stops after ten of them.

The pattern must be an application, not a lone binder or `_`. A term's
arguments must be of the sorts the term takes, a binder named must be one
of the rule's, and where a term binds a variable the pattern has `_`.

### Implications applied ahead of time

Modus ponens, backward from a goal `b`, asks for `a → b` and `a` with
`a` unknown:

```mm0
axiom mp (a b: wff): $ a → b $ > $ a $ > $ b $;
axiom imp_elim (g h: ctx) (a b: wff): $ g ⊢ a → b $ > $ h ⊢ a $ > $ g , h ⊢ b $;
```

The premise `a` (or `h ⊢ a`) states nothing, and a search that starts on
it guesses. The search treats a premise that states nothing in two ways.

**Order.** Such a premise waits for a sibling premise that states
something about its unknown. A rule with such a premise also ranks
behind the rules whose premises the facts in hand fit.

**Combination.** A rule is *mp-like* when

- one premise states nothing, and the conclusion does not fix it;
- exactly one other premise states something and mentions that unknown
  (the *major* premise, `a → b`);
- the conclusion states less than the major does (`b` against `a → b`):
  it is smaller, and no unknown occurs in it more often;
- no binder is a bound variable.

The search applies an mp-like rule, before it starts, to every rule and
lemma whose conclusion fits the major. From a lemma `A → B` it gets the
rule "from `A`, conclude `B`", which a goal of the form `B` tries
directly. A lemma `A → B → C` gives "from `A` and `B`, conclude `C`".
The proof `auto?` writes applies the theory's own rules: modus ponens,
with the lemma as its major premise.

What a combination is used for follows from what it concludes:

- One that concludes a definite statement is a rule goals try. The
  exception is a combination with a premise that mentions a formula the
  conclusion does not fix (`A → B` and `B → C` giving `A → C`): that
  would be a cut on `B`, so the lemma is applied as written instead.
- One that concludes no definite statement and has one premise is an
  elimination: from `∀ x p` it gives `[t/x] p` for any `t`. The search
  applies it forward to the facts in hand, once, before it starts, and
  never at a goal. It stops as `@auto forward` rules do, and `new:`
  bounds it the same way.
- Any other is left out: a conclusion that states nothing over several
  premises is a case split.

Nothing here is annotated beyond `@auto judgement`: which rules are
mp-like, their major premises and the three uses follow from the rules'
statements.

### Rules the goal does not determine

No `@auto` annotation is needed to apply a rule whose conclusion leaves
some of its binders open. The witness `t` of existential introduction
appears only in the premise:

```mm0
--| @view {x: nat} (g: ctx x) (t: nat x) (p: wff x) (q: wff): $ g ⊢ q $ > $ g ⊢ ∃ x p $
--| @recover t q p x
axiom ex_intro {x: nat} (g: ctx x) (t: nat x) (p: wff x):
  $ g ⊢ [x/t] p $ > $ g ⊢ ∃ x p $;
```

The `@view` and `@recover` lines make `t` a **witness**: they say how to
read `t` back off the proved premise.

Backward from `g ⊢ ∃ x p`, the search leaves `t` as an **existential**
unknown in the sub-goal `g ⊢ [x/t] p` and fills it in when a later step
needs a particular term: a hypothesis, or the conclusion of the rule that
closes the sub-goal. A witness the finished proof still leaves open is
named from the sort's `@vars` pool. This is the mirror image of the
forward case: a forward rule leaves an undetermined binder as a
*universal* metavariable, a family standing for every instance; a
backward rule leaves it as an existential one, standing for some value
the proof has yet to pin down.

Any other open binder, one no `@view` recovers, is a **cut**: the middle
formula of a transitivity rule, the antecedent of modus ponens,
`or_elim`'s disjunction, or a term binder in a rule without a view
(`ex_intro` itself, with its two annotation lines removed). The role
comes from the annotations, not from the sort. A goal holding an
unchosen cut may be proved only by a fact, a rule with no premises, or a
rule whose conclusion fixes the cut; any other rule passes the cut on to
premises that only facts may close. The search invents no value for a
cut, so a rule like

```mm0
axiom or_elim (g h k: ctx) (a b c: wff):
  $ g ⊢ a ∨ b $ > $ h , a ⊢ c $ > $ k , b ⊢ c $ > $ g , h , k ⊢ c $;
```

case-splits on a disjunction already in hand rather than on every formula
it could guess. Only after that search has run out of proofs at every
depth does the core search once more without the limit, unless the call
asks for that from the start with `cuts: 1`. A rule like modus ponens,
whose cut is all that one of its premises states, is also applied ahead
of time to the lemmas that fit its other premise (see
[Implications applied ahead of time](#implications-applied-ahead-of-time)).

The rule of thumb for annotations is *forward ⟺ elimination*. The
mistake to avoid is `@auto forward` on an introduction rule: it just
manufactures family facts nothing will ever consume — inert, not harmful,
but wasted budget.

### `@auto eager [N]` — user-declared invertible rules

Some backward rules are **invertible**: their conclusion is provable *if
and only if* their premises are, so applying one backward is never a
guess — it is a "don't care" decomposition step, not a "don't know" choice
point. The one-sided sequent calculus is the model case: `⊢ (a → b), Δ`
holds exactly when `⊢ ¬a, b, Δ` does, so the `→`-introduction can fire
unconditionally. `@auto eager` lets a theory declare that discipline:

```mm0
--| @auto eager
axiom rim (d: ctx) (a b: wff):
  $ ⊢ (¬ a) , b , d $ > $ ⊢ (a → b) , d $;

--| @auto eager 2
axiom rand (d: ctx) (a b: wff):
  $ ⊢ a , d $ > $ ⊢ b , d $ > $ ⊢ (a ∧ b) , d $;
```

An eager rule gets three things:

1. **Scheduling.** Eager candidates are tried before the other rules,
   ordered by the optional priority `N` (1 = earliest, the default). The
   classic tableau discipline — close first, then non-branching rules,
   then branching ones, then witness rules — is spelled: closing rules
   unannotated (they already go first), the non-branching ladder
   `@auto eager`, the branching rules `@auto eager 2`, the witness rules
   unannotated. Splitting
   ranks above all of this: a rule whose conclusion splits the context
   between its premises (`g , h ⊢ …` with `g` and `h` bare) is tried after
   every rule that does not split it, eager or not.
2. **Commitment (the cut).** Once an eager candidate has actually applied
   — matched the goal and reached its subgoals — the search tries no
   further non-eager rules at that node: invertibility means that if the
   decomposition fails, the goal fails. All *eager* alternatives (other
   matching formulas, other eager rules, including ones that split the
   context) are still tried. For the same reason an eager rule's premises
   never keep the decomposed formula alongside its parts.
3. **Depth exemption.** Eager applications don't consume the `max_depth`
   budget. A proof that is a tall deterministic decomposition ladder plus
   one real choice point costs one depth level, not fifteen — which is
   what lets such theories run at the default depth. The global tick
   budget still applies, so a wrong annotation can waste time but can
   never diverge.

Because the engine cannot check invertibility, the keyword names the
*scheduling behavior you are requesting*, not a verified property, and
the search trusts it: an eager rule that is not invertible can make
`auto?` miss a proof it would otherwise find. One check is static: an
eager rule must be **invertible-shaped**, so every hypothesis binder has
to appear in the conclusion. A premise-only witness binder (an
existential-introduction `t`, a contraction rule like tait's `rex`) is
rejected at compile time — a depth-free self-feeding contraction would be
catastrophic. The one premise-only binder allowed is a fresh
eigenvariable: a bound binder `{y}` that no other binder may depend on
(`all_intro {x y} (g: ctx x) (p: wff x): g ⊢ [x/y] p > g ⊢ ∀ x p`). Every
value of it gives the same premise up to renaming, so the step chooses
nothing; search names it from the `@vars` pool, or after a ref that uses
it. A theory's own breadth benchmark (its hand proofs must stay
re-discoverable) is the practical check on the rest.

### `@auto bridge` — apply only to facts already in hand

Some structural rules are never worth *searching* through, only worth
*closing* with. Weakening is the model case:

```mm0
--| @auto bridge
axiom weak (g h: ctx) (a: wff): $ g ⊢ a $ > $ g , h ⊢ a $;
```

Applied backward as a generating step, `weak` has to choose which
members of the goal's context to forget, and with `n` members that is
`2^n` child searches, none of which can prove anything the goal's own
child search could not (every other rule's context binder absorbs the
extra members). What the rule is actually for is bridging a fact stated
for a smaller context — a hypothesis, an earlier line, a forward-derived
fact — to a goal in a larger one. `@auto bridge` declares exactly that:
the rule stays a backward candidate, but its premises are filled only
from the reference pool and the forward-derived facts, never by a
generated sub-proof. So `weak [#1]` closes a sub-goal `Γ , q ⊢ p` from a
hypothesis `Γ ⊢ p` at any depth, while the `2^n` forgetting searches are
gone. A bridge rule must have at least one hypothesis. A bridge is not
tried at a goal where no fact in hand could fill one of its premises, so
a bridge whose conclusion fits every goal, such as ex falso
(`g ⊢ ⊥ > g , h ⊢ c`), costs nothing where no fact states `⊥`.

This is the right annotation for a rule whose generated applications
would only ever reach proofs that pushing the rule down to the leaves
reaches too, which holds for weakening in a calculus whose other rules
are context-monotone. It pairs naturally with `@auto forward`: a fact the
forward pass derives in a small context (church's `betacv`, applied to
the theorem's hypotheses) is what the bridge carries into the larger
one. It is not a rule-shape the compiler infers: the theory declares it,
because the compiler cannot check admissibility. One known exception to
the pushing-down: a rule with a bound binder `{x}` cannot be applied to a
goal whose context mentions `x` (MM0's dependency condition counts every
occurrence, bound ones included), so a proof that must forget such a
member *before* applying that rule needs weakening as a generating step,
which a bridge rule no longer provides.

### `@auto cases` — split a goal into cases

A rule such as `or_elim` proves a goal by cases:

```mm0
--| @auto cases
axiom or_elim (g: ctx) (a b c: wff):
  $ g ⊢ a ∨ b $ > $ g , a ⊢ c $ > $ g , b ⊢ c $ > $ g ⊢ c $;
```

Its conclusion fits every goal. Unannotated, it is one more rule to try at
each of them, and each use takes a level of depth. But many splits leave
nothing to weigh up. Given `¬ a`, the case `a` of `a ∨ b` closes by
itself, and only `b` is left; `ex_elim` has only one case to begin with.
With `@auto cases` the search takes such a split as soon as it can.

It does so at a goal no eager rule applies to, before it tries the other
rules. A hypothesis, an axiom, a derived fact or a bridge rule must prove
the premise that says what the cases are of (`g ⊢ a ∨ b`), and all but one
of the cases must close by one of these too. The split then takes no
depth, and the search commits to it, as to an eager rule. When two or more
cases are left, the rule waits its turn as if it were unannotated.

The cases have to be of something the goal's assumptions or the facts in
hand say. An axiom or a lemma that holds in any context, such as
`g ⊢ ∃ x (x = x)`, would split every goal alike, so it splits none early.
An axiom such as `g , a ⊢ a`, whose context bears on what it states, may.

A fact is often stated in a smaller context than the goal's: an axiom may
give `a ⊢ a` and leave the rest to weakening. Mark weakening [`@auto
bridge`](#auto-bridge--apply-only-to-facts-already-in-hand) there, or few
splits will find what they need in hand.

Derived facts are where the mark does the most. Beside `@auto forward` and
[`@auto trigger`](#auto-trigger-pattern--forward-rules-from-what-a-goal-assumes),
a disjunction or an existential that follows from a goal's assumptions is
taken apart where it comes up, and what that adds to the assumptions gives
the forward rules more to go on.

This could go on for ever. From `∀ x ∃ y R x y`, each variable an existential
yields gives another existential. So a statement is split once on the way
to a goal, whatever its bound variables are called, and what follows only
from the cases of a split is not split in turn until the search has taken a
step that costs depth.

The rule concludes any statement at all, under a term marked [`@auto
judgement`](#auto-judgement--say-what-the-turnstile-states); one premise says
what the cases are of, and every other premise states the conclusion again
in one of the cases. The compiler checks this. Every case keeps the goal's
whole context. So a rule that divides it between the premises (`g , h ⊢ c`)
is taken early only where the context is a set, its `@acui` with the
idempotence law. A goal with a part still unknown is not split, and
`exact?` splits none.

As with `@auto eager`, the search trusts the theory that the step loses
nothing: that whatever the goal's assumptions prove, they still prove with
more added. A calculus with weakening has that.

## A worked example

Given a Hilbert-style theory with `ax_id`, `ax_mp`, and friends, and a
goal you'd otherwise prove in a few steps, you can write:

```text
imp_refl
--------
l1: $ a -> a $ by auto?
```

Open the code action on `l1`, accept **"Replace auto? with …"**, and the
line becomes a concrete application (its exact form depends on the
theory), which then compiles and verifies normally. If instead you only
needed to combine two facts already proved above:

```text
l3: $ b $ by exact?      -- finds e.g.  ax_mp (a := $ a $, b := $ b $) [l1, l2]
```

## Budgets and determinism

- **Every search is bounded.** `exact?` and `auto?` each run
  under a work budget (roughly a few seconds of calibrated work), so they
  always terminate. An `auto?` with `budget: 0` runs under a depth limit
  instead. A goal they can't crack within budget yields "no
  suggestion", not a hang; `exact?` offers whatever it found
  before the budget ran out. Very deep goals may approach the budget before
  giving up. Checking and trimming the proofs a search found run under a
  budget of the same size of their own.
- **Results are deterministic.** The same goal, theory, and reference
  pool always produce the same suggestions in the same order — the search
  does not depend on wall-clock timing or randomness. This is what makes
  its output reproducible and testable.
- **It is not global proof search.** `auto?` searches locally from the
  goal and the facts in scope; it does not consult a global database of
  every theorem ever proved, and it does not backtrack across your
  hand-written proof structure. Its power comes from the reference pool
  you've built up and from the `@auto` rules the theory has enrolled.

## Where to go deeper

The search implementation and its internal design (the search core, ACUI
context matching, forward saturation, the work-budget calibration) are documented for maintainers in
`src/frontend/tactic/ARCHITECTURE.md`. This user-facing document
deliberately stops at the boundary of *how you use it*; that file picks up
where it leaves off.
