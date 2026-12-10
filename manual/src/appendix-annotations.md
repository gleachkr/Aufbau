# Appendix: annotation reference

Annotations are `--|` comment lines immediately before a declaration. Each
annotation occupies exactly one line, and only one annotation is allowed per
line. In `.mm0` files they attach to the next statement; in `.auf` files they
may precede a `lemma` block or a proof-local `def`, giving the local rule or
term the same metadata as an ordinary assertion or term. A public definition's
body filler takes no annotations; they belong on its `.mm0` declaration.

A `--|` line that does not start with `@` is a *doc comment*. Doc lines and
annotations may be mixed in any order; consecutive doc lines form one
paragraph, and an empty `--|` line starts a new one. The doc comment is shown
when the declaration's name is hovered, and in completion lists. Backticks
mark code spans; other markdown is shown as written.

```text
--| Universal introduction. The eigenvariable `x` must not occur free in
--| the context `g`.
--| @freshen g x
axiom all_intro (g: ctx) {x: obj} (p: wff x):
  $ g ⊢ p $ > $ g ⊢ ∀ x p $;
```

This is the same doc-comment convention as mm0-rs, so tools that read MM0
files without Aufbau's annotations still show the text.

| Annotation | Attaches to | Purpose | Chapter |
|---|---|---|---|
| `@relation` | assertion | register an equivalence bundle for a sort | [Equality and normalization](equality-and-normalization.md) |
| `@rewrite` | assertion | enroll an oriented rewrite for the normalizer | [Equality and normalization](equality-and-normalization.md) |
| `@congr` | assertion | congruence rule for a constructor | [Equality and normalization](equality-and-normalization.md) |
| `@acui` | term | canonicalize a combiner (assoc/comm/unit/idem) | [Equality and normalization](equality-and-normalization.md) |
| `@conversion` | assertion or def | enroll an equation for `conversion?` | [Computation](computation.md) |
| `@compute` | assertion | enroll a directed computation rule for `conversion?` | [Computation](computation.md) |
| `@auto` | assertion or term | enroll a rule for `auto?` search; mark the theory's judgement | [Powering search](powering-search.md) |
| `@view` / `@recover` / `@abstract` | assertion | alternative surface shape + binder recovery | [Views and recovery](views-and-recovery.md) |
| `@vars` | sort | pool of on-demand proof variables | [Ergonomics](ergonomics.md) |
| `@fresh` / `@freshen` / `@alpha` | assertion | fresh-binder selection and alpha repair | [Ergonomics](ergonomics.md) |
| `@hole` | sort | hole token for that sort | [Holes](holes.md) |
| `@unknown` | sort | prefix of named unknowns shared across lines | [Holes](holes.md) |
| `@fallback` | assertion | retry a failed application with another rule | [Ergonomics](ergonomics.md) |

## Equality and normalization

### `@relation`

```text
--| @relation SORT REL REFL TRANS SYMM TRANSPORT
```

The fields name the sort, relation term, and its reflexivity, transitivity,
symmetry, and transport rules, in that order. `_` marks a missing transport
member: a sort whose terms are not facts, such as `nat`, needs none, but on a
provable sort no fact can then be converted (`MissingTransport`). The declarative annotation may sit on any assertion; by convention it
sits on the reflexivity axiom. Each member must have exactly the shape the
compiler cites it at, binders in this order: `(a): rel a a`,
`(a b c): rel a b > rel b c > rel a c`, `(a b): rel a b > rel b a`, and
`(a b): rel a b > a > b`. Hypotheses are rule-form (`>`, not object-level
implications) and no binder is bound. Members may be declared after the
annotation, but a name no statement declares is an error at the annotation.

```text
--| @relation wff bi biid bitr bisym mpbi
--| @relation nat nat_eq nat_eq_refl nat_eq_trans nat_eq_sym _
```

The members may instead state the relation in a *frame*, such as a context:
`(G) (a): G ⊢ rel a a`, with every statement of every member in the same
frame at the same `G`. The transport member is then
`G ⊢ rel a b > G ⊢ a > G ⊢ b`, and exists only when the frame holds a
statement of the relation's sort. A relation in a frame is used by
`conversion?` only; normalization uses bare relations. A sort has at most
one bare `@relation` and one in each frame.

### `@rewrite`

```text
--| @rewrite
```

No arguments. The associated assertion's conclusion must be `rel lhs rhs`
with `rel` the `@relation` of its sort, declared earlier, and the assertion
has no hypotheses. `lhs` is not a bare variable. The rule is indexed by the
head term of `lhs` and applied left to right during normalization. Rules
with the same head are tried in declaration order; the first matching rule
applies.

### `@congr`

```text
--| @congr
```

No arguments. Registers an assertion as the congruence rule for the head
term of its conclusion, letting normalization rewrite inside that
constructor. Binders must pair up as `old new` for each regular argument
(bound arguments appear once), and the conclusion must relate the two
applications. A rule stated in the frame of a `@relation`, with every premise
in that frame at the same parameters, is a congruence for `conversion?` in
that frame; a term may have one of these beside its bare rule.

### `@acui`

```text
--| @acui ASSOC COMM UNIT IDEM
```

Applied to a `term` declaration (the combiner). The four positions name the
associativity axiom, commutativity axiom, unit *term*, and idempotence
axiom; `_` marks an absent law, and the trailing `IDEM` may be omitted.
Arguments of the combiner are flattened, units dropped, sorted (when
commutative), deduplicated (when idempotent), and rebuilt, with a relation
proof emitted during `.auf` compilation for every step. Requires a `@relation`
for the result sort and a `@congr` rule for the combiner. The combiner takes
two arguments of its result sort and the unit is a constant of that sort. With
`∘` the combiner, the laws must be exactly `(a b c): rel ((a ∘ b) ∘ c) (a ∘ (b
∘ c))`, `(a b): rel (a ∘ b) (b ∘ a)`, and `(a): rel (a ∘ a) a`. The laws may
be declared after the annotation; a law no statement declares is an error at
the annotation.

```text
--| @acui ctx_assoc ctx_comm emp ctx_idem
term join (g h: ctx): ctx;
```

## Computation

### `@conversion` on an assertion

```text
--| @conversion ltr|rtl|both|comm|assoc|alpha
```

Registers an equation `rel lhs rhs` for saturation in `conversion?`. `ltr`,
`rtl`, and `both` select the direction of matching. A rule may have
hypotheses, which must already be established in the e-graph before it
applies. The matched side must determine every binder used in the other side
or in a hypothesis. The equation may stand in the frame of a `@relation`,
with every hypothesis in the same frame at the same parameters.

`comm` and `assoc` identify commutativity and associativity laws. With both
annotations and a `@congr` rule, search represents nested applications as
multisets rather than exploring each ordering and grouping.

`alpha` registers a renaming equation such as `rel (all x p) (all y (sb x y
p))`. Search applies it between existing expressions with the same binding
constructor, taking the new binder from the other expression. The
substitution rules needed to reduce the renamed body must also be registered
for conversion. Nested renaming proceeds from the outside inward and needs
substitution rules that move under each relevant binder, such as `sb x a
(all y p)` to `all y (sb x a p)`.

A rule cannot carry both `@conversion` and `@compute`.

### `@conversion hypothesis` and `@conversion weaken`

```text
--| @conversion hypothesis
axiom ax (G: ctx) (p: wff): $ G , p ⊢ p $;
--| @conversion weaken
axiom weaken (G H: ctx) (p: wff): $ G ⊢ p $ > $ G , H ⊢ p $;
```

Mark the rules that give `conversion?` the facts of a context, for goals
stated in the frame of a `@relation`. With `hypothesis`, each member of the
goal's context is a fact, and a member that is an equation joins its two
sides. With `weaken`, a line stated at fewer members than the goal's context
can be cited. Both are optional, and may be declared before the `@relation`
whose frame they serve; the term joining the context must be an `@acui`
combiner. A rule with this shape in no relation's frame gets a warning.
Lines stated at the goal's own context are used without either, in whatever
order the context is written.

### `@conversion` on a definition

```text
--| @conversion fold|unfold|both
```

Enrolls the definition's own equation for `conversion?`: `fold` replaces an
instance of the body with the defined term; `unfold` replaces the defined
term with its body. Unannotated definitions are invisible to `conversion?`.
A definition with hidden dummy binders may enroll `fold` only. (Ordinary
transparent-def unfolding during line checking needs no annotation at all.)

### `@compute`

```text
--| @compute ltr|rtl
```

Registers a hypothesis-free equation for directed computation in
`conversion?`, bare or in the frame of a `@relation`. Rules apply in declaration order rather than by general
saturation. The annotation does not guarantee termination. This is the
appropriate enrollment for recursion equations and arithmetic tables; see
the evaluation examples in [Computation](computation.md) and [The lambda
calculus](lambda-calculus.md).

## Search

### `@auto`

```text
--| @auto forward
--| @auto eager      -- optionally: @auto eager N
--| @auto bridge
--| @auto cases
--| @auto trigger (hyp a)
```

One mode per line; a rule may carry several lines. Search applies every
rule backward; `forward` also runs the rule over the reference pool as part of 
the saturation phase that occurs before backward search.

`eager` marks a rule as invertible. Search tries it first, commits to it
once applied, and does not count its applications toward the depth limit.
The optional priority `N` is at least 1, defaults to 1, and runs earlier
when smaller. An eager rule that splits the context between its premises
is still tried after every rule that does not. The compiler checks that 
premises use only binders present in the conclusion, but cannot verify 
invertibility; a rule marked eager that is not invertible can make search miss 
proofs.

`bridge` keeps the rule as a backward candidate but fills its premises
only from the reference pool and forward-derived facts. This is intended to 
accommodate weakening and similar rules , where a generating application would 
enumerate every subset of the context. A bridge rule must have a hypothesis.

`cases` marks a rule that proves a goal by cases, such as the elimination
rules for `∨` and `∃`. Its conclusion is an arbitrary statement of an
`@auto judgement` term, one premise says what the cases are of, and every
other premise states the conclusion again in one case. Search applies the
rule early, at no cost in depth, when the first premise is already in hand
and at most one case is left to prove. If the rule divides its context
between the premises, that context must be a set.

`trigger` goes on a rule with no premises and takes a pattern in prefix
form over term names, the rule's binder names and `_`. For each part of a
goal the pattern fits, forward saturation at that goal also starts from
the rule at that part, with each binder the pattern leaves out at the unit
of its sort's `@acui` term. The pattern is an application; a binder it
names is of the sort the term takes there, and a bound argument of a term
takes `_`.

One mode annotates a term:

```text
--| @auto judgement p
term nd (g: ctx) (p: wff): wff;
```

`judgement` marks a term that states its named arguments under the
others, as `g ⊢ p` states `p` under the context `g`. It names one or more
arguments, each once, none a bound variable. Search reads a premise that
is the judgement over unknown statements as stating nothing: it proves
such a premise last, and it applies a rule like modus ponens ahead of
time to the lemmas that fit its major premise. A theory without contexts
needs no mark.

More details are available in [Powering search](powering-search.md).

## Views and binder recovery

### `@view`

```text
--| @view BINDERS : $ HYP $ > ... > $ CONCLUSION $
```

A theorem-like signature, on one line, declaring an alternative surface
shape for the rule: binders in the usual `(a: s)` / `{x: s}` forms,
hypotheses and conclusion separated by `>`. Binders whose names match rule
arguments map back to the rule arguments; the rest are phantom, view-local
slots. At most one `@view` may appear on a rule.

### `@recover`

```text
--| @recover TARGET SOURCE PATTERN HOLE
```

Four view-binder names; must follow the `@view` it refines. Walks `SOURCE`
and `PATTERN` in parallel and, where `PATTERN` reaches the resolved `HOLE`,
reads the corresponding `SOURCE` subtree off as the value of `TARGET`.

### `@abstract`

```text
--| @abstract TARGET LEFT RIGHT HOLE LEFT-PLUG RIGHT-PLUG
```

Four view-binder names and two plugs; must follow a `@view`. Each plug is
a view-binder name or a `$ … $` pattern over the view binders. Recovers a
surrounding expression, or *context*, with one variable marking replacement
positions. It compares `LEFT` and `RIGHT`, replaces each occurrence of the
plug pair with `HOLE`, and assigns the result to `TARGET`; binders solved by
a pattern are assigned as well. Several `@recover` and `@abstract` lines may
follow one `@view`; they run to a fixed point.

## Variables, freshness, and repair

### `@vars`

```text
--| @vars TOKEN TOKEN ...
sort obj;
```

On a sort declaration. Declares a pool of variable names that proofs may use
on demand. These variables are used by `@fresh`, `@freshen`, backward-search
witness invention, and hidden-dummy matching. Multiple `@vars` lines
accumulate. Not allowed on `strict` or `free` sorts.

### `@fresh`

```text
--| @fresh BINDER
```

`BINDER` is a *bound* binder of the rule. When the binder is omitted at a
citation, the compiler selects a variable from the binder sort's `@vars`
pool (preferring one that does not occur in the goal) before inference runs.
An explicit binding always overrides it.

### `@freshen`

```text
--| @freshen TARGET-ARG BLOCKER-BINDER
```

`TARGET-ARG` is a regular argument and `BLOCKER-BINDER` is a bound binder of
the rule. Marks the pair as eligible for alpha-renaming repair when a
dependency (capture) check blocks the application; the repair renames the
blocker inside the target via a matching `@alpha` rule and a `@vars` pool
variable.

### `@alpha`

```text
--| @alpha OLD NEW
axiom all_alpha {x y: obj} (p: wff x): $ ∀ x p ↔ ∀ y ([x/y] p) $;
```

`OLD` and `NEW` are bound binders of the same sort on a hypothesis-free rule
concluding with the operand sort's `@relation`. Registers the rule as the alpha-renaming lemma for its head term,
consumed only by the `@freshen` repair path. No other argument may depend on
`NEW`, or renaming captures it: declare the body as `(p: wff x)`, not
`(p: wff x y)`. The compiler does not check this.

## Holes and fallbacks

### `@hole`

```text
--| @hole TOKEN
provable sort wff;
```

Occurs on a sort declaration, at most one per sort. Registers `TOKEN` as the
hole marker for that sort: each occurrence in proof math is a fresh,
independent hole that inference must solve. See [Holes](holes.md).

### `@unknown`

```text
--| @unknown PREFIX
provable sort wff;
```

Occurs on a sort declaration, at most one per sort. A math token that
starts with `PREFIX` and is longer than it is a named unknown of that sort
(`?a`): every occurrence in one proof, in a statement or an explicit
binding, stands for the same expression, which any line may fix. No other math token may start with `PREFIX`. See
`docs/holes.md` in the repository.

### `@fallback`

```text
--| @fallback RULE
```

`RULE` names an earlier rule. At most one `@fallback` may appear on a rule. If
the annotated rule's application fails, the compiler retries the entire
application with the named rule and follows fallback chains recursively. A
theory can therefore expose one name for a family of rule variants.
