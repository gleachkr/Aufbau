# Tactic and search architecture

`src/frontend/tactic/` (this directory) and `src/frontend/tactics/` are the **proof search** behind `exact?`, `auto?` and
`conversion?`, and the rule probe behind an open goal's actions. Given a goal and the ambient theory it produces candidate
`RuleApplication`s (source-proof lines) that, when checked, close the goal. It
is untrusted frontend automation: every suggestion is re-validated by the
checker, so a bug here yields a rejected or missing suggestion, never an
unsound proof.

The code is in two parts. `tactic/` is the framework: the tactic API
(`api.zig`), the call at a source offset (`source.zig`), the landing of
what a tactic returns (`source/land.zig`), an open goal's rule probe, and
the matching and indexing support a tactic may use. `tactics/` holds the
providers, one file and one directory each: `tactics/search.zig` (`exact?`,
`auto?`, `@auto`), `tactics/conversion.zig` (`conversion?`,
`@conversion`, `@compute`) and `tactics/lua.zig` (the tactics of a theory's
scripts). The framework imports no provider.
`tactics.zig` lists the providers of the build, which `-Dproviders=a,b`
selects (default: all; empty: none); a provider left out is not compiled,
its markers are unknown tactics and its annotations unknown annotations. A
provider's tests run only in a build that has it.

This file is the map. `exact?` and `auto?` run the search core (`tactics/search/core/`);
an open goal probes rules one at a time; `conversion?` is a separate e-graph
engine. The largest modules are `tactics/search/core/prover.zig`, `tactics/search/core/terms.zig`,
`egraph.zig`, `tactics/conversion/egraph/explain.zig` and `tactics/conversion/lowerer.zig`. The core's
files carry their design in their header comments; read those before
changing it.

Checker validation here means frontend elaboration, not trusted MM0/MMB
verification. Complete generated proofs still need the trusted verifier;
a search result or successful compilation alone is not that guarantee.

`src/frontend/inference_solver.zig` is a *different* engine (last-resort
omitted-binder inference for a single rule application); it is not part of this
subsystem.

## Entry points

A search marker is any `name?` (`proof_script.isSearchPlaceholderRuleName`).
Which names are tactics is a run-time table: `api.zig` defines `Tactic`
(marker, completion text, parameter specs, `run`), `Provider` (a module that
registers tactics) and `Registry`; `tactics.zig` lists the providers
compiled in. `source.zig:suggestionsAtSourceOffset` builds the call's `Site`
(theory, replayed lines, goal, inline expectation), looks the marker up and
calls the tactic's `run`. A host passes its registry in
`SourceSuggestionOptions.tactics`; null stands for the built-in providers.
The completion list, the placeholder notices and parameter validation read
the same registry.

A tactic writes no proof text. It returns an `Outcome`: the proofs it
found as `Fragment`s (new lines, each a label, a term and a rule
application, and the application or cited fact that replaces the marker),
how the search ended should none be offered, and the parameters a retry
would raise. `source/land.zig:land` turns fragments into edits, the first
that check, up to the host's limit. It steps a fragment's new lines through
the checker's own walk of the block (`Check.LineWalk.step`, taken back by
`rewind`), checks the marker's line with the fragment in the marker's
place, trims the bindings (below) and renders the text. Nothing a tactic
returns is offered unchecked. A tactic picks the labels of its new lines
(`ProofScript.FreshLabels`); bindings on a new line are not trimmed. A
fragment may stand for the line's whole application in place of the marker
(`Fragment.whole_line`): the edit then replaces everything after `by`. But
when what the fragment has in the marker's place checks there, in the line as
it is written, `land` offers that alone (`slotPart`).

Written `name!` the tactic is called by the checker instead: `call.zig` runs
it on a copy of the walk and hands the line back with the proof in place
(`land.zig` `first`), for the line's own check to judge. `indexes.zig` holds
what a tactic wants to find facts and rules by. The top-level
`ARCHITECTURE.md` describes both, and the scripts.

A proof found for a line whose statement has holes fills them as that line
needs, and a line that cites it may need them otherwise. `land` keeps such
a suggestion only when the rest of the proof still checks with it
(`src/frontend/tactic/source/proof_fit.zig` `Fit`: no line fails that
checked before). A tactic whose search can go on past a proof asks the same
question as it finds each (`src/frontend/tactic/source/land.zig` `Fitting`,
the core's `Request.accept`), so a proof that is turned back does not end
the search.

A provider also registers the annotation directives that feed its tactics
(`tactic.Directive`): `@auto` for the search provider (`auto_rules.zig`),
`@conversion` and `@compute` for the conversion provider
(`tactics/conversion/rules.zig`). Every walk of a theory reads them, compile
included (`metadata.zig`), so a bad one is a compile error; an annotation
no provider registered is unknown and warns. What a directive records lives
in the theory, one state per provider (`tactic.States`, held as
`TheoryState.provider_states` and copied with the rewrite registry when a
failed declaration is undone); a tactic finds its own through
`Context.provider_states`. The theory is built with the host's registry
(`CompilerContext.tactics`, or the fixture's argument), the same one the
marker is looked up in.

`SourceSuggestionOptions` holds nothing of any one tactic. A tactic's
settings reach it as parameters (`Site.params`: the host's
`param_defaults` for it, then the marker's own) or through the provider
the host registered: `tactics.search.provider(&config)` takes a `CoreConfig`
(`GenerateOptions`, `SearchCounters`). What a search cost comes back in
`SourceSuggestions.cost`. The bench and the search tests, which tune and
observe the core search, call `tactics.search.suggestionsTuned`, which registers
a configured search provider for the one call.

All the entry points live behind `root.zig`. They share
`SearchSession` (`session.zig`), which lazily builds and caches the rule
index, the reference pool and the ref index, so repeated queries in one
theorem amortize.

- **`exact?`** → `entry.zig:exactTopLevel`. One step of the search core
  (`tactics/search/core/root.zig`, `Request.one_step`): any rule at the root, its premises
  closed by facts (the *reference pool*) or by rules with no premises. Every
  proof is collected (`Request.collect`) and ranked: fewest nested steps
  first, then by rule declaration order, then fewer premises. An inline
  slot whose goal the rest of its line leaves open is searched with its
  whole line, as `auto?`'s is (below): the line's application is the plan,
  its `exact?` slots the holes, each filled in one step, and the proofs are
  ranked by what fills the marker's own slot (`entry.LinePlan`). The plan's
  shares hold the slot's open context to what the line's conclusion leaves
  it, so a proof the line would turn down is never proposed. A proof whose
  slot a reference fills is left to the direct pass, which offers it for
  the slot alone.
- **An open goal `?`** → `apply.zig`: the rules whose conclusion matches
  the goal (`rule_index.zig` pre-filter, relation transports screened out),
  each probed against the checker (`Check.probeRuleConclusion`) and ranked by
  `rank.zig`; `source/open_goal.zig` turns each into an edit. The completion
  filter (`apply_at_offset`) runs the same probe at an ordinary rule name.
- **`auto?`** → `entry.zig:generateTopLevel`. The search core on a concrete
  or holey goal, after the call's setup (see "The search core" below). A
  concrete inline slot goal is searched the same way. An inline slot whose
  goal still has unknowns, or one beside such a slot, is searched with its
  whole line (`src/frontend/tactics/search.zig` `lineOutline`), and so is
  one whose goal the core declines for a variable a definition hides
  (`types.CoreDeclined.hidden_variable`), once no reference fills it: the line's
  application is the search's plan (below), its `auto?` slots the plan's
  holes, and the proof found stands for the application. A line that holds another marker, a `?`
  or a binding with a hole is not searched whole, and the slot is
  searched alone, one step deep.
- **`conversion?`** → `conversion.zig:run` (below).

The core's close-out renders every binder the search chose (witnesses,
eigenvariable names, shares) as an explicit binding, so the checker never has
to re-derive a choice (`tactics/search/core/root.zig` `CloseOut`). The suggestion text is a
separate matter: `source/trim.zig:trimBindings` keeps only the bindings the
checker cannot infer. It tries the suggestion with no bindings first. Failing
that, it checks the line with every binding withheld behind a `BindingOracle`
(`compiler/context.zig`), and the checker (`check/apply.zig`) takes from it
what it needs:

- where an application's inference fails, or lands on something other than
  the search's value up to ACUI, the search's values, less each one
  inference still reproduces;
- where an inline sub-proof fails on the hint its parent gave it, the
  parent's binders that the sub-proof's premise mentions and the goal leaves
  open (failing that, all it mentions; failing that, all);
- where an inline sub-proof checks against a weak hint but proves something
  other than its parent's premise (the premise mismatches, or the parent's
  inference fails even with every value supplied), the binders that premise
  mentions, supplied up front from then on; when the parent's inference
  failed and that forces nothing new, the bindings of the nearest level of
  sub-proofs below (the check reruns, forcing more each time, if it already
  failed).

The bindings taken are kept, and one more check validates the result. A
binder the source states can change how the checker reads the line (it
decides which hints an inline sub-proof gets), so if that check fails the
oracle checks again with the kept bindings stated, keeping whatever more it
takes. Forcing and the widest retry over-approximate, so each binding they
supplied is then dropped if the line still checks without it (one check
each; the other paths cost none). Should an oracle check fail, the
suggestion is offered untrimmed and counted in `Cost.untrimmed`;
the bench, and tests that go through the `tests/helpers.zig` calls, fail on
any, so every corpus line must trim.
Trimming costs checker runs per surfaced suggestion only, never search ticks
(`Cost.trim_ns` times it, and the bench's `-v` rows print it as
`trim=`), and cannot change what is found.

**Holey goals (type inference).** A line whose assertion has proof holes
(`g ⊢ t : _ty`) reaches `generateTopLevel` as `Goal.holey`. Each hole is a
hole wvar (`tactics/search/core/wvars.zig`) that the proof fills, and the close-out
validates against the line as written, holes and all.

## The search core

`entry.zig` sets up one call on a clone of the theorem:

1. when the theory has `@auto forward` rules, bounded forward saturation
   over the ref pool (`saturateForward`); a theory that also has an
   `@auto trigger` rule leaves this to the core, which saturates goal by
   goal (`core.Request.seed`, below);
2. `runCore`: `core.run`, recording how it ended (`SearchCounters.core_ran`,
   `core_end`, `gen_last_depth`), and copying a found proof out of the
   core's transient state (`cloneApplication`).

`core.run` (`tactics/search/core/root.zig`) works in a further clone, discarded at the end.
It abstains on a goal outside what it searches (`Result.abstained`, with the
reason, `types.CoreDeclined`, which the miss report gives through
`SearchCounters.core_declined`), builds
the rule catalog (`tactics/search/core/catalog.zig`) and the facts (pool refs, plus the
derived facts that have sources and hold no universal meta, each standing
for its recipe), then:

- tries the proofs of one step first (`Prover.one_step`); `exact?` stops
  there;
- deepens from depth 1. With no `depth:` it goes on until the budget runs
  out or a pass cuts no goal at the limit (`Prover.depth_cut`);
  `GenerateOptions.coreDepth` gives `default_depth` (6) only to a call with
  neither a depth nor a budget;
- when a pass runs out of alternatives without cutting a goal short, runs
  once more from depth 1 without the limits on passed cuts
  (`Prover.relaxed`), and only then reports the goal exhausted.

The prover (`tactics/search/core/prover.zig`) keeps one agenda of open goals,
one stack of the choices it can go back to and one proof record. The search
is a loop over them (`Prover.search`), so what a long proof has open is on
the heap, not on the call stack. A goal is tried with the
facts that state it and the closers, then the safe rules, and only when no
safe rule applies, the case splits that leave one case to prove (`@auto
cases` below) and then the unsafe rules one depth lower. A goal with an
`@rewrite` normal form is tried in that form too, and one headed by a
definition with the rules for each head its unfoldings reach. The finished
record is rendered with every binding explicit and checked once
(`candidate.probe`): the checker stays the only authority on what the core
returns.

**Facts per goal.** With `Request.seed` set, the facts are a goal's own
(`Goal.facts`, a `prover.FactSet`), given by `root.Seeder` when the goal is
expanded (`Prover.seeder`). A goal with an unbound wvar that is no
eigenvariable keeps the set of the goal above it. Otherwise the seeder reads
the goal's seeds off it: each `@auto trigger` pattern of a rule, matched at
every subterm (`auto_rules.Pattern.matches`), gives the rule instance with
the binders the pattern leaves out at their sort's ACUI unit. One state is
kept per set of seeds (`Seeder.by_seeds`), holding a `forward.Saturator`: a
copy (`fork`) of the state of the goal above when that one's seeds are among
this goal's, else of the pool's, taken further with the new seeds
(`extend`). Its ground derived facts become core facts as proof nodes
(`Fact.proof = .derived`), so the close-out names any eigenvariable in them,
and any hidden variable of a definition the pass unfolded, which the nodes
hold as a placeholder until then (`CloseOut.withBoundNames`);
a seed is a derived fact with no sources and is no core fact. The time is
counted in `SearchCounters.seed_ticks`, the sets in `seeded_contexts`.

Rule roles and the binders a conclusion leaves open (γ/δ witnesses read off a
`@view`/`@recover`, cuts, shares, `@abstract` views) are defined in
`tactics/search/core/catalog.zig`'s header. The catalog leaves out rules with `@fresh`
variables and bare-binder conclusions of a bound binder or of a view rule.
A relation's transport (`mpbi`) is in the catalog, but the search takes no
step with it of its own (`Rule.written_only`).

The catalog also holds **combined rules** (`tactics/search/core/combined.zig`).
What a template states is read off the theory's `@auto judgement`
(`combined.Reading`): a bare unknown states nothing, and neither does a
declared judgement whose statement arguments are all unknowns (`g ⊢ ?a`).
A rule is like modus ponens when one premise states nothing and the
conclusion does not fix it, exactly one other premise (the major) states
something and holds that unknown, no binder is bound, and the conclusion
states less than the major (`Reading.majorOf`, `statesLess`). Such a rule
is applied ahead of time at its major to every plain rule whose conclusion
fits, and to the results in turn (`combined.add`); the size test is what
ends the chain. A combined rule whose conclusion states something is a rule
goals try, unless one of its premises holds a statement binder the
conclusion does not fix (that would be a cut the lemma as written already
offers). One whose conclusion states nothing over a single premise that
states something is a forward rule (`Catalog.forward`):
`root.forwardFacts` applies these to the facts once before the search,
stopping by the test in `forward_occurs.zig`, and each use of a derived
fact takes a fresh copy of its open wvars (`Prover.freshCopy`). Any other
is dropped. A step by a combined rule is recorded as the rules it is made
of (`Combined.layers` and `slots`, `Prover.combinedNodes`), so the checker
sees the theory's own rules. The catalog, and so the combining, is built
for each search.

Among a rule's premises, one that states nothing is proved after a sibling
that states something and holds one of its unknowns (`orderPremises`), and
it counts as open when the prover scores a goal's rule alternatives.

A goal may come with a plan (`Request.outline`, the prover's `Plan`): the
rule a line writes, the bindings it writes, the facts it cites, and a hole
for each slot left to the search. A planned goal takes only its rule or its
fact. It has no memo and no depth charge, and it is no cell of its
premises' path, so the search below a hole starts as from a root. The
binders its rule leaves open are hole wvars: the line asks for their
values, so a rule may fix them. A hole holding one that the rule's
`@abstract` walk reads is closed by a fact only (`Goal.read`): the walk
ties it to the goal after the fact, so a search for the hole would look
for any theorem at all. The core abstains when it cannot apply the
written rule.

A step that introduces an eigenvariable for a bound binder raises the
level of the goal's wvars in the arguments that depend on that binder
(`Prover.openToEigens`), so a line's context hole may hold the variable
where the rule lets the context depend on it. A wvar older than another
eigenvariable of the branch (`WVars.live`) keeps its level.

### Memos

Every memo lives for one `core.run`, in one interner, so raw `ExprId`s are
stable across it and canonical bag order (`ExprId` order) is too
(`tactics/search/core/terms.zig`). Failures at a depth and W9 successes are memoized under
the goal when it is ground and under its `tactics/search/core/keys.zig` key, up to renaming
its witness variables, when not; goals holding shares are keyed with their
splits (`sharedKey`); exact proof sets of a goal's own witness variables are
kept as `Answers`. A remembered proof that holds no witness variable is
kept once: its goal's record becomes the kept copy, and a proof it is part
of points at it where it would copy another (`Node.kept`). The deepening
after the one-step pass, and the relaxed run, each start without the memos
made before them (`Prover.forget`), which held only under the limits then
in force. The prover header gives the conditions under which each is written; any new memo
must hold for the whole run or say why it does not.

### How a miss is classified (`miss.zig`)

`miss.MissReport` reads a failed search's counters once; `source/report.zig`'s
status and detail, the retry code action, and the bench's miss causes all use
it. A miss is *truncated* when a limit cut it short: the global budget, the
nesting or memory guard (`CoreEnd.nesting`, `CoreEnd.memory`), or the budget running out during forward saturation
(`SearchCounters.forward_saturation_exhausted`). A truncated miss reports
`budget_exhausted` status; only an untruncated one reads as a miss.

`core_depth_done` is derived from `core_end`: the last depth started when the
core stopped at its depth limit, one less otherwise. When the call set a
`depth:` and the core searched every depth below it
(`searchedBelowDepthLimit`), or nothing cut the miss short, `miss.retryFor`
raises depth by 2. It doubles every limit that was hit and the budget with
them, and returns null when nothing can help: a guard stopped a search
that had lifted its limits on a passed cut, the
core never ran (`exact?`, or an `auto?` the core abstained on), the core
exhausted its space (`CoreEnd.exhausted`), or every hit limit is already at
its maximum.

Before any of that, a search the budget or the nesting guard stopped
before it lifted those limits (`SearchCounters.core_relaxed`) is retried
without them at the same budget, `cuts: 1` (`GenerateOptions.relaxed`,
`core.Request.relaxed`). A search that started without them and missed
gets the retry above with `cuts: 0`. So the retries alternate, and the
cheap one comes first; `tactics/search/miss.zig` gives the measurement.

### The cost-weighted per-call budget (`GlobalBudget`)

`GenerateOptions.global_budget` (default 2.3e9, null = off; the `budget:`
parameter in units of 1e9) caps the whole call, forward saturation and the
core; `exact?` and the open-goal probe draw from the same kind of budget. The unit is
*weighted work ticks*: deterministic, machine-independent op counts
(`expr.zig` threadlocals) with wall-calibrated weights (`types.zig`): intern
probe levels (one per copy-on-write base-chain hop), def-eq symbolic-node
allocations, non-interning tree-walk node visits, a fixed charge per
`spendCandidate` (the clone and setup overhead of one checker attempt), and
the core's own comparisons, matcher steps, walks, resolves and bag members
read, which add their weights to `work_ticks_core` directly. Units ≈ ns of calibrated wall, so the default
reads as "≈2.3 s of work".

The budget is checked at each goal the core expands (`Prover.charge`) and at
each `spendCandidate` (the core's close-out probe, each rule probe, each
pool ref tried in an inline slot); exhaustion unwinds as
`error.SearchBudgetExhausted`. A check of a proof found against the rest of
its proof (`Request.accept`) is charged a candidate for each line of the
block, on top of the ticks its work counts. The one sub-candidate poll is
the inference
solver's (`expr.zig` `WorkBudget`). `exact?` and the rule probe stop there
with what they have found. The budget is the search's alone
(`source.zig` `SearchBudget`). Checking and trimming the fragments found
draws on a second budget, the host's `work_budget` (`source/land.zig`), so
a search that spent its own still has its results checked.

The default is set by latency, not by the corpus's most expensive proof: a
few proofs cost more and need a raised `budget:`, which the miss report
suggests. Calibrate with
`bench-search --frontier=depth --verbose --global-budget=0` (per-run
`t=…M (i=… s=… sh=… tc=…)` columns) and refit the weights if the engine's
cost profile shifts.

## Conversion-search entry point

**`conversion?`** is a separate engine (`conversion.zig:run`, dispatched
from `source.zig` like the others). It does *not* share the core.
It saturates an e-graph (`egraph.zig`) over `@conversion`-enrolled rewrites
plus the pool's local ground equations, asks whether the goal's two sides
land in one class, and lowers the explanation to ordinary proof lines
(`tactics/conversion/lowerer.zig`). AC
operators declared via `@conversion assoc`/`comm` role tokens are absorbed
into the e-graph's bag-node interning instead of being enrolled as rules.
A stored bag node's member multiset is stable for life: when a member class
later denotes a same-head bag, rebuild mints the flattened form as a twin
node behind a `.splice` explanation edge rather than re-splicing in place —
explanation edges render against the shapes recorded at union time, and the
lowering crosses the twin with a pure AC re-tree (`.ac_flatten` step). The
same pair is minted at intern time when the canonical splice dissolves a
member class that also carries other structure (a leaf, an application, or a
bag of another head): the nested node is stored beside the flat one so
patterns and rule targets keep the member-level view, while a pure AC
regrouping still interns to the single flat node (`EGraph.nestedView`). The
matcher has the dual move: a structured pattern member that finds no member
of a bag may claim a sub-multiset of its members covering a same-head bag
of such a mixed class (`EGraph.assignSubBagMember`, candidates from the
graph's own bags), and the union then anchors on the regrouped twin the
claim folds the node back into (`EGraph.regroupTwin`) — a node the intern
would have kept had the class held that structure when the bag was seeded.
A node and its splice twins are one redex in different groupings, so the
`@compute` fold ledger is keyed by twin component (`EGraph.twinRoot`): the
node that fires consumes its twins with it, and a twin only fires a redex
its node cannot see (the expansion exposing `2 * inv 2` inside `2 * (q / 2)`).
Otherwise every twin would fire its own copy of the redex in a different
pair order, and each intermediate of a cancellation cascade would spawn a
second chain that is twinned in turn — the alternative-order closure the
ledger exists to refuse (the zero-class blow-up of #244).
Extraction (`tactics/conversion/egraph/explain.zig`) proves each union from
older ones. The graph dates what it records (`EGraph.clock`): each edge
between two nodes, each node (`StoredNode.built`), each rule firing.
`tactics/conversion/egraph/history.zig` reads the record back (`History`):
when two nodes became one class, as a forest of joins in age order, and the
smallest term each class held at each point. A congruence edge is redated
to when its arguments' classes had joined, since the graph often notices
later. An edge is proved with older edges only, so a proof inside a proof
has a lower bound, or the same bound and smaller terms, and no chain goes
round in a circle; that includes a class a cancellation leaves containing
itself (`-(p/3)³ = (q/2)² + -(q/2)² + -(p/3)³`). Every question extraction
asks of the classes is asked as of that bound: whether two nodes were one
class, which term a class held, which member's variables agreed with what
the chain shows beside it.

A node's own term is its head over the smallest terms its child classes
held when it was built. A walk crosses a route's edges in order: with the
term in hand where what was known by the edge's age is enough, else with
the node's own term; where a `@congr` rule keeps the chain from that, with
the term in hand on what was known when the chain came by it. A route that
meets an edge it cannot cross goes round it, and an equation tried in vain
is not tried again under the same conditions. The lowered chain then
crosses a def opening into a bag (`q / 2` beside `q` and `inv 2`), which
the checker's ACUI comparison closes by opening the uncovered def leaf
(`normalizer/acui/target.zig`; see `docs/transparent_defs.md`).

**Relations in a frame.** A relation may be declared under a context,
`G ⊢ a = b`; the wrapper `G ⊢ □` is its frame
(`src/frontend/relation_frame.zig`) and `G` a parameter. One call runs at
one frame and one value of its parameters, read from the goal
(`driver.readCall`). The graph is the same graph: terms only, no context.
The rules, `@compute` folds, AC certificates and congruences are those of
the call's frame, plus the bare rules that are also `@rewrite`
(`driver.joinsCall`), which the lowerer absorbs into the framed line
before them or states as one reflexivity line (`Lowerer.replayed`). Facts
are the lines stated in the frame at the goal's context, compared under
the laws of the context's `@acui` combiner, lines at a smaller context
through the `@conversion weaken` rule (`lowerer.paramFit`), and the
context's members through `@conversion hypothesis`.

The lowerer's `params` is the context of the position it is writing at.
Beneath a binder whose framed `@congr` keeps the context apart from the
bound variable it is the goal's context less the members that mention the
variable (`paramsUnder`), and results are widened back by `weaken`
(`widen`); the same for a framed rule that binds such a variable
(`ConversionRule.scoped`). Extraction refuses a fact outside the scope of
the position that would use it (`EGraph.scoped_slots`,
`ExplainCtx.scope`), with its own miss report.

See `docs/rewrite_system.md` for the user-facing surface.

## `@auto` rule annotations

The core applies every rule its catalog admits, annotated or not; a rule's
role comes from its shape and annotations (`tactics/search/core/catalog.zig`): a rule with
no premises is a closer, `@auto bridge` makes a bridge, `@auto eager` a safe
rule, and every other rule is unsafe. `@auto forward` feeds the facts
instead. The annotation is a doc-comment immediately before
the rule's declaration:

```
--| @auto forward
term all_elim ...     -- enroll for forward saturation
--| @auto eager
axiom rim ...         -- invertible: a safe rule, depth-free
--| @auto eager 2
axiom rand ...        -- same, tried after priority 1
--| @auto bridge
axiom weak ...        -- premises closed by facts only
--| @auto cases
axiom or_elim ...     -- a case split, taken early where one case is left
```

Exactly one mode is required (`error.InvalidAutoAnnotation` otherwise; `eager`
takes an optional priority ≥ 1). `@auto` is a directive of the search
provider (`auto_rules.zig`): its handler records into the theory's
`AutoRules`, which the search reads through `AutoRules.of` (`isForward` /
`eagerPriority` / `isBridge` / `casesMajor` / `forwardCount` /
`statementArgs` / `triggers`). `@auto trigger PATTERN` goes on a rule with no hypotheses
(`error.TriggerRuleHasHypotheses`). Its pattern is a prefix tree over term
names, the rule's binder names and `_` (`auto_rules.Pattern`), an
application at the root (`error.InvalidTriggerAnnotation`, also for a
malformed pattern; `UnknownTriggerTerm`, `UnknownTriggerBinder`). A named
binder has the sort of its position (`TriggerSortMismatch`), a bound
position of a term takes `_` (`TriggerBoundPosition`), and a binder left out
is unbound and of a sort with an `@acui` term, whose unit it takes
(`TriggerBinderNotGround`).
One mode goes on a term: `@auto judgement p` above
`term nd (g: ctx) (p: wff): wff` names the arguments the term states, by
binder name (one or more, each once, none bound;
`error.InvalidJudgementAnnotation` otherwise); its other arguments are the
context. The core reads it to tell a premise that states nothing
(`tactics/search/core/combined.zig`). Annotating a rule never
changes *validity* (every proof still re-validates through the checker); it
only changes the *search*, and `@auto eager` narrows it under the user's
invertibility declaration, which the search trusts.

### `@auto eager [N]` — user-declared invertible rules

An eager rule is a user-declared **invertible** ("don't-care") backward step:
conclusion provable ⟺ premises provable, so backward application is a
decomposition, never a choice. The annotation is validated at parse time to be
*invertible-shaped* — every hypothesis binder conclusion-determined
(`error.EagerRuleDefersWitness` otherwise; a premise-only witness binder like
`rex`'s `t` would make a depth-free step a self-feeding contraction).
A premise-only *eigenvariable* is exempt (`rules.isEigenvariable`: a bound
binder no non-bound binder may depend on, `all_intro {x y}`'s `y`): every
value of it gives the same instance up to renaming, so the step still chooses
nothing.

In the core an eager rule is **safe**: tried after the facts and closers, by
priority then declaration order, at the goal's own depth (so at depth 0
too). Once a safe rule's conclusion matches a goal, the goal's unsafe rules
are not tried. There is no retry without that commitment: a mis-annotated
(non-invertible) eager rule can lose proofs. In the one-step pass a safe rule
does not commit the goal, since its premises may need more than one step.

### `@auto bridge` — premises from facts in hand only

A bridge rule (`AutoRules.bridge`; `weak`: `g ⊢ a > g , h ⊢ a`) needs a
hypothesis (`error.BridgeRuleHasNoHypotheses`). The annotation, not a shape
test, chooses the rule: the compiler cannot check that weakening is
admissible in the theory.

The core gives a bridge its own role (`catalog.Role.bridge`): it is
tried with the closers, at no depth, and its premise goals carry the
bridge's goal (`Goal.bridged`): `Prover.nextWay` tries the facts, skipping
one that states the bridge's goal (it closed that goal directly), and
stops; a premise no fact closes is not memoized as failed, and
`Prover.prepare` does not take a bridge step whose premise no fact might
close. Before that, `Prover.bridgeMayClose` asks whether any fact might
close each premise with the bridge's binders all open, once per fact set
and rule; where one premise has no candidate the bridge is not tried at
that goal. This is what keeps a bridge whose conclusion fits every goal,
such as ex falso (`g ⊢ ⊥ > g , h ⊢ c`), from costing a conclusion match
and a step at every goal where no fact states `⊥`. `weak`'s two rest binders are shares, so the fact a premise is closed
by binds `g` to the part of the context it states and the settle step hands
`h` the rest.
Opening the premise to rules would not terminate: the step costs no depth
and its premise, with a fresh share, is a new goal each time.

### `@auto cases` — case splits that leave one case

A rule marked `@auto cases` (`AutoRules.cases`; `or_elim`, `ex_elim`)
concludes an `@auto judgement` whose statement arguments are binders. One
premise, the **major**, states something else, and every other premise, a
case, states the conclusion again (`auto_rules.casesMajorOf`,
`error.InvalidCasesAnnotation`). The rule keeps its role, unsafe as a
rule; `catalog.Rule.major` marks it for the prover.

At a goal that holds no unknown, once no safe rule has applied,
`Prover.nextCases` takes each such rule in turn as a step whose agenda is
the major premise, closed `at_once` (facts, closers and bridges), and then
a `cases` cell. A closer closes the major only if its statement and its
context share a binder, as in `ax`'s `g , a ⊢ a`
(`AutoRules.statesOfContext`): any other holds in every context, and would
split every goal. The `cases` cell (`Prover.takeCases`) binds the step's
shares, if it has any, to the whole context, which needs a set law, and
tries each case at once in a search of its own. If at most one case is left,
the choices made since the goal's own are dropped (`Expansion.committed`) and
the cases go on the agenda at the goal's depth; else the major's next closing
is tried.

Two limits keep a branch from splitting for ever, as the steps cost no
depth. A statement is split once on a path (`PathCell.taken`), up to the
names of the variables bound in it (`Terms.sameUpToNames`). And the
majors are closed by the facts of the goal where the first split was taken
since the last step that cost depth (`Goal.case_facts`), not by those the
splits add. The failure of a goal held to such facts is not memoized.

### `@auto forward` — enrich the fact pool before the search

Gated by `forwardCount() > 0` in `entry.zig`; `forward.zig` fires
only enrolled rules. A forward rule matches its **hypotheses** against the
ref pool and earlier layers (transparent-def unfolding allowed), solves the
ordinary binders, leaves any binder the premises don't determine as a
**universal metavariable** (a *family* fact), and records a
`@recover`-derived shape. Saturation runs to a fixpoint, with no bound on
its layers or facts. What ends it is the test in `forward_occurs.zig`: a
fact is kept when its statement (under a declared `@auto judgement`, the
arguments the judgement states, over a context whose members occur)
already occurs among the pool sources (a
subexpression of one, or of what the pass unfolds of a definition; or such a
subexpression with a source term for each bound variable, one level; or an
application with no argument of a sort of formulas, a sort declared
`provable` or stated by a judgement, whose arguments occur), or
when at most `ForwardOptions.max_new_in_row` facts in a row on its
derivation, itself included, state something that does not. The pass is
charged to the search call's budget; running out during it is reported
(`forward_saturation_exhausted`) and makes a miss truncated. The
core takes the derived facts that hold no universal meta, each standing for
its materialized recipe (`forward.materializeApplication`); a family fact is
not one of its facts.

A pass is a `forward.Saturator`. Each premise of a forward rule keeps a
`Slot`: the sources whose shape can fit it, taken in once as they appear,
and for a premise that shares a binder with an earlier one, those sources
by what stands at that binder. A layer then matches a later premise only
with sources that can agree with the value the earlier premise gave: equal
modulo ACUI for a value with no meta, applying the same term for one with a
meta. A source is left out only where the matcher would refuse it before
unfolding anything, so the derived facts and their order are those of
matching every source. A pass at its fixpoint can be copied (`fork`) and
taken further with seeds (`extend`), which matches only tuples with a new
source and tries again the tuples refused for their count of new statements
(`refused`, `retryRefused`). A hidden variable of a definition a pass
unfolds takes no dependency slot (`def_match.Dummies.dep_free`): the passes
of a run unfold far more than a theorem has slots for, and close-out needs
slots to name the proof's fresh variables.

Use forward on **elimination / destructor rules** — the ones that consume a
hypothesis and emit something smaller or more concrete: universal
instantiation (`all_elim`), conjunction or pair destructors, range-restricted
rules whose forward closure stays bounded. A forward rule with no usable
`@recover` surface derives nothing (silently inert, not an error), so a bad
annotation wastes budget rather than corrupting results.

## Bags, ordered contexts, and determined arguments

### Bags in the core

`tactics/search/core/terms.zig` keeps every expression canonical: a commutative `@acui` bag
lists its members in `ExprId` order, once per occurrence its law counts; a
sequence (associative with a unit, nothing more) keeps its order. Matching
gives each template member a distinct goal member (each choice an
alternative); a rest binder takes the minimal complement (a set law's
non-minimal complements are not tried); a sequence matches in order, a rest
binder taking a run. A conclusion bag with more than one rest binder needs a
commutative law: the binders are shares that split the context between the
premises (`Prover.Split`, `catalog.zig`). Without a set law, a rule's node
facing a share another premise has yet to bind takes the members it names from
what the share may hold, and its own rest binder becomes a fresh wvar in the
share's value: a part of the split, settled to what the others leave like a
share (`Matcher.growShare`, `Prover.openParts`); members are counted, so no two
shares hold one copy.

### ACUI subset soundness

Treating a combiner's arguments as a multiset assumes commutativity. The
core sorts and keys members only under a commutative law (`tactics/search/core/terms.zig`,
`tactics/search/core/keys.zig`), and the hypothesis-side binder extraction used for inline
slot goals (`def_match.extractHypPartialBindings`, `source/inline_target.zig`)
reads members as a multiset only when `bag.isCommutative`. Under a
non-commutative subset (AU) the leftover is an *order-constrained remainder*,
not a free multiset complement, so committing a rest-binding there is
unsound.

### Which arguments a head determines (`argDetermined`)

`head_class.zig` classifies every term head once for all of matching
(`HeadClass`: rigid, def, acui, rewrite, unavailable). A rigid head is a
primitive term or a def without a body: no conversion changes it.

A walk of a template against an expression may compare, pin, or descend into
argument `i` of head `h` only when `h(a) ≡ h(b)` forces the two arguments
equal (`head_class.argDetermined`, reached through `semantic.argDetermined`).
A rigid head determines all its arguments. A transparent def determines an
argument only when its body places it at a path of such heads, so a def that
drops an argument (`def K (a b) = a`, the const trap) does not; a
binder-introducing def is no exception, since its dummies are fresh on both
sides. An ACUI combiner, a `@rewrite` head and an unavailable term determine
none. The core compares two applications of a def with an undetermined
argument unfolded (`Terms.lossy`); `def_match.zig`'s `templateArgs` pairs
only determined arguments of same-head applications for the extraction.

### Ordered-context extraction

`def_match.extractOrderedSpineBindings`: a combiner declared with neither
commutativity nor idempotence is a sequence (`acuiIsOrdered`). The
extraction flattens both sides to their unit-free member lists and aligns
them from each end, never along the binary spines, whose association is
arbitrary. With one multi-member leaf (an unbound bare binder) between the
aligned ends, that binder is forced to the members in between. martin_lof's
`var` (`g , x : A ⊢ x : A`) against `g , k : Nat , ih : Nat` in any
association pins `x : A := ih : Nat` and `g := g , k : Nat`. Commutative
combiners use the multiset extractor (`acui.extractAcuiMemberBindings`)
instead.

Every flattening of a combiner application outside the core goes through
`bag.zig`, the search's handle on `acui_bag.zig`, which the checker shares:
`flatten` splices nested applications, drops the combiner's own unit (never
another combiner's) and keeps duplicates in order, returning null on overflow
so callers abstain rather than read a truncated bag. The core reads bags
through `acui_bag.zig` directly.

## The COW interner invariant

`TheoremContext.clone()` (`expr.zig`) is **O(1) copy-on-write**: the clone
borrows its parent's `ExprInterner` as an immutable base prefix
(`base`, `base_count`); `node(id)` delegates to the base for `id < base_count`.
This makes the per-call and per-probe clones cheap.

The soundness invariant: **every clone is short-lived scratch whose parent
outlives it and does not move or free while the clone is alive.** Violating it
is a use-after-free that ReleaseFast *masks* (corrupt reads land on "no
opinion", so results look stable) and debug catches as a corrupt-tag crash.

`flatten()` materializes a clone into a standalone interner (deep-copies the
base nodes, preserving every `ExprId`). **Any "clone a theorem, then
free/replace the source" pattern must `flatten()` the clone first.** Current
flatten sites: `TheoremContext.promote` (used by `candidate.zig:commit` and
`check/apply.zig:SpeculativeAttempt.promote`) and `apply.zig`, whose
accepted candidates keep their attempt theorems.

Cost corollaries:

- The global budget's intern ticks count **probe levels of the base chain**,
  so every extra clone layer between the work theorem and the validation
  clone multiplies the tick cost of the whole validation. `candidate.zig`
  therefore splits validation into `probe` (const theorem/vars; returns a
  `Probe` whose theorem is a COW clone BORROWING the caller's, so it must be
  deinitialized first) and `commit` (flattens and swaps the attempt into the
  caller's state; returns the line index). Callers never pre-clone.
- Only `commit` pays a whole-interner `flatten()`. A probe never flattens.
- A probe drops any inline-conclusion sink entries it recorded and restores
  the caller's diagnostic, whether it succeeds or fails.

## Indices

These narrow the search without dropping proofs. Each must be a *sound*
over-approximation (never drop a match):

- **`rule_index.zig`** — goal-shape → candidate rule ids, for the rule probe.
- **`refs.zig` + `ref_index.zig`** — the reference pool (proof lines +
  theorem hyps usable as facts) and its shape index, used by forward
  saturation and by the pool refs offered in an inline slot. `shape.zig` is
  the shared shape-extraction/indexing core; `clipper.zig` the discrimination
  structure.
- **`tactics/search/core/term_index.zig`** — the core's path index (after `clipper.zig`)
  over its facts and each head's rule conclusions. Every item a query drops
  clashes with the goal (`Terms.clash`, `Terms.conclusionClash`) or cannot
  equal it (`Terms.mightEqual`), so the search is unchanged.

A pruning or indexing change is the dominant perf lever and the dominant
*risk*: a too-aggressive one silently turns a proof into a miss. Every such
change must clear the corpus gate below.

## Verification contract (read before any change)

The corpus is the oracle. **Every change must keep the breadth corpus
byte-identical** unless it is a deliberate, separately-justified completeness
gain.

```bash
# breadth: per-line ablation against the byte-identical oracle
zig build bench-search -Doptimize=ReleaseFast -- --frontier=breadth > new.txt
#   diff found/miss/top1 + suggestions vs tests/search_bench_cases/BASELINE.md

zig build test-frontier-smoke                    # fast guard
zig build test-unit -Doptimize=ReleaseFast

# depth: completeness target (suffix-truncation regeneration). Allowed to improve.
zig build bench-search -Doptimize=ReleaseFast -- --frontier=depth \
  --files=tests/search_bench_cases/additive_fol.mm0:tests/search_bench_cases/additive_fol.auf
```

Notes:

- In the sandbox, add `--cache-dir .cache/zig-local` before `--` in each
  build command and set `ZIG_GLOBAL_CACHE_DIR=.cache/zig-global`.
- For ownership/COW changes, also run safety-enabled tests (Debug or
  ReleaseSafe). The ReleaseFast corpus gate does not replace lifetime checks.
- **Always run ReleaseFast and use a freshly built binary.** Debug is slow;
  stale binaries give garbage. The breadth result is the stable oracle.
- Metrics: breadth reports `found` / `miss` / `top1` (rank of the oracle
  suggestion); depth reports per-theorem frontier `k` / `FULL`.
- Defaults: no `max_depth` (the core deepens until the budget runs out or a
  pass cuts nothing), global-budget=2.3e9 weighted ticks
  (`--global-budget=0` disables it for uncapped calibration runs, and the
  depth limit is then 6).
- Determinism is required: the order of rules and alternatives is observable
  through `top1` and the byte-identical suggestions, so preserve the
  catalog order (closers, safe rules by priority, unsafe rules, each in
  declaration order), the unsafe alternatives' sort (`Alt.lessThan`: fewer
  premises no fact might close, then `specificity`, then declaration order),
  and `exact?`'s ranking.

## File index

| file | role |
|---|---|
| `root.zig` | public surface / re-exports |
| `session.zig` | `SearchSession`: lazy index + pool caching |
| `types.zig` | `Goal`, `Context`, `ApplyCandidate`, options, counters, `GlobalBudget` and tick weights, `DerivedRef`/`DerivedPool` |
| `tactics/search/entry.zig` | `auto?` and `exact?` entries (`generateTopLevel`, `exactTopLevel`): the theorem clone, forward saturation, `runCore`/`endCore`, copying the proof out |
| `tactics/search/core/root.zig` | the search core, in a discarded clone of the work theorem: entry, abstention, facts, the one-step pass and deepening, close-out (name leftover eigenvariables, then witnesses, from `@vars`, render every binding explicitly, one `probe`) |
| `tactics/search/core/catalog.zig` | the rules the core applies, by role (closer, bridge = `@auto bridge`, safe = `@auto eager`, unsafe), indexed by conclusion head; quantifier rules' witnesses (γ, δ) read off their `@view`/`@recover`; cuts, shares, abstractions |
| `tactics/search/core/combined.zig` | rules like modus ponens applied ahead of time at their major premise: what a template states under the declared judgement, the combined statements and the record of the rules each is made of, which become goal rules and which forward rules |
| `tactics/search/core/terms.zig` | canonical ACUI bags, conclusion matching and unification through witness variables (bag members as choice points), unfolding and normal forms, premise building, the view's leaf swap (none where the pattern holds a variable that depends on the hole, or while a premise is still to fix the pattern: the core then reads the witness off the closed premise with the checker's `@recover`) |
| `tactics/search/core/wvars.zig` | witness variables (σ, one undo log) and eigenvariables, named only when a binding or the close-out needs one: level, capture and occurs checks at binding; the W5 signature of a goal's effect on older witnesses |
| `tactics/search/core/keys.zig` | failure-memo keys for goals holding witness variables, up to renaming them |
| `tactics/search/core/term_index.zig` | path index over the core's facts and rule conclusions |
| `tactics/search/core/prover.zig` | the agenda, the choice stack and the search loop, the proof record, γ/δ steps, splits, the W5 prune and dedupe, the relaxed run, the failure/success memos, and goals proved to a plan |
| `meta_store.zig` | the meta store forward saturation's universal metas live in (`DerivedPool.store`); the leaf kinds live in `../inference/open_terms.zig` |
| `tactics/search/forward.zig` | forward saturation (`@auto forward`), recipe materialization, the binding `Namer` |
| `tunables.zig` | per-call parameters: validation against a tactic's specs (`validateSearchParams`) |
| `tactics/search/params.zig`, `tactics/conversion/params.zig` | each provider's parameter names, ranges, and how they apply to its options |
| `tactics/search/options.zig` | `GenerateOptions`, the provider's `CoreConfig`, and `TunedOptions` for the bench and tests |
| `candidate.zig` | `probe`/`commit` over `tryCandidate`: full checker re-validation on a cloned theorem |
| `apply.zig` | the rule probe: rule-index candidates probed against the checker |
| `rank.zig` | rule-probe candidate ranking |
| `bag.zig` | the search's handle on `acui_bag.zig` (one flattening of an ACUI combiner application: members, unit, laws, rebuild), with the combiner looked up from the search context |
| `acui.zig` | ACUI member extraction, unit normalization and canonicalization outside the core |
| `def_match.zig` | transparent-def-aware matching: one-layer unfolding (`unfoldAppOnce`), the def-body walk (`walkDefBody`), hyp-side binder extraction (`extractHypPartialBindings`, with ordered-spine and ACUI member extraction) |
| `semantic.zig` | the search's view of `../../head_class.zig` (head classes, determined arguments) |
| `shape.zig` / `clipper.zig` | shape extraction + discrimination index |
| `ref_index.zig` / `refs.zig` / `rule_index.zig` | candidate/ref indexing |
| `fixture.zig` | theorem-prefix preparation and test setup (walks the `.mm0` through `pipeline/common.zig`'s shared statement helpers, recovering from broken earlier declarations like the analysis) |
| `source.zig` | `suggestionsAtSourceOffset` (LSP entry; reports a `SearchStatus` outcome): builds the `Site`, runs the marker's tactic and lands its fragments |
| `tactics.zig` | the providers compiled in (`-Dproviders`) |
| `tactics/search.zig` | the search provider: registration, the `exact?`/`auto?` run functions, `suggestionsTuned` |
| `tactics/conversion.zig` | the conversion provider: registration and the `conversion?` run function |
| `source/land.zig` | `land`: check a tactic's fragments, trim them and build the edits; `Fitting`, the rest-of-proof check a search asks of each proof it finds |
| `source/proof_fit.zig` | `Fit`: whether a proof block still checks with an edit made in it |
| `source/placeholders.zig` | `searchPlaceholders` (placeholder enumeration for the LSP status diagnostics and the search CLI) + the placeholder at a source offset |
| `source/inline_target.zig` | the expected goal of a placeholder nested inside an application |
| `source/trim.zig` | `trimBindings`: keep only the bindings the checker cannot infer |
| `source/report.zig` | the retry action: the marker rewritten with the advised parameters |
| `tactics/search/report.zig`, `tactics/conversion/report.zig` | each provider's status and miss detail text |
| `tactics/search/miss.zig` | `MissReport` (which limits cut a failed search short, read once from its counters) + `retryFor` (the `auto?` parameters the failure report and its **Retry with …** code action suggest) |
| `tactics/conversion/egraph.zig` | `conversion?` e-graph core: hashcons + congruence closure, AC bag nodes, dep-safety gate, saturation |
| `tactics/conversion/egraph/alpha.zig` | alpha pairing scheduler (`collectAlphaMatches`): pairs `@conversion alpha` rule instances under a lexical renaming; its settled cache and watermarks live on the `EGraph` |
| `tactics/conversion/egraph/explain.zig` | explanation extraction (`ExplainCtx`) + the `Term`/`Step` vocabulary, re-exported through `egraph.zig` |
| `tactics/conversion/egraph/history.zig` | when nodes became one class and the smallest term each class held then (`History`), read by extraction |
| `tactics/conversion/egraph/tests.zig` | egraph unit tests (public-API only) |
| `tactics/conversion/driver.zig` | `conversion?` driver: `@conversion` enrollment, pool/goal seeding, absorbed AC certificates, forced-negative reporting |
| `tactics/conversion/lowerer.zig` | `Lowerer`: explanation chain → proof-script lines (AC re-treeing seams, congruence descent, pool-equation citation) |
| `tests/`, `tactics/search/tests/`, `tactics/conversion/tests/` | unit tests, the framework's and each provider's; shared fixtures in `tests/helpers.zig`, the search provider's tuned calls in `tactics/search/tests/helpers.zig` |
