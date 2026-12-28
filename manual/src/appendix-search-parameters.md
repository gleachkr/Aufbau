# Appendix: search parameters

This appendix lists proof-search commands and their parameters. [Proof
search](proof-search.md) explains how to use them;
[Computation](computation.md) covers `conversion?` in detail.

## The search commands

| Command | What it does |
|---|---|
| `exact?` | Close the goal with **one** rule application whose hypotheses are all discharged by existing references (theorem hypotheses, earlier lines). |
| `ref?` | Fill a reference slot with a hypothesis or earlier line that states its goal. Applies no rule. |
| `auto?` | `exact?` plus recursive generation of missing sub-proofs, under iterative deepening and a work budget. Builds proofs from rule applications. |
| `conversion?` | Equality saturation: is the goal convertible, by `@conversion`/`@compute` rewrites and local equations, to a hypothesis, earlier line, or instance of a reflexivity law? |

A search command can be used on a proof line after `by`, or inside a reference
slot (`by mp [auto?, #1]`). `ref?` belongs only in a reference slot. `conversion?` can only be accepted on top-level
proof lines, and only on a statement with no hole left open: a hole that the
rest of the proof fixes is fine, and one that nothing fixes must be written
out.

Search commands run in the editor and language server, which report the found
proof as a suggestion, and in `abc search` (see [Install and
run](install-and-run.md)). Batch compilation (`abc compile`) rejects proof
scripts that contain unexpanded search commands such as `auto?`. Write
`auto!` instead to have the compiler run the search with the same parameters
and continue with the proof it finds. All four commands have this
[call form](tactics-in-lua.md#calling-a-tactic).

## Parameter syntax

Parameters go in the same parenthesized list as explicit bindings, as `name:
INTEGER` entries (a plain colon, rather than `:=` for bindings). The two
kinds can be mixed:

```
l1: $ c $ by auto? (depth: 8, budget: 6)
l2: $ c $ by rule1 [auto? (t := $ k $, depth: 4)]
```

Unknown names and out-of-range values are reported and skipped. If a name is
repeated, the last occurrence wins.

## `auto?` parameters

| Parameter | Default | Range | Meaning |
|---|---|---|---|
| `depth` | none | 1–64 | Iterative-deepening limit: maximum nesting of *generated* proof steps. `@auto eager` steps are exempt. Deepening stops at the shallowest depth that closes the goal. With no limit, the search core deepens until it closes the goal, the work budget runs out, or a pass leaves nothing unsearched. With `budget: 0` and no limit, it stops at depth 6. |
| `budget` | ≈2.3 | 0–100 000 | Whole-call cap on cost-weighted work, in units of roughly one second of search effort (the default is 2.3 units). `budget: 0` is legal and disables the cap entirely. |
| `new` | 10 | 0–64 | How many facts in a row the forward pass (the theory's `@auto forward` rules, run over the hypotheses and earlier lines before the search) may keep whose statements occur nowhere in the facts it started from. A fact whose statement does occur there, as a subformula or as a quantified subformula at a term written there, is always kept and starts the count again. A lower value makes the pass cheaper when a forward rule keeps producing new statements. |
| `cuts` | 0 | 0–1 | With `cuts: 1`, the search starts without its [limit on goals holding an unchosen cut](powering-search.md#witnesses-and-cuts). By default it lifts that limit only once it has run out of proofs to try under it, which a search the budget stops never does. Without the limit the search reaches proofs it otherwise cannot, and it is much slower on most goals. |

When `auto?` fails, the failure report indicates which limits it hit and
suggests a retry. A search that the budget stopped before it lifted the
limit on cuts is first retried without it, as `auto? (cuts: 1)`: the proofs
that limit hides are mostly short. If that fails, the next retry goes back
under the limit and raises the limits that were hit together with the
budget, e.g. `auto? (budget: 6, cuts: 0)`, and the one after lifts the limit
again at that budget. Retries are available in editors as a
**Retry with …** code action, and via `abc search --retry N`, which retries
up to `N` times.

`abc search --depth N --budget N` adjusts the `depth` default for `auto?` and
the `budget` default for `auto?` and `exact?`.

## `conversion?` parameters

| Parameter | Default | Range | Meaning |
|---|---|---|---|
| `iters` | 16 | 1–10 000 | Saturation rounds (match → instantiate → rebuild). Saturation stops early the moment the goal joins a reference's class, so a hit does not pay the full count. |
| `nodes` | 10 000 | 1–1 000 000 | Cap on distinct term shapes the e-graph may hold. |

## `exact?` and `ref?`

`exact?` takes `budget`, with the same default and range as `auto?`'s, and
offers what it found when the budget runs out. `ref?` takes no parameters.

## What search reads from the theory

The searches can be controlled by annotations in the `.mm0` file: `@auto
forward` / `eager` / `bridge` / `cases` / `trigger` enroll rules for `auto?`
and `@auto judgement` marks the term its goals are stated with (see
[Powering search](powering-search.md)), `@conversion` and `@compute` enroll
equations for `conversion?` (see [Computation](computation.md)), and `@vars`
supplies a witness pool. The per-invocation parameters above only decide how
much work those enrollments are allowed to do.
