# Proof blocks and lines

An `.auf` file supplies the proofs for the theorems declared in an `.mm0`
file. The Proving chapters introduced proof scripts by example; this part of
the manual describes the format itself. An `.auf` file is a sequence of
top-level items: *proof blocks*, which prove the declared theorems, plus the
`lemma` blocks and `def` items described in [Lemmas and definitions in
proofs](lemmas-defs-in-proofs.md). This chapter covers proof blocks and the
exact form of a proof line.

## Declaration and proof ordering

The compiler reads the `.mm0` and `.auf` files together, in statement order.
Each theorem declaration in the `.mm0` file must be proved by the next
theorem proof block in the `.auf` file.

```aufbau-proof doc=blocks
@@mm0
delimiter $ ( ) $;
provable sort wff;
term imp (a b: wff): wff; infixr imp: $->$ prec 25;
axiom h1 (a b: wff): $ a -> (b -> a) $;
axiom mp (a b: wff): $ a $ > $ a -> b $ > $ b $;
theorem weaken (p q: wff): $ p $ > $ q -> p $;
theorem weaken_twice (p q r: wff): $ p $ > $ q -> (r -> p) $;
@@auf
weaken
----
l1: $ p -> (q -> p) $ by h1
l2: $ q -> p $ by mp [#1, l1]

weaken_twice
----
l1: $ r -> p $ by weaken [#1]
l2: $ (r -> p) -> (q -> (r -> p)) $ by h1
l3: $ q -> (r -> p) $ by mp [l1, l2]
```

Proof blocks must appear in the same order as the corresponding theorem 
declarations. If the two blocks above are swapped, the compiler finds 
`weaken_twice` where it expects `weaken` and rejects the file.

Declaration order also determines what a proof may cite: any axiom, any public
theorem already proved, and any earlier lemma or proof-local definition.
`weaken_twice` cites `weaken` this way. Later declarations in either file are
not visible, so forward references are rejected.

## Proof blocks

A proof block is the theorem's name, an underline, and the proof lines. The
underline appears on the line immediately after the name and consists of at
least three dashes, with nothing else on it. The block extends to the next
top-level item or to the end of the file. Blank lines within a block are
ignored.

## Proof lines

Each line has the form introduced in
[The parts of a proof line](proof-line.md):

```
label: $ GOAL $ by rule (bindings) [references]
```

Lines are checked in order. Each line is an application of the cited rule. Once
a line checks, its label names the proved goal for the rest of the block.
Labels must be unique within their block.

Each rule must be an axiom, public theorem, or lemma in scope, and the
bracketed list must supply exactly as many references as the rule has
hypotheses — omitting the brackets is the same as writing `[]`. Rule references
and bindings are the subject of the next chapter.

## Admitting a line

A line may be justified by `sorry!` instead of a rule. The goal is accepted
without proof, and the block is otherwise checked as usual: later lines may
cite the admitted line, and the last line must still match the declared
conclusion.

```aufbau-proof
@@mm0
delimiter $ ( ) $;
provable sort wff;
term imp (a b: wff): wff; infixr imp: $->$ prec 25;
axiom mp (a b: wff): $ a $ > $ a -> b $ > $ b $;
theorem admitted (p q: wff): $ p $ > $ q $;
@@auf
admitted
----
l1: $ p -> q $ by sorry!
l2: $ q $ by mp [#1, l1]
```

The compiler reports a warning at each `sorry!` and, from the command line,
exits with status 3 after writing the output. The MMB carries a `Sorry`
instruction at that line only, so the verifier checks every other step; it
names each admitted theorem and exits with status 3 as well. `sorry!` takes
no bindings or references, and its goal may not contain holes.

## Open goals

A line justified by `?` is an open goal: a step still to be proved. The
editor checks the rest of the block as if the line were admitted, so later
lines may cite it, and reports the goal it stands for. A `?` may also fill a
reference slot, where its goal is what the rule needs there, given the line's
statement and the other references:

```aufbau-proof
@@mm0
delimiter $ ( ) $;
provable sort wff;
term imp (a b: wff): wff; infixr imp: $->$ prec 25;
axiom mp (a b: wff): $ a $ > $ a -> b $ > $ b $;
theorem open_step (p q: wff): $ p $ > $ q $;
@@auf
open_step
---------
l1: $ q $ by mp [#1, ?]
```

Here the open goal is `p -> q`. Where the line fixes only part of a goal,
the rest shows as the sort's hole token, and the line is checked no further
until the open goal is filled in.

A line may also name the facts a step uses before its rule is chosen:
`by ? [#1, l2]`. The references are checked, but there is no rule yet to
check them against. A `?` takes no bindings.

In the editor, a `?` offers to apply each rule whose conclusion matches its
goal. A premise that the goal and the references fix completely is cited
when a hypothesis or an earlier line states it. Every other premise stays
open: as a new `?` line above, or as `?` in place when the open goal fills a
reference slot. References written on the `?` become the rule's first
premises, in order, so they choose what the goal leaves open; premises past
the last one stay open, so `? [l1]` offers rules with any number of premises
that take `l1` first. A line whose statement has
no holes can also be admitted with `sorry!`.

A rule variable the goal leaves open is written with its sort's hole token,
or, when the sort has an `@unknown` prefix, as a new named unknown: the
prefix and the rule's name for the variable (`?a`), numbered when the proof
uses that name already. Every premise that mentions the variable then
shows the same name, so filling it in on one line fills it on the others.
A context the rule splits between its premises counts as open where the
split is a choice: when `,` is idempotent, `H` in `G , H` may hold `G`'s
members too, so `H` is a new name unless a cited premise fixes it or `G`
is empty. Two such shares, as in `G , H , K` with `G` cited, are both new
names unless the whole context is empty. A premise holding such a name is a new `?`, not a citation, even
when a fact happens to match one way of filling it.
A rule is not offered when a premise would need a hole where a bound
variable goes, since no hole can stand there. After the edit the cursor is on the first `?` the action added, ready for
the next rule.

Completing a rule name writes one `?` per premise, as in `mp [?, ?]`, so
each premise shows its goal at once.

Unlike `sorry!`, an open goal does not compile: the compiler reports every
`?` with its goal, then how many remain.

## Layout and comments

Within a proof line, line breaks may fall before or after `by`, inside binding
and reference lists, or inside math strings. A new proof line must begin on a
fresh line with its label.

A `--` comment runs to the end of the line. Comments may stand alone between
blocks and between proof lines, follow a header or a proof line, and interrupt
a line that spans several physical lines. The underline is the exception: it
must include nothing but dashes.

```aufbau-proof doc=blocks
lemma spread (p q r: wff): $ p $ > $ q -> (r -> p) $
----
-- A standalone comment between lines.
l1: $ r -> p $
  by weaken [#1]
l2: $ (r -> p) -> (q -> (r -> p)) $ by h1  -- trailing on a line
l3: $ q -> (r -> p) $
  -- a comment may interrupt a line
  by mp [l1, l2]
```

Comments beginning with `--|` are *annotation comments*. They can be used to
attach rule metadata — `@rewrite`, `@view`, and the annotations in the
[annotation reference](appendix-annotations.md) — to the item that follows, just
as in an `.mm0` file. In an `.auf` file they
may only precede `lemma` blocks; a public theorem's metadata belongs on its
`.mm0` declaration, not on its proof block. A `--|` line that does not start
with `@` is a doc comment, shown when the item's name is hovered; those may
precede any item. A standalone `--|` line also ends
the current block, so it may be written directly after the last line of the
preceding proof.

## Proof conclusions

A block is accepted only if its final line proves the theorem's declared
conclusion. Proving that conclusion on an earlier line is not enough. The
final line need not use exactly the same expression as the declaration: the
compiler can expand definitions and apply registered normalization rules to
match them. It includes the necessary conversion steps in the binary proof.
Lemma blocks are checked against their headers in the same way.
