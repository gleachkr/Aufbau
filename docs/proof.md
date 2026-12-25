# Aufbau proof script format

This document describes the current text format accepted by the Aufbau
compiler for `.auf` proof scripts.

It is a project-level frontend format, not part of the MM0 core spec.
The canonical [MM0 language specification][mm0-spec] and
[MMB binary specification][mmb-spec] are maintained by the Metamath Zero
project.

[mm0-spec]: https://github.com/digama0/mm0/blob/master/mm0.md
[mmb-spec]: https://github.com/digama0/mm0/blob/master/mm0-c/mmb.md

Related docs:

- `docs/rewrite_system.md`
- `docs/transparent_defs.md`
- `docs/view_recover.md`
- `docs/fresh_binders.md`
- `docs/holes.md`
- `docs/proof_search.md` — the `auto?` / `exact?` / `conversion?` search
  placeholders and the `@auto` rule annotations

In particular, `@alpha` and `@freshen` are frontend-only annotations used
for targeted alpha-renaming retries during rule application.

## Scope

The `.mm0` file remains the source of truth for:

- sorts
- terms and definitions
- theorem and axiom declarations
- theorem binders
- theorem hypotheses
- theorem conclusions
- notation and coercions

The `.auf` file supplies proof bodies for public theorems declared in the
`.mm0` file. It can also supply bodies for public MM0 definitions whose
bodies were omitted from the `.mm0` file.

It may also declare top-level `lemma` blocks. These are proof-only local
rules. They may be cited by later proof blocks and are emitted as local
MMB theorems.

Top-level `def` items have two meanings. An item without a return sort,
of the form `def name = $ body $` or `def name (.d: s) = $ body $`, fills
the next public bodyless MM0 definition with the same name; binder groups
before the `=` may declare extra hidden dummies for the body. A
full-header item of the form `def name (args): sort = $ body $` declares
a proof-local definition and emits it as an MMB `LocalDef` statement.
The two are distinguished by the `: sort` return annotation.

## Processing model

The compiler processes the `.mm0` file and the `.auf` file in statement
order.

This means:

- each public theorem block in the `.auf` stream must match the next
  public theorem declaration in the `.mm0` stream
- when the next MM0 declaration is a bodyless `def`, the next `.auf`
  item must be a matching public body filler
- zero or more `lemma` blocks or full-header local `def` items may appear
  before the next public theorem block or public body filler
- proof blocks may reference only earlier proof lines in the same block
- proof blocks may reference only axioms, public theorems, and earlier
  lemmas already declared
- lemma metadata is available only after that lemma block has been checked
- local definitions are available only after their `def` item has been
  processed
- no forward references are permitted

The frontend therefore streams through the MM0 declarations and proof
blocks together. It does not build a separate global proof database
before checking begins.

When the `.mm0` file imports other files (`import "other.mm0";`, the
mm0-rs convention), the theory the compiler checks is the joined text:
each import is replaced by the imported file, depth first, each file
included once. Proof files follow the theory: `<name>.mm0` pairs with
`<name>.auf` in the same directory when that file exists, and the paired
proof files are concatenated in the same order as the joined theory. A
file whose declarations need no proofs (axioms, terms, notation) needs no
`.auf`. Theory-level dependencies therefore need no proof-side syntax.

A proof file may also `include "other.auf";` on a line of its own. The
statement is replaced by the text of the named file (a path relative to
the including file), so the items it holds are anchored where the
`include` sits: lemmas, local definitions, and notation it declares are
visible from that point on, exactly as if written there. This is the
place for shared proof-local material and for generated lemma files.
Includes nest. A unit includes each file at most once: a second
`include` of the same file, by any route, is an error, as is an include
cycle.

## Comments and whitespace

Blank lines are ignored.

Line comments begin with `--` and run to the end of the line, matching
MM0 comment syntax. Standalone comment lines may appear between blocks or
between proof lines. Trailing comments are also allowed on theorem
headers, lemma headers, and proof lines.

Annotation comments begin with `--|`. In `.mm0` files these attach to the
next MM0 statement. In `.auf` files they may attach to the next `lemma`
block, giving that proof-local rule the same rule-level metadata as an
ordinary assertion. Annotation comments before proof-side `def` items are
not supported yet and are rejected directly. Annotation comments before
public theorem proof blocks are not theorem metadata; put theorem
metadata on the theorem's `.mm0` declaration instead.

Outside math strings, newlines may be mixed with other whitespace inside
one proof line. A new proof line must still begin on a fresh line with
its label. Ordinary `--` comments are allowed in these continuation
positions. A standalone `--|` annotation line ends the current proof
block and is considered trivia for the next block, so it can be placed
directly after the last line of the previous proof.
Newlines are also allowed inside `$ ... $` math strings.

Lemma headers may also span physical lines. The header ends at the
underline line, or at a `--` comment before that line.

## Top-level blocks

An Aufbau script is a sequence of theorem blocks, lemma blocks, def
items, include statements, blank lines, and comments.

```text
aufbau-script ::= (theorem-block | lemma-block | def-item | include |
                   blank | comment)*
include ::= 'include' '"' path '"' ';'
comment ::= '--' (any char except newline)* newline
annotation-comment ::= '--|' annotation-text newline
```

An `include` must start its line; it is resolved before parsing (see
Processing model above), so the parser proper never sees it.

### Theorem blocks

A public theorem block names the theorem being proved.

```text
theorem-block ::= theorem-name newline underline newline* proof-line*
underline ::= hspace? '-' '-' '-'* hspace? newline
```

The underline is required. It must appear on the line immediately after
the theorem header, contain only dashes plus optional leading or
trailing horizontal whitespace, and be at least 3 dashes long. Trailing
comment text is not allowed on underline lines.

Example:

```text
main
----
l1: $ a -> a $ by id []
```

### Lemma blocks

A lemma block declares a proof-only local rule.

```text
lemma-block ::= annotation-comment* 'lemma' identifier lemma-header-tail
                newline underline newline* proof-line*

lemma-header-tail ::= whitespace-or-newline* lemma-binders? ':'
                      assertion-tail
assertion-tail ::= formula ('>' formula)*
```

`lemma-binders?` and `assertion-tail` use the same binder and theorem-tail
syntax as MM0 assertions. The whitespace between lemma-header tokens may
include line breaks. Standalone comments may appear before the underline.

A lemma's leading annotation comments are processed after the lemma proof
checks and after the lemma has been added to the rule environment. The
supported annotations are the assertion / rule-level annotations used by
ordinary axioms and theorems:

- `@relation`
- `@rewrite`
- `@congr`
- `@fallback`
- `@alpha`
- `@fresh`
- `@freshen`
- `@view`
- `@recover`
- `@abstract`
- `@auto`
- `@conversion`
- `@compute`

Sort-level and term-level annotations such as `@vars`, `@hole`, and
`@acui` still belong in the `.mm0` file on their corresponding sort or
term declarations.

Examples:

```text
lemma id (a: wff): $ a -> a $
---------------------------
l1: $ a -> a $ by ax_id (a := $ a $) []

lemma keep (a: wff):
  $ a $ >
  $ a $
--------------------
l1: $ a $ by ax_keep [#1]

--| @rewrite
lemma sb_local (a: wff): $ sb a P <-> a $
-------------------------------------------
l1: $ sb a P <-> a $ by sb_P_base
```

### Def items

Proof-side `def` items are top-level items. They are not proof lines and
do not have an underline. There are two forms.

```text
def-item ::= public-body-filler | local-def
public-body-filler ::= 'def' identifier dummy-group* '=' math-string newline
dummy-group ::= '(' ('.' identifier)+ ':' sort ')'
local-def ::= 'def' identifier def-header-tail '=' math-string newline
def-header-tail ::= binder* ':' sort
```

An item with a top-level `: sort` return annotation is a local def;
anything else is a public body filler.

#### Public body fillers

A headerless item fills a public MM0 definition whose body was omitted
from the `.mm0` file:

```mm0
provable sort wff;
term top: wff;
def alias: wff;
axiom ax_top: $ top $;
theorem use_alias: $ alias $;
```

```auf
def alias = $ top $

use_alias
---------
p: $ alias $ by ax_top []
```

The filler must appear exactly where the bodyless MM0 definition is
reached by the statement-order stream, and its name must match that MM0
definition. The body is parsed in the MM0 definition's binder context,
including named hidden dummy binders. Anonymous hidden binders cannot be
referenced by name. The filled definition is public: it is emitted as an
ordinary MMB term definition and is checked against the MM0 declaration.

A filler may declare extra hidden dummies of its own, so the `.mm0` file
does not have to reveal how many dummies the hidden definition uses:

```mm0
delimiter $ ( ) $;
sort obj;
provable sort wff;
term all {x: obj} (p: wff x): wff;
term eq (a b: obj): wff;
def refl_closure: wff;
```

```auf
def refl_closure (.d: obj) = $ all d (eq d d) $
```

Filler binder groups may contain only `.`-prefixed dummy binders — the
visible signature stays with the MM0 declaration. Filler dummies are
appended after any dummies declared on the MM0 definition, and their
names must not collide with the MM0 binders. As everywhere else, a
dummy's sort must not be declared `strict` or `free` (the verifier
rejects the definition otherwise).

A filler must not redeclare the signature. This is parsed as a local
def, not a public body filler, and is rejected (the public name is
already taken and the awaited filler may not carry a signature):

```auf
def alias: wff = $ top $  -- local def, not a public body filler
```

#### Local definitions

A full-header item declares a proof-local definition:

```auf
def local_top: wff = $ top $

use_local
---------
p: $ local_top $ by ax_top []
```

Local definitions are emitted as MMB `LocalDef` statements and appended
to the MMB term table. That means they consume term IDs, so a local def
inserted before a later public MM0 term shifts the numeric term IDs of
that later declaration in the emitted MMB. The compiler and LSP process
the MM0 and `.auf` streams together so that later declarations see the
same term IDs that the MMB writer emits.

Local defs may be used by later proof lines, later local lemmas, later
local defs, and later public body fillers. They are not available before
their declaration, and forward references are rejected.

The `.mm0` file may not name a local def. A standalone MM0 reader sees only
the `.mm0` file, which carries no declaration for the name, so an `.mm0`
statement, notation declaration, or coercion that mentions a local def is
rejected at that statement. A name defined on the proof side is visible to
the `.mm0` file only when the `.mm0` file itself declares it, as with a
bodyless public `def` and its filler. The filler's body is exempt: it is
emitted only into the MMB, so it may use local defs freely.

Local defs may use ordinary and hidden dummy binders in their header, for
example:

```auf
def choose (.d: obj) (x: obj): obj = $ d $
```

As with MM0 definitions, the body is checked against the declared result
sort before the def unify stream is used. A body that leaves hidden dummy
binders free in the result is rejected.

Local defs take the same `--|` annotations as an MM0 term, such as
`@acui` and `@conversion`, and the laws an annotation names may be local
lemmas. Public body fillers take no annotations; those belong on the
public MM0 declaration.

#### Local notation

A local def may carry notation declared in the proof file. The
declaration is a top-level item written exactly as in an MM0 file,
semicolon included, and must follow the def it names. Its whitespace is
MM0's too: a tab or carriage return outside a comment is an error.

```auf
def limp (a b: wff): wff = $ a -> b $
infixr limp: $=>$ prec 25;

lemma limp_k (a b: wff): $ a => b => a $
----
l1: $ a => b => a $ by ax_k []
```

`prefix`, `infixl`, `infixr`, and general `notation` declarations are
accepted. `coercion` and `delimiter` are not: a coercion is inserted
implicitly into every later math string, and a delimiter changes how every
later math string is tokenized, so neither can be confined to the proof
file. Notation is proof-side sugar only. Later proof lines, lemmas, and
defs may use the token, hovers and goal displays print with it, and the
MMB carries no notation at all.

A proof-side notation may only name a proof-local def. Notation for a term
the `.mm0` file declares belongs in the `.mm0` file, and declaring it in
the proof file is an error: it would let later `.mm0` math use a token a
standalone MM0 reader lacks, with nothing in the parsed expression to catch
it. On a local def the token parses to the local term, so the rule above
already rejects any `.mm0` statement that uses it.

The precedence, associativity, and token tables are shared with the
`.mm0` file. A proof-side declaration that claims a token, precedence, or
associativity a later `.mm0` declaration also needs makes that `.mm0`
declaration fail, even though the `.mm0` file is valid on its own; the
diagnostic names the proof-side declaration. Choose local tokens that the
theory does not use.

## Proof lines

Each proof line has the form:

```text
proof-line ::= label ':' formula 'by' rule-application
               comment? newline*

rule-application ::= rule-name ('(' arg-bindings ')')? ('[' refs ']')?
```

The parser treats spaces, newlines, blank lines, and `--` comments as
interchangeable separators between proof-line components. In particular,
it is legal to break before or after `by`, and within binding and
reference lists.

Where:

- `label` is a local proof-line label
- `formula` is an MM0 math string, written as `$ ... $`
- `rule-name` is an axiom, public theorem, or earlier lemma name
  (possibly one that carries `@fallback` metadata). In its place may stand:
  - `name!`, a call of the tactic `name`, whose proof the compiler puts
    there (see [Tactic calls](proof_search.md#tactic-calls-auto))
  - `name?`, a search marker for the editor and `abc search`, which does
    not compile
  - `?`, an open goal, which does not compile either
  - `sorry!`, for a line's whole proof only, which admits the line
- `arg-bindings` is an optional comma-separated named argument list
- `refs` is an optional comma-separated reference list

If the `[...]` section is omitted, it is treated as an empty reference
list. The checker still requires the final reference count to match the
cited rule's hypothesis count.

Example:

```text
l1: $ a -> a $ by ax_1 (a := $ a $, b := $ a $) []
l2: $ a $ by ax_mp (a := $ a $, b := $ a $) [#1, l1]

l3:
  $ a $
  -- break before and after `by`
  by
  ax_id
  []
```

## References

References inside `[...]` may be theorem hypotheses, previous proof
lines, or inline rule applications.

```text
refs ::= empty | ref (',' ref)*
ref ::= hyp-ref | line-ref | inline-application
hyp-ref ::= '#' number | '#' identifier
line-ref ::= identifier
inline-application ::= rule-application
```

Meaning:

- `#1`, `#2`, ... refer to the hypotheses of the theorem being proved
- inside a lemma block, `#1`, `#2`, ... refer to the lemma hypotheses
- `#h` refers to the hypothesis declared by a binder named `h` in the
  theorem or lemma header (`(h: $ a $)`); arrow-form hypotheses have no
  name and can only be cited positionally
- `l1`, `l2`, ... refer to prior proof lines in the current block
- `rule [...]` applies `rule` anonymously and uses its conclusion as the
  reference expression

Hypotheses are numbered in the order they appear in the theorem or lemma
header after MM0 parsing. A named reference that matches no hypothesis
binder is an error, as is one that matches more than one (duplicate
hypothesis names are only rejected when actually cited by name).

A bare identifier in a reference list is always a line reference, even if
it is also the name of a rule. This preserves the older syntax. A
zero-hypothesis inline application with no explicit bindings must
therefore use a reference delimiter:

```text
l1: $ top $ by keep [top_i []]
```

If an inline application has an explicit binding list, the binding list
already disambiguates it from a line reference. Its reference list is
optional when it has no references:

```text
l1: $ p $ by keep [make_p (a := $ p $)]
```

## Chained rule applications

An inline rule application is an anonymous proof line inserted before the
application that uses it. For example:

```text
l1: $ c $ by outer [inner [#1], #2]
```

behaves like a proof with an unnamed intermediate line proving the
conclusion of `inner [#1]`, followed by `outer` using that hidden line as
its first reference. Hidden lines have no user-visible label and cannot
be referenced later.

The language server offers an `unpack` code action on such lines: it
rewrites the line into separate labeled lines, one per inline
application, with each new line's assertion filled in from the checked
conclusion. The action is offered only when the proof checks, and the
rewritten proof does too; errors in other proofs do not matter.

Inline applications may be nested and may use explicit bindings,
omitted-binder inference, theorem-hypothesis refs, prior line refs, and
other inline applications:

```text
l2: $ c $ by outer [middle (a := $ t $) [inner [l1]], #1]
```

Nesting deeper than 1024 reference lists is a parse error. An application
nested deeper than the checker's stack allows, some 500 levels in release
builds, is reported where checking stopped.

The checker may give the child a contextual hint from the parent rule's
expected hypothesis, built from the parent conclusion, explicit bindings,
and the refs to the child's left (holes and still-unknown parent variables
become holes in the hint). The child first tries to use that expected
conclusion as an extra inference constraint. If the hinted attempt fails,
the child falls back to ordinary inference from its own rule name,
bindings, refs, and metadata.

The hint may be partial. When neither the parent conclusion nor the refs
to the child's left fix a parent variable the hypothesis mentions, the
child still gets the rest of the hypothesis, with a hole in each such
place. In

```text
l1: $ p -> p $ by mp [bi1 [], biid []]
```

`mp`'s `a` is open until a child is checked, so `bi1` gets the hint
`‹hole› -> (p -> p)` and reads its own variables from it. `biid` is then
checked against `p <-> p`, from `bi1`'s conclusion.

This is still not global proof search. The parent does not backtrack
over child choices, and the child must still elaborate to one concrete
hidden line before the parent application can finish. After that, the
parent checks whether the child's conclusion matches the corresponding
parent hypothesis.

Fallback remains candidate-local. If an inline application cites a rule
with `@fallback`, the compiler tries the written rule first. If that
whole candidate fails, including its nested children, the compiler rolls
back the hidden lines and theorem-local mutations from that candidate and
tries the fallback rule. The same rule applies independently at each
nesting level.

Inline applications use the same rule-application pipeline as top-level
proof lines. Rule metadata such as `@view`, `@recover`, `@abstract`,
`@fresh`, `@alpha`, and `@fallback` applies in the usual way. Automatic
normalized validation is also available. The only difference is the assertion
mode: a top-level line has a user-written assertion, while an inline
application infers its whole conclusion from the selected candidate rule.

## Named argument bindings

Argument bindings are named substitutions for the binders of the cited
rule.

```text
arg-bindings ::= empty | arg-binding (',' arg-binding)*
arg-binding ::= binder-name ':=' formula
```

If explicit bindings are omitted, the compiler tries to infer every
missing binder from the line assertion, cited references, and any rule
metadata.

In the current implementation:

- the order of explicit bindings does not matter
- duplicate bindings are an error
- unknown binder names are an error
- if omitted bindings cannot be inferred, the proof line is rejected

## Rule application semantics

A proof line

```text
L: $ C $ by RULE (ARG_BINDINGS) [R1, ..., Rn]
```

is checked roughly as follows:

1. Parse `$ C $` in the local assertion context.
2. Resolve `RULE` to a previously declared axiom, theorem, or lemma.
3. Check the syntactic reference count against that rule's hypotheses.
4. Resolve and parse any explicit argument bindings for this candidate.
5. Use the assertion and those partial bindings to compute any expected
   reference expressions that can guide nested inline applications.
6. Elaborate `R1, ..., Rn`. A ref may recursively elaborate an inline
   application and return the hidden line proving its conclusion.
7. Infer any omitted rule binders from the line assertion, elaborated
   refs, contextual hints, and rule metadata.
8. Instantiate the rule's hypotheses and conclusion with those concrete
   binders.
9. Compare the instantiated rule against the user's line and refs,
   allowing frontend features such as transparent defs, views, recover /
   abstract bindings, fresh binders, targeted alpha-freshening, and
   normalization when the rule's metadata permits them.
10. If that attempt fails and the cited rule has `@fallback`, retry the
    whole application with the fallback target, then continue through the
    fallback chain if needed.
11. Record label `L` as proving `C`.

Top-level proof-line formulas are always explicit and must be written
out by the user. Inline applications are the exception: they have no
source assertion, so the compiler accepts the selected rule's instantiated
conclusion as the hidden line's assertion.

Fallback metadata is resolved eagerly while processing the `.mm0` file,
so `@fallback target_rule` may refer only to a rule already in scope at
the annotation site. See `docs/rewrite_system.md` for the annotation
details.

## Final-line condition

A public theorem block is accepted if and only if its final proof line
proves the theorem conclusion from the corresponding `.mm0` declaration,
directly or through the same conversions the frontend allows between a
proof line and the rule it cites.

That reconciliation is proof-producing. If the final proof line differs
from the declared theorem conclusion only by transparent def conversion,
by registered normalization, or by a combination of the two, the compiler
may emit ordinary transport and conversion proof lines that bridge the gap.

This flexibility applies only at the outer public theorem boundary.
Interior proof lines are still checked in the ordinary way against the
cited rule application, and a lemma block is accepted if and only if its
final proof line proves the lemma conclusion from the lemma header.

## Internal representation note

Implementations should intern proof expressions into a per-theorem DAG,
not plain trees.

This matters because MMB proof checking uses identity-sensitive
operations in places such as `URef` in unify streams and `Refl` in
conversion proofs. Repeated substituted subexpressions therefore often
need to be represented by shared internal nodes so the emitted MMB can
preserve the required sharing.
