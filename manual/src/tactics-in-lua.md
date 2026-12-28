# Tactics in Lua

A **tactic** is a program that takes a goal and tries to produce a proof of
that goal. For example, [`auto?`](proof-search.md) is a tactic. Tactics can be
used with either a `!` or a `?` suffix. With `?`, the editor offers to
insert the proof, and `abc search --fill` prints the proof file with the
proof inserted. With `!`, the call stays in the file. The compiler runs
the tactic and checks the proof it finds.

A theory can supply its own tactics, written in Lua. They have the same
`?` and `!` forms as the built-in tactics.

## Calling a tactic

Here is the theory from [Your first proof](first-proof.md), with the
result we proved there declared as a theorem.

```aufbau-theory doc=weaken
delimiter $ ( ) $;
provable sort wff;
term imp (a b: wff): wff; infixr imp: $->$ prec 25;
axiom h1 (a b: wff): $ a -> (b -> a) $;
axiom mp (a b: wff): $ a $ > $ a -> b $ > $ b $;
theorem weaken_under (p q: wff): $ p $ > $ q -> p $;
```

Here is a proof:

```aufbau-proof doc=weaken
weaken_under
------------
l1: $ q -> p $ by auto!
```

You can also change `auto!` to `auto?` and ask the editor for the proof. It
suggests `mp [#1, h1 []]`. You can also give the first part of that proof and
leave just the second premise to a tactic: try `mp [#1, exact!]`. Since
`#1` proves `p`, the goal for `exact!` is `p -> (q -> p)`.

`exact!`, `auto!`, `ref!` and `conversion!` take the same
[parameters](appendix-search-parameters.md) and go in the same places
as their `?` forms. If a call fails, the line fails. Unlike `sorry!`, a
call admits nothing.

## Writing a tactic

Now here's a (contrived) example of a situation where you might want to write
your own tactic. Suppose we often want to prove an implication like `q -> p`
when we already have a proof of `p`. We know just which rules to use. Let's
write `weaken! [#1]` to apply them to the hypothesis we cite.

The next cell is an editable Lua script. The proof cells after it can
use the tactic it defines.

```aufbau-tactics doc=weaken
tactic("weaken", function(goal, fact)
  if goal.head ~= "imp" or goal[2] ~= fact then
    fail "cite a proof of the consequent"
  end
  local step = rule.h1 { a = fact, b = goal[1] }
  return rule.mp { cited[1], step }
end)
```

The first argument of `tactic` is the name to register, without `!` or
`?`. The second is the Lua function that Aufbau calls to prove the goal.

For each call, Aufbau supplies the statements of the cited hypotheses
and lines as arguments to the function, in order, after the goal. It
supplies their **proofs** separately, in a global Lua table called
`cited`. The index in `cited[i]` is the position in the call's reference
list. For example, with `[l3, #1]`, `cited[1]` is the reference `l3`
and `cited[2]` is `#1`. If the call cites nothing, `cited` is empty.

In `weaken! [#1]`:

- `goal` is the term `q -> p`. Its head is the constructor name `imp`,
  not the notation `->`. Its arguments `goal[1]` and `goal[2]` are `q`
  and `p`.
- `fact` is the statement `p`, and `cited[1]` is the reference `#1`.
  We compare the statement with the consequent, but pass the proof to `mp`.
- `rule.h1 { a = fact, b = goal[1] }` proves `p -> (q -> p)`. The two
  proofs in `rule.mp { cited[1], step }` supply the premises of `mp`.
  As in `.auf`, bindings go by name and premises by position. The checker
  infers the bindings we left out of `mp`.

Here is the same result proved with `weaken!`:

```aufbau-proof doc=weaken
lemma weaken_again (p q: wff): $ p $ > $ q -> p $
----
l1: $ q -> p $ by weaken! [#1]
```

Changing `goal[2]` to `goal[1]` in the Lua cell makes the tactic compare
`p` with the antecedent `q` instead of the consequent `p`. The call then
fails with “cite a proof of the consequent”. With `goal[2]` restored,
`weaken? [#1]` suggests the same `mp [#1, h1 []]` as `auto?`.

A tactic can also take [bindings and references](references-and-bindings.md)
like these:

- In a theory with an induction tactic, `induct! (at := $ n $) [base, step]`
  supplies a term as well as two proofs. For each call, Aufbau puts the
  explicit bindings in a global Lua table called `given`. Here `given.at`
  is the term `n`. If the call omits the binding, `given.at` is `nil`.
- If a reference is itself an inline application, its statement isn't
  known yet. The function gets the rule or tactic name in place of the
  statement, and `cited` still supplies the proof.

## Finding a fact and adding lines

The call `weaken! [#1]` specifies which fact to use. A tactic can also find 
facts for itself. Here's an example of how to do that.

The **facts** available to a tactic at a given point are the hypotheses of the 
current proof and the earlier lines of the proof. Each fact has a statement and 
a reference. If `#1` and `l3` both state `p`, they are two facts with the same
statement. An index lets us find either reference by looking up `p`.

To define an index, write `local facts = fact_index(key)` outside the
individual tactics. There are two functions to distinguish:

- `key` is a function we supply. Given the statement of a fact, it
  returns the key under which to file that fact. A key may be a string,
  an integer, or a term occurring in the statement, including the
  statement itself. Returning `nil` as a key excludes the fact from the index.
- `facts` is the function `fact_index` returns. `facts(k)` returns an
  iterator over just those facts filed under key `k`. So, the loop `for s, 
  proof in facts(k) do ... end` loops over the facts filed under `k`. On each 
  iteration `s` is the statement of the fact, and `proof` is the reference.

The index covers the facts in scope at the point where the tactic is called. 
Suppose we use each statement as its own key. If `#1` and `l3` are the only 
facts that state `p`, looking up `p` yields the pair `(p, l3)` and then the
pair `(p, #1)`. Looking up a statement that no fact asserts yields
nothing, even if the statement is provable.

To prove an implication, `prefix!` looks up its consequent. If no fact
states the consequent, `prefix!` attempts to prove the consequent by the same
procedure.

```aufbau-tactics doc=weaken
local facts = fact_index(function(s) return s end)

local function prefix(goal)
  if goal.head ~= "imp" then fail "no known consequent" end
  local left, right = goal[1], goal[2]
  local step = rule.h1 { a = right, b = left }
  for _, proof in facts(right) do
    return rule.mp { proof, step }
  end
  local proof = have(right, prefix(right))
  return rule.mp { proof, step }
end

tactic("prefix", prefix)
```

Here `key` is the identity function, `function(s) return s end`. Since
we already know the statement of every fact that `facts(right)` yields,
the loop ignores it (hence `_`). It uses the first reference it finds.
If there is none, the loop body never runs and the tactic proceeds to
`prefix(right)`.

By contrast, if the key function were `function(s) return s.head end`,
`facts("imp")` would yield all the implications. We would have to
examine the statements to distinguish `q -> p` from `p -> q`.

Consider the following theorem. The `@hint` annotation is for a
[later example](#finding-rules-by-annotation); `prefix!` does not use it.

```aufbau-theory doc=weaken
--| @hint
theorem twice (p q r: wff): $ p $ > $ r -> (q -> p) $;
```

```aufbau-proof doc=weaken
twice
-----
l1: $ r -> (q -> p) $ by prefix!
```

The only fact is `#1`, whose statement is `p`. The first lookup, for
`q -> p`, therefore yields nothing. The recursive call has `q -> p` as
its goal and looks up `p`. This time the iterator yields `(p, #1)`.
The recursive call uses `#1` and `h1` to prove `q -> p`.

`have(right, prefix(right))` adds a line stating `q -> p` and returns a
reference to that line. The outer call uses this reference in just the
way the inner call used `#1`. Replacing `prefix!` by `prefix?` and
accepting the suggestion makes both applications of `mp` explicit:

```
l1_1: $ q -> p $ by mp [#1, h1 (a := $ p $, b := $ q $) []]
l1: $ r -> (q -> p) $ by mp [l1_1, h1 []]
```

With `prefix!` the line is private to the tactic. Later lines of your
proof can cite `l1`, not `l1_1`.

## Trying a proof

Use `have` when you know a proof will work. If it doesn't, the tactic
fails. Use `try` when you have alternatives. For example, this tactic tries
the proofs you give it in order:

```aufbau-tactics doc=weaken
tactic("first", function(goal)
  local why
  for _, proof in ipairs(cited) do
    local result
    -- try returns a proof on success, or nil and a message on failure.
    result, why = try(goal, proof)
    if result then return result end
  end
  fail(why or "give first! a proof to try")
end)
```

Now that we've proved `twice`, `exact!` can use it to add two antecedents
in one step. Let's ask for three:

```aufbau-proof doc=weaken
lemma thrice (p q r s: wff): $ p $ > $ s -> (r -> (q -> p)) $
----
l1: $ s -> (r -> (q -> p)) $ by first! [exact!, prefix!]
```

`try` checks each proof right away, running any tactics in it. `exact!`
can't prove this goal in one step, so the first `try` returns `nil` and
the checker's explanation. Try changing the call to `first! [exact!]`
to see that explanation. Put `prefix!` back and the second `try` returns
a reference to the line it proved.

A tactic in a reference slot can return a hypothesis or an earlier line
such as `cited[1]`. After `by`, the checker needs a rule application. You
can return a reference to a line the tactic itself added with `have` or
`try`, since the checker can use that line's justification.

### Calling one tactic from another

A Lua tactic can call any tactic in scope at the point where it is used. This 
includes built-in tactics and Lua tactics defined by the theory or its imports. 
The table `call` supplies a function for each such tactic. For example, 
`call.prefix()` constructs the call `prefix!`.

You can supply the arguments to a tactic in a single Lua table. Suppose the Lua 
variable `n` holds the term `n`, and `base` and `step` hold references to the 
proof lines `base` and `step`. Then the Lua expression

```lua
call.induct { base, step, at = n, work = 200 }
```

constructs the call

```
induct! (at := $ n $, work: 200) [base, step]
```

- The numbered entries supply the references, in order. Each must be a
  proof, such as `cited[1]`, a rule application or another tactic call.
- A named entry whose value is a term supplies a binding. Here the
  induction tactic receives the term `n` as `given.at`.
- A named entry whose value is an integer supplies a parameter. Here
  `work` sets the limit on the induction tactic's own work (see the section on 
  setting limits, below). Parameters do not appear in `given`.

With no arguments, `call.prefix()` and `call.prefix {}` are equivalent.
If you return the call as part of a proof, the checker determines the goal from 
the call's position in that proof and runs the tactic then. To run it 
immediately on a particular goal, use `try(goal, call.prefix())`.

Inside a tactic, `call.auto` is `nil` if `auto` is unavailable, as in a
build without the search provider. At the top level of the script,
`call.auto` always returns a function, so test for availability inside
the tactic:

```aufbau-tactics doc=weaken
tactic("finish", function(goal)
  local p = call.weaken { cited[1] }
  if not call.auto then return p end
  return call.first { call.auto { depth = 3 }, p }
end)
```

```aufbau-proof doc=weaken
lemma finish_example (p q: wff): $ p $ > $ q -> p $
----
l1: $ q -> p $ by finish! [#1]
```

There are two distinct reasons to use `weaken!` here. If `auto` is
absent, `finish!` returns `weaken! [#1]` directly. If `auto` is present,
`finish!` returns `first! [auto! (depth: 3), weaken! [#1]]`. In that
case `first!` tries `weaken!` only if the search fails.

## Working with terms and rules

Aufbau passes the goal and the statements of cited hypotheses and lines
to the tactic as **terms**. In `$ q -> p $ by weaken! [#1]`, for example, 
`goal` is the term `q -> p` and `fact` (what `#1` refers to) is the term `p`. 
The reference `cited[1]` is a proof of `p`, not a term. A fact index likewise 
yields a term and a proof.

The values in `given` are terms, as are the arguments of an application.
In the `weaken!` example, `goal[1]` is `q` and `goal[2]` is `p`. The
expressions `term.imp(goal[1], fact)` and `parse "q -> p"` yield the same
term as `goal`. The first constructs the implication from its parts; the
second parses a string.

Given a term `t`:

- `t.kind` is `"app"`, `"var"` or `"hole"`. `t.sort` names the sort.
  For an application, `t.head` names the constructor, `#t` counts the
  arguments and `t[i]` is the `i`th argument, itself a term.
- `==` compares terms without unfolding or normalization. `tostring(t)`
  prints the term. `parse` uses the notation and variables in scope at
  the call.
- `unfold(t)` returns the body of a definition, or `nil` if there is no
  body. It also returns a hole for each hidden variable. To unfold two
  applications with the same hidden variable, use `local body, x = unfold(t)`
  and `unfold(u, x)`.
- `t.bound` tests for a bound variable. `depends(t, x)` tests dependence
  on `x`, for a bound variable `x`. `fresh("obj", t, u)` returns a bound 
  variable of sort `obj` fresh for both terms, or `nil` if none is available.
- `replace(t, a, b)` replaces free occurrences of `a` by `b` in `t`.
  It returns `nil` if this would capture a variable.

### Matching a rule

Given a goal, `match` determines what premises a rule would require to
prove it. We can also specify premises, with or without a goal.

```lua
local m = match(name, goal, i, s, j, t, ...)
```

- `name` is the name of the rule, a string.
- `goal` is the term to match against the conclusion. Use `nil` to
  impose no condition on the conclusion.
- The remaining arguments come in pairs. `i, s` says that premise `i`
  must match the term `s`; `j, t` says that premise `j` must match `t`.
  The numbers count premises from 1 in the rule's declaration. The terms
  are statements, not proofs. There may be any number of pairs, including
  none, in any order.

A single assignment to the rule's variables must satisfy all these
conditions and respect the rule's sorts and dependencies. A mismatch
leaves `m` equal to `nil`. A successful match need not determine every
variable. It gives a table `m` with two kinds of entries:

- `m.a` is the term assigned to the variable `a`, or `nil` if the match
  assigns it no value.
- `m[i]` is the statement of premise `i`, or `false` if the match leaves
  any of its variables unassigned. This holds even for premises not
  mentioned in the call.

For example, the two premises of `mp` are `a` and `a -> b`, in that
order, and its conclusion is `b`. Suppose `goal` is `q`, `fact` is `p`,
and `implication` is `p -> q`.

- `match("mp", goal)` determines `b` but not `a`. Thus `m.b` is `q`,
  `m.a` is `nil`, and both `m[1]` and `m[2]` are `false`.
- `match("mp", goal, 1, fact)` also determines `a`, namely `p`. Now
  `m[1]` is `p` and `m[2]` is `p -> q`. This tells us what remains to
  be proved if we have a proof of `p`.
- `match("mp", nil, 2, implication)` gives the same result. The second
  premise alone determines both variables.
- `match("mp", goal, 2, implication, 1, fact)` again gives the same
  result. But replacing `1, fact` with `1, goal` makes the match fail:
  the second premise requires `a` to be `p`, the first requires `q`.

Matching does not unfold definitions or normalize terms. A hole in a
supplied term can match any part of the rule of the appropriate sort.
`hole("wff")` makes such a hole.

To apply the rule, replace the numbered entries with proofs of the
corresponding statements. For example, if the call cites a proof of `p`
followed by a proof of `p -> q`, this tactic proves `q`:

```aufbau-tactics doc=weaken
tactic("apply_mp", function(goal, fact, implication)
  local m = match("mp", goal, 2, implication, 1, fact)
  if not m then fail "the citations do not justify the goal by mp" end
  m[1], m[2] = cited[1], cited[2]
  return rule.mp(m)
end)
```

```aufbau-proof doc=weaken
lemma use_mp (p q: wff): $ p $ > $ p -> q $ > $ q $
----
l1: $ q $ by apply_mp! [#1, #2]
```

The order of the pairs in `match` is immaterial. The order of the proofs
in `rule.mp(m)` is fixed by the declaration of `mp`.

`statement` works in the other direction. Given values for the variables,
`statement("mp", { a = fact, b = goal })` returns the conclusion `q` and
a table of premises and bindings. It supplies holes for variables whose
values you omit.

### Goals with holes

If the line being proved contains [holes](holes.md), so does the goal. In

```
l1: $ q -> _ $ by weaken! [#1]
```

`goal[2]` is a term of kind `"hole"`. It is not equal to `fact`, so
`weaken!` fails, although `p` would fill the hole. If nothing determines
the goal of a reference slot, the goal can be a hole. In that case, `goal.head` 
is `nil`.

Where a goal might contain holes, use `match` rather than `==`, since a hole
matches any term of its sort. This version of `weaken!` accepts the line
above:

```lua
tactic("weaken", function(goal, fact)
  local m = match("h1", term.imp(fact, goal))
  if not m then fail "cite a proof of the consequent" end
  return rule.mp { cited[1], rule.h1 { a = m.a, b = m.b } }
end)
```

Here `m.a` is `p` and `m.b` is `q`. The checker fills the hole from the
finished proof. A tactic may pass a binding that contains a hole to a rule.
However, Aufbau currently discards the whole binding, and lets the checker try 
to infer it. (In a `.auf` file, by contrast, the checker compares what it 
infers with the parts you wrote.) If nothing determines the binding, as with 
`$ _ -> p $` here, the line fails.

A line added with `have` or `try` can't contain holes. With such a
statement, `have` is an error and `try` returns `nil` and a message.

A [named unknown](appendix-annotations.md#unknown) such as `?a` on the line 
being proved appears as its value if the rules named elsewhere in the proof 
determine it, even on a later line. Otherwise it appears as a hole. If the 
tactic's proof then determines `?a`, later lines can use its value. Two 
occurrences of an undetermined `?a` appear as two different holes, so a script 
can't tell that they must be equal. Holes and named unknowns can't be used in 
the bindings of a tactic call.

### Finding rules by annotation

An index of rules works much like an index of facts. Suppose we want to
try only rules we've marked with `--| @hint`, like `twice` above. Here's
a tactic that takes one fact and looks for a marked rule that proves the
goal from that fact.

```aufbau-tactics doc=weaken
annotations("hint")
local rules = rule_index(function(name, conclusion, ...)
  if annotation(name, "hint") and select("#", ...) == 1 then
    return conclusion.head
  end
end)

tactic("hint", function(goal, fact)
  if not goal.head then return nil end
  for name in rules(goal.head) do
    local m = match(name, goal, 1, fact)
    if m then
      m[1] = cited[1]
      return rule[name](m)
    end
  end
end)
```

```aufbau-proof doc=weaken
lemma hinted (p q r: wff): $ p $ > $ r -> (q -> p) $
----
l1: $ r -> (q -> p) $ by hint! [#1]
```

Try `hint?` to see which rule the tactic used. `rules("imp")` visits the
marked rules with one premise whose conclusion is an implication, most
recent first. Earlier theorems and lemmas are rules too.

`annotations("hint")` declares `@hint` as a rule annotation.
`annotation(name, "hint")` returns the text after `@hint`, one string
per occurrence, or `nil` if absent. The empty string on `twice` counts
as true in Lua. You can also read built-in rule annotations such as
`@auto` without declaring them.

`select` is part of Lua's base library. With `"#"` as its first argument,
it returns the number of arguments that follow. In the index function,
`...` stands for the arguments after `name` and `conclusion`. Aufbau
passes one term for each premise, so `select("#", ...) == 1` tests
whether the rule has exactly one premise.

The rule's variables appear as holes. A rule key must be a string or an 
integer. As with `fact_index`, returning `nil` excludes the entry. In either 
case the key should depend only on the rule or fact supplied to the function, 
since Aufbau may reuse it across calls.

## Loading

Put the Lua script beside the `.mm0` file, with the same name but the
extension `.lua`. For example, save the first theory cell as `weaken.mm0`,
the first Lua cell as `weaken.lua` and the following proof as `weaken.auf`:

```
weaken_under
------------
l1: $ q -> p $ by weaken! [#1]
```

```sh
abc compile weaken.mm0 weaken.auf weaken.mmb
mm0-zig weaken.mmb < weaken.mm0
```

The compiler finds `weaken.lua` by name. The verifier needs neither the
script nor Lua.

[Importing](install-and-run.md#theories-in-several-files) `weaken.mm0`
makes its tactics available to the importing theory. The reverse isn't
true: the proofs in `weaken.auf` can't use tactics added by the importer.
Scripts load into one Lua environment in the order of their theories in
`abc join`. A later script can use an earlier one's helpers. Defining a
tactic twice or redefining a built-in tactic is an error. A script that
fails to load stops compilation even if no proof calls its tactics.

Each call starts with the state left by loading the scripts available to
its proof. Changes to Lua variables and tables don't survive the call.
The editor can reuse a proof that still checks after an edit. `abc compile`
always runs the tactics again.

Lua 5.4 runs with a restricted base library, `table`, and `string.byte`,
`string.len`, `string.sub` and `string.format` (`%s`, `%d`, `%%`). There
is no file access, clock, random number generator, `load` or `pcall`.

## Limits

- Lua tactics accept some parameters to control their resource usage. `work: 
  100` allows a call 100 million steps, counting Lua instructions and work done 
  by the functions Lua calls. `budget: 10` limits the work of all its `try` 
  attempts together, in the same units as `auto?`. These are the defaults. You 
  can raise them on the call, for example `prefix! (work: 200)`.
- Lua memory is limited to 128 MiB. A proof built in Lua can nest at most
  200 inline steps. Use `have` to break up longer proofs.

## Errors

When writing tactics, return `nil` if there's no proof, or use `fail` to say 
why the tactic failed. For a Lua error, look for the file and line in the 
script. If the tactic returns a proof that doesn't check, the diagnostic shows 
the offending proof line or justification. To inspect a goal, add `print(goal)` 
inside the tactic. The end of the output appears with a failure. For all the 
output, run `abc compile` with `--debug tactics`.
