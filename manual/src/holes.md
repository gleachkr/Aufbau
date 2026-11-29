# Holes

A proof line often contains subexpressions already determined by its rule,
references, and remaining text. A **hole** omits such a subexpression and asks
the compiler to recover it.

Holes are opt-in per sort. A `@hole` annotation on a sort declaration registers
one token for it:

```mm0
--| @hole _wff
sort wff;
--| @hole _ctx
sort ctx;
```

The natural deduction theory from the last chapter includes both of these
annotations. So `_wff` stands for an omitted formula and `_ctx` for an
omitted context. Contexts can be long and repetitive. Holes let you omit
them when the rest of the line determines them.

```aufbau-proof prelude=nd-base,nd-rules
lemma dm1 (a b: wff): $ ¬ a ∧ ¬ b ⊢ ¬ (a ∨ b) $
----
l1: $ ¬ a ∧ ¬ b ⊢ ¬ a ∧ ¬ b $ by ax []
l2: $ _ctx ⊢ _wff $ by and_elim_l [l1]
l3: $ _ctx ⊢ ¬ b $ by and_elim_r [l1]
l4: $ a ∨ b ⊢ a ∨ b $ by ax []
l5: $ a ⊢ a $ by ax []
l6: $ _ctx ⊢ ⊥ $ by not_elim [l2, l5]
l7: $ b ⊢ b $ by ax []
l8: $ _ctx ⊢ ⊥ $ by not_elim [l3, l7]
l9: $ _ctx ⊢ ⊥ $ by or_elim [l4, l6, l8]
l10: $ _ctx ⊢ ¬ (a ∨ b) $ by not_intro [l9]
```

Each hole is filled from the rule application on its own line. `and_elim_l`
carries the context of `l1` down to `l2`, `not_elim` joins the contexts of its
two premises, and `or_elim` joins three contexts. You can hover a hole to see
what it was filled with: the `_ctx` on `l9` should become `a ∨ b , ¬ a ∧ ¬ b ,
¬ a ∧ ¬ b`. To write the fillings into the proof, use the **Fill in the
holes** code action on the line.

Line `l2` shows that a line may have more than one hole, and that holes are not
restricted to contexts. Each occurrence of a hole token is a separate hole, so
`$ _wff → _wff $` indicates two holes rather than one used twice; there is no
way to require that two positions be filled the same way.

When the rule and the references do not determine what belongs in a hole, the
line fails:

```
l1: $ _ctx ⊢ _wff $ by ax []
```

`ax` concludes `g , a ⊢ a`, and with nothing cited there is nothing to fix `g`.
The diagnostic reports the undetermined variable, exactly as it would for a line
whose bindings could not be inferred for any other reason.

Holes are allowed in the assertion of a proof line and in explicit
bindings. A binding with a hole leaves its variable to be inferred, and the
inferred value must have the shape the binding writes. Holes are rejected in
`.mm0` files, in reference lists, and in the bound-variable position of a
binder.

## Chains of equations

Holes are useful for equational reasoning. A chain of `eq_trans` steps, for
example, keeps its left-hand side fixed. A hole avoids repeating that side on
every line.

Here is a step-by-step proof of the lambda-calculus equation that
`conversion?` proved in the previous chapter. `beta` and `add_s` are rules
listed in that chapter; `eq_trans` and the congruence rules that lift an
equality into a surrounding term come from the theory's equality bundle.

```aufbau-proof prelude=lam-base,lam-rules
lemma add_two {x y: tm}: $ (λ x. λ y. (x + y)) · S0 · SS0 = SSS0 $
----
s1: $ (λ x. λ y. (x + y)) · S0 = (λ y. (S0 + y)) $ by beta
s2: $ (λ y. (S0 + y)) · SS0 = S0 + SS0 $ by beta
s3: $ S0 + SS0 = S (0 + SS0) $ by add_s
s4: $ S (0 + SS0) = SSS0 $ by suc_congr [add_z []]

r1: $ SS0 = SS0 $ by eq_refl
c1: $ _tm = (λ y. (S0 + y)) · SS0 $ by app_congr [s1, r1]
c2: $ _tm = S0 + SS0 $ by eq_trans [c1, s2]
c3: $ _tm = S (0 + SS0) $ by eq_trans [c2, s3]
c4: $ _tm = SSS0 $ by eq_trans [c3, s4]
```

The `s` lines prove individual equalities. The last four chain them
together, with each line extending by one step and stating only the new
right-hand side. Every `_tm` is the goal's left-hand side, `(λ x. λ y. (x +
y)) · S0 · SS0`. The compiler infers it from `app_congr` on `c1` and from
the preceding equality on each `eq_trans` line.

Substitution stays out of the proof entirely, although `beta` produces it:
`s1` cites a rule concluding `[x := S0] (λ y. (x + y))` but states the result
of carrying that substitution out. The substitution equations are registered as
rewrites, so the compiler applies them itself when it checks the line against
the rule.

This resembles a `calc` block in a proof assistant like Lean, but requires no
separate construct: these are ordinary proof lines using the same holes as the
context example above.

## Type inference

`auto?` can be applied to a goal that contains holes. It searches for a proof
of any instance of the goal, and the discovered proof determines what fills
each hole. A proof whose fill would make another line fail is not offered.
This can be used to perform, for example, simple type inference.

The following cell extends the natural deduction base with a simply typed
lambda calculus. A typing statement `t : A` is a formula, so a typing context
is an ordinary context of such statements. `λ x : A. t` abstracts a variable
of type `A`, `f · u` applies a function, and `⇒` builds function types,
since `→` is already implication.

```aufbau-proof prelude=nd-base
@@mm0
delimiter $ . : $;
--| @hole _ty
sort ty;
sort tm;
term arr (A B: ty): ty; infixr arr: $⇒$ prec 25;
term lam (A: ty) {x: tm} (t: tm x): tm;
notation lam (A: ty) {x: tm} (t: tm x): tm = ($λ$:20) x ($:$:12) A ($.$:0) t;
term app (f u: tm): tm; infixl app: $·$ prec 70;
term has_ty (t: tm) (A: ty): wff; infixl has_ty: $:$ prec 12;

axiom t_var (g: ctx) {x: tm} (A: ty): $ g , x : A ⊢ x : A $;
axiom t_lam (g: ctx) (A B: ty) {x: tm} (t: tm x):
  $ g , x : A ⊢ t : B $ > $ g ⊢ (λ x : A. t) : A ⇒ B $;
axiom t_app (g: ctx) (A B: ty) (f u: tm):
  $ g ⊢ f : A ⇒ B $ > $ g ⊢ u : A $ > $ g ⊢ f · u : B $;
@@auf
lemma compose (a b c: ty) {f k x: tm}:
  $ _ ⊢ (λ f : b ⇒ c. λ k : a ⇒ b. λ x : a. f · (k · x)) : (b ⇒ c) ⇒ (a ⇒ b) ⇒ a ⇒ c $
----
l1: $ _ ⊢ (λ f : b ⇒ c. λ k : a ⇒ b. λ x : a. f · (k · x)) : _ty $ by auto?
```

The search suggests

```
t_lam [t_lam [t_lam [t_app [t_var [], t_app [t_var [], t_var []]]]]]
```

The three `t_lam` steps move the bound variables' typings into the context,
the two `t_app` steps type the applications, and `t_var` reads each variable's
type from the context. The line itself never states the type: the search
determines it while building the proof. After accepting the suggestion, hover
`_ty` to see `(b ⇒ c) ⇒ (a ⇒ b) ⇒ a ⇒ c`, or use the **Fill in the holes** code
action to write it into the line. The lemma states the type only because a
proof's last line must match its statement.
