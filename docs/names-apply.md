# `names apply`: applying a statement up to `names`

This note studies `names apply c`. The tactic applies `c` when `c`'s
conclusion and the goal are equal only up to the equations `names`
decides, and it finds the arguments of `c` the user leaves out by
matching modulo those equations.

It covers:
- the problem;
- the classes of holes that can be solved, each with an algorithm and
  why it is correct;
- the limits, with examples;
- the mechanism;
- the cost;
- what it covers in the examples;
- a plan in stages, and the decisions it needs.

The code is the `names apply` section of `NamesTac.v`, with
`short_lift` in `SingleNames.v`. The tests are in `Tests/ApplyTests.v`.
The experiments behind the figures were scratch files and are not
kept. Todo item 2 and decision D1 point here.

## 1. The problem

### What is given

- **The goal `G`.** A proposition in which `names` reads adjustments,
  terms, contexts and usage vectors.
- **The statement `c : ∀ x₁ … xₙ, P₁ → … → Pₖ → C`.** Some of the
  `xᵢ` are given by the user and the others are left out.

`names apply c` instantiates each `xᵢ` that a later binder or `C`
depends on with an evar, called a **hole**, up to the first premise.

### What is wanted

Values `θ` for the holes such that `C θ` and `G` are equal in `names`'
theory `E`:
- adjustment composition, lifts, entries, weakenings, openings and
  their laws;
- the context and usage-vector laws of the passes.

`names` decides `E` by normal forms. Two expressions are equal in the
free algebra exactly when their normal words agree (completeness,
`docs/names.md` section 1, CFree). So the problem is a matching
problem modulo `E`: find `θ` with `nf(C θ) = nf(G)`. `G` has no holes,
or only evars of its own, which are atoms (section 3.6).

After `θ` is found, the tactic does what it did before:
- it puts `c θ` in normal form with `names in`;
- it applies the result;
- it puts the premises left as goals in normal form;
- it adds the holes the user left as new goals.

Because a candidate is checked when `C θ` is normalised and applied, an
algorithm only has to *produce* a candidate. The check is free. This is
the **guess and check** principle the rest of the note relies on:

- **Soundness** comes from the kernel and never from the solver.
- **Completeness for a class** means: if a solution exists, the solver
  guesses one that passes the check.
- **Most generality** matters only where there are several solutions.

### Holes as atoms

`names` reads an evar as it reads any term it does not know: as an
**atom** (an adjustment atom, a term atom, a label atom). So the
statement with its holes can be put in normal form as it stands.

Experiment E1 put typical shapes through `names`, with the hole an
ordinary variable standing for it (`s`, an atom).

| expression | normal form `names` shows |
|---|---|
| `subst s (subst ⟦ · \ x ⟧ b)` (`o ⨾ ?σ`) | `subst ⟦ · as x⟨\| s ⟩ \| ⟦ \ x as _ ⟧ ⨾ s ⟧ b` |
| `subst s (subst ⟦ x \ y ⟧ t)` | `subst ⟦ x as y⟨\| s ⟩ \| ⟦ \ y as _ ⟧ ⨾ s ⟧ t` |
| `subst ⟦ \ x as _ ⟧ (subst s t)` (`?σ ⨾ q`) | `subst (s ⨾ ⟦ \ x as _ ⟧) t` |
| `subst ⟦ x := u ⟧ (subst s t)` | `subst (s ⨾ ⟦ x := u ⟧) t` |
| the goal `subst ⟦ · \ x ⟧ (subst (lift h) b)` | `subst ⟦ · \| G \ x \| G[h] ⟧ b` |

Three things follow.

1. **An atom on the right of known steps is spread over the word.**
   `o ⨾ ?σ` becomes a cell for the bound variable whose payload is
   `?σ` (`x⟨| ?σ ⟩`, `x` looked up through `?σ`), followed by the rest
   `⟦ \ x as _ ⟧ ⨾ ?σ`. The hole occurs twice in the normal form.
2. **An atom on the left of known steps stays a block.** `?σ ⨾ q`
   stays as it is: no law moves steps of `q` past an atom.
3. **The goal side is displayed with shared definitions** (`G \ x |
   G[h]`), and some solutions are read off that display (section 2.6).

### The residual equations

Matching `nf(C)` against `nf(G)` position by position (the walk of
`na_walk`) leaves equations of these shapes. Here `p` and `q` are known
words, `g` is the goal's word at that position, and `?σ`, `?t`, `?x`,
`?Γ`, `?A` are holes.

| shape | where it comes from |
|---|---|
| `p ⨾ ?σ ⨾ q = g` | a substitution lemma or induction hypothesis: `subst ?σ (subst o t)`, `?σ` composed with known steps |
| `?σ = g` | `subst ?σ t` against `subst g t`, or a bare argument |
| `subst a ?t = subst g t₀` | a term hole under a known adjustment (`?B` in `subst ⟦ · := C ⟧ ?B`) |
| `⟦ · \ ?x ⟧` inside `p` | a label hole in an opening |
| `?Γ & x ~ ?A = Δ` | a context hole (premises and conclusions over contexts) |
| `ucons ?u x ?r = w`, `?u + v = w`, `?q · v = w` | usage-vector holes |

A hole can occur in several of these at once, both in `C` and in
premises.

## 2. What can be solved

### 2.1 Invertible steps around a hole: `p ⨾ ?σ ⨾ q = g`

**Algorithm.** Suppose:
- `p` has a **pre-inverse** `p̄`, meaning `p̄ ⨾ p = id`;
- `q` has a **post-inverse** `q̄`, meaning `q ⨾ q̄ = id`.

Then the candidate is `?σ := p̄ ⨾ g ⨾ q̄`.

**Correctness.** If any `σ` solves the equation, then
`σ = p̄ ⨾ p ⨾ σ ⨾ q ⨾ q̄ = p̄ ⨾ g ⨾ q̄`. So the candidate is the only
possible solution. Checking it, which `names` does anyway, decides
whether a solution exists. The class is decidable and its solutions
are unique.

**The table of inverses.** It needs no search. Each step of a context
form has its inverse written as another context form.

| step | pre-inverse `p̄` (`p̄ ⨾ p = id`) | post-inverse `q̄` (`q ⨾ q̄ = id`) |
|---|---|---|
| opening `⟦ · \ x ⟧`, `⟦ ·; · \ x; y ⟧` | closing `⟦ x \ · ⟧`, `⟦ x; y \ ·; · ⟧` | the same |
| closing `⟦ x \ · ⟧` | opening `⟦ · \ x ⟧` | the same |
| renaming `⟦ x \ y ⟧` | `⟦ y \ x ⟧` | the same |
| entry `⟦ x := u ⟧` | weakening `⟦ \ x as _ ⟧` | none: see 2.3 |
| contraction `⟦ x as x⁰ ⟧` | weakening `⟦ \ x as _ ⟧` | none |
| weakening `⟦ \ x as _ ⟧` | none: see 2.2 | contraction `⟦ x as x⁰ ⟧` |
| lift `⟦ x \| a ⟧`, `⟦ · \| a ⟧` | `⟦ x \| ā ⟧`, `ā` the pre-inverse of `a` | `⟦ x \| ā ⟧`, `ā` the post-inverse of `a` |
| `a ⨾ b` | `b̄ ⨾ ā` (pre-inverses) | `b̄ ⨾ ā` (post-inverses) |
| an atom | none | none |

Two points about the table:
- Bijections (openings, closings, renamings, and lifts of them) are on
  both sides.
- Entries and contractions are only surjective, so they have only a
  pre-inverse. Weakenings are only injective, so they have only a
  post-inverse.

**Implemented now:** `divide` handles the openings `⟦ · \ x ⟧` and
`⟦ ·; · \ x; y ⟧` on the left of `?σ`. With the opening `o` and
`?σ` given by `subst ?σ (subst o t)` against `subst g t`, the
candidate is `?σ := ⟦ x \ · ⟧ ⨾ g`.

How the candidate is then shown:
- When `g` is the goal's `⟦ · | G \ x | G[σ] ⟧`, `names` writes the
  candidate as `⟦ x | σ ⟧`.
- `short_lift` in `fill_step` makes `⟦ x | σ ⟧` the short form
  `⟦ x | R \ x | R[σ] ⟧`, so that it costs as little as a lift in
  later relation steps (section 5).

### 2.2 A weakening on the left: `⟦ \ x as _ ⟧ ⨾ ?σ = g`

`⟦ \ x as _ ⟧` is injective, so it has no pre-inverse. `?σ` is fixed
on every variable but `x⁰`, which the weakening never reaches.

**Solution.** `?σ := ⟦ x := ?r | g ⟧`, where `?r` is a **fresh hole**
for the result `x⁰` is sent to.

**Correctness.** `⟦ \ x as _ ⟧ ⨾ ⟦ x := r | g ⟧ = g` for every `r`.
Conversely, any solution `σ` is `⟦ x := σ(x⁰) | g ⟧`. So this is the
most general solution: every solution is an instance of it.

**In practice.** `?r` is either fixed by another occurrence of `?σ`
or left to the user as a new goal, as `eapply` leaves an evar. A
premise such as `?σ ∷ Γ & x ~ A ⇒ Δ` does not fix it: it only becomes
something to prove about `?r`. With a term hole it is a term
of the target scope.

### 2.3 An entry on the right: `?σ ⨾ ⟦ x := u ⟧ = g` (and `subst ⟦ x := u ⟧ ?t = subst g t₀`)

`⟦ x := u ⟧` has no post-inverse, and the solutions are not unique.
`?σ` may send each variable `v` to any term that becomes `g(v)` once
`x⁰` is replaced by `u`. Each choice of which occurrences of `u` in
`g(v)` to abstract gives one solution. This is second-order matching
of `?B[u/x] = t`, restricted to a single variable. It is decidable
with finitely many solutions (at most `2^k` for `k` occurrences), but
there is no most general one.

Two solutions are canonical:
- **Trivial.** `?σ := g ⨾ ⟦ \ x as _ ⟧`. It abstracts nothing and
  always exists.
- **Abstract where `g` binds.** `?σ := ⟦ x | ⟦ \ x as _ ⟧ ⨾ g ⟧`,
  checked by `g(x⁰) = u`. It sends `x⁰` back to `x⁰` and abstracts
  exactly the variable whose image is `u`. This is what typing rules
  mean.

The type application case shows why the second is the one wanted.
`T_TApp` concludes `… ⊢ tapp t C ~ subst ⟦ · := C ⟧ B`. Against the
goal `subst ⟦ · := subst ρ C ⟧ (subst (lift ρ) B)`, the wanted `?B`
is `subst (lift ρ) B`, which is
`subst ⟦ · | ⟦ \ · as _ ⟧ ⨾ g ⟧ B` with `g = ⟦ · := subst ρ C | ρ ⟧`.
The trivial solution gives `?B` without the bound variable. Its
premise `t : all A ?B` is then false.

**Implemented now:** `under_single`, for the term hole under a
singleton `⟦ · := v ⟧`: `?t := subst ⟦ · | ⟦ \ · as _ ⟧ ⨾ g ⟧ t₀`.
The check `g(·⁰) = v` is done by `names` and `apply`.

**Status.** This is a canonical choice and not a most general solution.
It is sound, because it is checked, but it is complete only for goals
where the bound variable is sent to `u` itself.

### 2.4 The identity: `subst ?σ t = t`

In the free algebra, `subst σ t = t` for an atom `t` only when
`σ = identity`. So the hole is `identity`, and the solution is unique.

`narrow_last` (`sub_narrow`) and `ctx_conv` (`substitution`) need
this. In the examples the user gives `identity` there. The walk could
fill it in, as the `?σ = g` case with `g` the empty word.

### 2.5 Bare holes: `?σ = g`, `?Δ = Δ`

A hole met where the goal has a term at the same position, outside any
substitution, takes that term. It is unique, and it is plain
unification.

Because these holes are filled last (round 1 of `na_walk`), an
adjustment is not taken from a place where it is not the adjustment of
a substitution (`ctx_subst ?σ Γ`).

### 2.6 The opening's name: `⟦ · \ ?x ⟧`

In `subst ?σ (subst ⟦ · \ ?x ⟧ b)` against `subst g b`, **any** label
`x` gives a solution, `?σ := ⟦ x \ · ⟧ ⨾ g`, because openings are
alpha-invariant. The conclusion does not constrain `?x`. The premises
do, for example the context `Δ' & ?x ~ A` of an induction hypothesis
that must be the goal's.

**The canonical choice.** Choose the label `g` sends the bound
variable to. Then `?σ` is the short lift `⟦ x | σ ⟧`, and the premise
context is the goal's `Δ & x ~ A`.

**Implemented now:** `shown_bound` reads it off `names`' display of
`g`, either `⟦ · | G \ x | G[h] ⟧` (with `h` read again for `·¹`) or
`⟦ · \ x ⟧`.

When `g` sends `·⁰` to a term, there is no label to choose. The tactic
then fails and the user gives it (test in `ApplyTests.v`).

**Status.** Sound, because any label gives a solution. Its usefulness
rests on a heuristic that is right for induction hypotheses under
binders. It depends on the display's shapes.

### 2.7 Usage vectors

- **`ucons ?u x ?r = w`.** The solution is `?u := utail x w`,
  `?r := uhead x w`. It is unique, because `ucons`, `utail` and `uhead`
  form a bijection between the vector and the pair (tail, head), and
  `names`' usage pass normalises `ucons (utail x w) x (uhead x w)` to
  `w`.
- **`?u + v = w` and `?q · v = w`.** Not solvable: there is no
  subtraction or division in a semiring, and there may be no solution
  or several. They stay holes.

In `Graded.v`, `eapply subusage` puts an inequality in their place,
and the goal then has evars: see section 3.6.

### 2.8 Context holes: `?Γ & x ~ ?A = Δ`

Contexts are lists of named entries in which entries with different
labels commute.

**Solution.** Take the outermost `x`-entry of `Δ`, moving it past
entries whose labels are decided distinct from `x`. `?A` is its type
and `?Γ` is the rest. This is unique when every label in between is
decided distinct.

It fails when:
- `Δ` reaches an atom (an opaque `Γ₀`) before an `x`-entry; or
- a label in between is undecided (an atom against `x`).

With a label hole, `?Γ & ?x ~ ?A = Δ` has a solution for each label
that is outermost for that label, so the solution is not unique
(section 3.1).

**Not implemented.** In every example so far, the context is a bare
argument (2.5) or a premise.

### 2.9 A hole occurring several times

**Algorithm.**
1. Solve each hole at one occurrence that is in a solvable class,
   unique classes first (2.1, 2.2, 2.4, 2.5, 2.7, 2.8).
2. Then solve the canonical ones (2.3, 2.6).
3. Instantiate.
4. Let the check, `names` and `apply`, verify all the other
   occurrences.

**Correctness.** If a unique class gives the value, every solution has
that value, so nothing is lost. A canonical choice made before another
occurrence fixed the hole can be the wrong one. That is why canonical
choices come last.

The three rounds of `na_walk` are a first approximation of this order:
1. round 0: adjustments at substitutions, with the label read just
   before;
2. round 1: bare holes;
3. round 2: a term under a singleton.

## 3. Limits

### 3.1 No unique solution

| case | example | what is done |
|---|---|---|
| label in an opening | `IH : ∀ y τ, … subst τ (subst ⟦ · \ y ⟧ b)` | canonical: the label `g` binds (2.6); fails if there is none |
| entry on the right / `?B[u/x]` | `T_TApp`'s `subst ⟦ · := C ⟧ ?B` | canonical: abstract where `g` binds (2.3); the trivial solution is never taken |
| weakening on the left | `subst ?σ (subst ⟦ \ x as _ ⟧ t)` | most general, with a fresh hole (2.2) |
| context with a label hole | `?Γ & ?x ~ ?A = Γ & x ~ A & y ~ B` | two solutions: not solved |
| sums and scalings of usage | `?u + v = w` | not solved |
| a hole only premises mention | `env_under …` in `Graded.v`, `Linear.v` | nothing in the conclusion fixes it: given by the user, or left as a goal |

### 3.2 No solution

The check fails, and the error shows the statement and the goal in
normal form. Examples:
- a term hole under `⟦ · := u ⟧` when `g` sends no variable to `u` and
  the trivial solution does not apply;
- a context with no `x`-entry.

### 3.3 Higher order

Holes applied to bound variables (`∀ x, P (?f x)`), and holes inside a
`fun` under an operation `names` sees through, are not first-order
matching modulo `E`. A premise with `∀` is left as a goal, as it is
now. Only the singleton case of 2.3 is handled.

### 3.4 An opening under a known adjustment of another sort

In `tsubstitution`'s term-binder case, the induction hypothesis's
conclusion has the term opening `⟦ · \ ?x ⟧` under `tsubst ρ`, with `ρ`
a *type* substitution that the user gives. There is no adjustment hole
at that substitution, so `fill_open` is never reached, and the user
writes `names apply (IH x ρ Δ' Hρ)`.

The goal has the two substitutions in the order `names` gives them, so
the walk, which compares heads, does not meet the two openings at the
same place. Solving this needs the statement in normal form with its
holes as atoms (mechanism M2, section 4). Alternatively, a rule could
read labels at any opening that `names` shows at the same position.

### 3.5 Heads that differ: `wfk` against `wf`

The walk compares heads. When the statement's head is not the goal's
(`wfk Δ A k`, defined as `wf Δ A`, in `SystemFTyping.v`), it unfolds
the statement once with hnf, and never the goal. Whether a reduction
of the statement fits the rule on reductions is decision 3 of section 8.

The alternative is to state the induction hypothesis with the goal's
head (D1).

### 3.6 Evars in the goal

`names` reads them as atoms, and `apply` unifies them with the
statement's terms after both are normalised. This worked in
`Graded.v`'s `eapply subusage; [names apply (instantiate …)|…]`, where
the usage vector is an evar of the goal.

The risk: an evar that is later instantiated to something not in normal
form leaves a goal `names` would have rewritten. That is no worse than
`eapply`.

### 3.7 Statements that need reduction outside `E`

An induction hypothesis of a substitution lemma concluding
`subst ρ (all A B)` is not in `E`'s reach.

`names` does not push a substitution through a constructor (`docs/names.md`, step 0); that is
reduction of the syntax's substitution function. That is why the
examples write `cbn; names` on goals. The goal, after the user's `cbn`,
has `all (subst ρ A) (subst ⟦ · | ρ ⟧ B)`, and the statement has
`subst ρ (all A B)`. No choice of holes makes the two equal in `E`.

**Implemented now:** when `apply` fails, the statement, and only the
statement, is reduced with `cbn` and put in normal form again
(`T_TApp`, test in `ApplyTests.v`). The goal is never reduced.

This is a `cbn` on a hypothesis that the tactic made. Whether the rule
"no `cbn` on the goal" allows it is a decision (section 8).

### 3.8 Dependence on the display

The label (2.6) is read off the shapes `names` displays. If the display
changes, `shown_bound` finds nothing and the user gives the label.

M2 (section 4) reads the word instead of the display and would not
depend on its shapes.

## 4. Mechanism

**The current tactic, after this study** (commit 363b2ad):
1. `names` on the goal (call 1);
2. the walk (`na_walk`), on the *raw* statement against the
   *normalised* goal, with a fixed table:
   - `divide` (2.1);
   - `fill_open` / `shown_bound` (2.6);
   - `under_single` (2.3);
   - bare unification (2.5);
3. `names in` on the instantiated statement (call 2);
4. `apply`; on failure, `cbn` on the statement and `names in` again
   (call 2′);
5. `names` on the premises left (call 3).

### M1: extend the table in the walk

Add to the walk:
- the full inverse table of 2.1: any number of binders, renamings,
  entries, contractions, lifts and compositions;
- post-inverses for `?σ ⨾ q` (weakenings, bijections);
- the weakening-left rule with a fresh hole (2.2);
- the identity rule (2.4);
- `ucons` (2.7);
- the ordering of 2.9.

| | |
|---|---|
| Extra `names` calls | none |
| Gains | all of 2.1–2.7 when the known steps are written in the statement as context forms, which is how induction hypotheses and lemmas are stated |
| Loses | cases where the hole's neighbours appear only after normalisation (3.4) |
| Cost | as now |

### M2: holes as atoms, a residual solver on normal words

1. Put the statement with its holes in normal form (`names in`, where
   holes are atoms; one more call).
2. Match the words position by position.
3. Solve the residual equations of section 1 on the words, with an
   inverse of words written in Gallina. Each step's inverse comes from
   the table, and an atom has none.
4. Instantiate, then normalise again to check (call 2 as now).

| | |
|---|---|
| Gains | 3.4; independence from the display (3.8); one algorithm for all positions |
| Costs | one more `names` call on the statement, and a reflected solver and its correctness lemma (the word inverse is a left inverse: `inv w ⨾ w = id` when defined) |

### M3: a single `names` call

1. Compute `θ` from the raw goal (M1's table, no normal form).
2. Run `names` once on `C θ → G`.
3. Introduce and apply.

| | |
|---|---|
| Measured | about 10% of the tactic's time saved on `STLC`'s binder case (section 5), but `Qed` is slower and the totals are equal |
| Loses | everything read off the goal's display (2.6, the short lift) |

**So a single call does not pay.** The extra time against a hand
cast comes from *what* is normalised, not from the number of calls
(section 5).

### M4: an automatic cast

The hand casts this tactic replaces are cheap because they normalise
only the differing subterms: `conv` lemmas with an equation per
differing argument, each closed by `names; same_form`.

`names apply` could do the same:
1. Walk `C θ` and `G` (same heads).
2. Abstract the positions where they differ into a context `K`.
3. Refine with `eq_rect` over `K`, a Gallina term with no setoid
   rewriting.
4. Prove each equation with `names`.

Premises of `c` would then be left as they are and not normalised
(the casts did the same). The hand casts are this mechanism written
out, so their cost (section 5) is its estimate. It is not
prototyped.

## 5. Cost

**Per case** (`STLC`'s binder case, `LAM`, 30 copies; milliseconds for
the tactic plus `Qed`):

| version | tactic | `Qed` |
|---|---|---|
| hand cast, IH at `⟦ x \| R \ x \| R[σ] ⟧` | 43–46 | 18 |
| hand cast, IH at `⟦ x \| σ ⟧` | 75 | 25 |
| `names apply`, before `short_lift` | 96–102 | 25 |
| `names apply`, now | 62–65 | 19–20 |
| M3: one `names` on `statement → goal` | 58 | 23 |
| only the conclusion normalised, premise as a goal | 75 | 21 |

Where the 62–65 ms go:

| step | ms |
|---|---|
| `names` on the goal | 23 |
| statement, `names in` and `apply` | 40 |
| the premise (the relation goal) | 5.6 |
| `Qed` | 23 |

The biggest single gain was `short_lift`. The relation goal
`⟦ x | σ ⟧ ∷ Γ & x ~ A ⇒ Δ & x ~ A` took 53 ms with the lift written
`⟦ x | σ ⟧` and 9.7 ms with `⟦ x | R \ x | R[σ] ⟧`. `fill_step` now
reads the first as the second, and the step takes 8.5 ms (5.6 in
place).

The study's changes therefore bring `names apply` from about 2× the
cheapest hand cast to about 1.35×, counting the tactic alone. With
`Qed` the totals are 81–85 ms against 61–64.

**Per file** (`rocq compile` of the example alone, minimum of 3 runs,
in ms):
- A: the base commit 4d6d5e0;
- B: commit 363b2ad, with the core changes and the examples as in A;
- C: B with the examples rewritten to use `names apply` (commit
  9fccd47, section 6).

| file | A | B | C | C against A |
|---|---|---|---|---|
| `STLC.v` | 764 | 720 | 812 | +6% |
| `SystemFTyping.v` | 2976 | 2910 | 3297 | +11% (+12% on a second run) |
| `FSubTyping.v` | 4233 | 4039 | 4531 | +7% |
| `FSubPure.v` | 4370 | 4511 | 4682 | +7% |
| `FSubSub.v` | 1963 | 2003 | 1865 | −5% |
| `Graded.v` | 3815 | 3715 | 3919 | +3% |
| `Linear.v` | 746 | 833 | 824 | +10% |
| `LambdaPi.v` | 1402 | 1476 | 1459 | +4% |
| `QTT.v` | 2444 | 2303 | 2285 | −7% |
| `DTT.v` | 2335 | 2413 | 2639 | +13% (−6% on a second run) |

C here is commit 9fccd47, without the six further casts of commit
0e13ee2.

**How much is noise.** B against A ranges from −6% to +12%, and the
examples are the same in both:
- `Linear.v`'s +12% in B is outside its sentences: `rocq compile -time`
  gives the same time for each sentence in A and B, so it is start-up.
- `DTT.v` changed sign between two runs.

So differences under about 6% are noise.

B against A measures the core changes alone: they cost nothing
measurable. C against A is the cost of the rewritten examples, which is
D1's question:
- `SystemFTyping.v` is 11–12% slower, the most of all;
- `STLC.v`, `FSubTyping.v` and `FSubPure.v` are 6–7% slower;
- the other files are within noise.

Before this study, D1 measured 8–18% for the three binder-case files
with `names apply (IH x)` against the older rewrites.

## 6. Coverage

The coverage was checked by rewriting the examples, in commit 9fccd47
and commit 0e13ee2, both reverted in commit 770cd18 (the task was a study,
not a rewrite of the examples). The full build passes with them.

**`names apply` uses and cast lines in the examples:**
- `names apply` uses: 40 in A, 89 in C.
- Lines with a cast (`conv _`, `same_form`): 95 in A, 17 in C.
- Of those 17:
  - 6 go too (`QTT.v`'s `typing0_along`, `DTT.v`'s three `retype`;
    commit 0e13ee2);
  - 6 are `same_form` on goals, not casts;
  - 5 are left: `FSubTyping.v`'s `P_Rcd` and `NbE.v`'s `R_conv`.

**Todo item 14's casts:**

| file | case | what replaces the cast | needs |
|---|---|---|---|
| `STLC.v` | `LAM` | `names apply IH` | 2.1, 2.6 |
| `STLC.v` | `weakening1`, `renaming1`, `renaming1'`, `LAM'` | `names apply (weakening H)`, … | 2.5 |
| `SystemFTyping.v` | `VAR` | `names; names apply (VAR …)` | — |
| `SystemFTyping.v` | `LAM`, `APP`, `TLAM` | `cbn; names; apply …` | nothing: the cast was there because the elaborated `B` was a raw `fix` that `names` cannot read |
| `SystemFTyping.v` | `TAPP` | `cbn; names; names apply TAPP; [names apply IH; …\|…]` | 2.3, 3.7 |
| `SystemFTyping.v` | corollaries | `names apply (tsubstitution H)`, `(trenaming H)`, `(tinstantiate …)`, `(instantiate …)` | 2.5 |
| `FSubTyping.v`, `FSubPure.v` | `T_Var`, `T_Abs`, `T_App`, `T_TAbs` | as `SystemFTyping.v` | — |
| `FSubTyping.v`, `FSubPure.v` | `T_TApp` | `cbn; names; names apply (T_TApp _ _ _ (subst ρ A)); [names apply IH; exact Hρ\|…]` | 2.3, 3.7 |
| `FSubTyping.v`, `FSubPure.v` | `P_Var` | `cbn; names; apply P_Var; …` | the `lsub` arity fix |
| `FSubTyping.v`, `FSubPure.v` | `pmconv`, `pinstantiate`, `instantiate`, `tinstantiate`, `sub_instantiate` | `names apply Ht`, … | 2.5 |
| `FSubTyping.v` | `P_Rcd` | — (left) | `rsubst` on field lists is not read by `names` |
| `FSubPure.v`, `FSubSub.v` | `narrow_last` | `names apply (sub_narrow H identity (tcons Δ x P))` | 2.4 (given now) |
| `Graded.v`, `Linear.v` | renaming / weakening corollaries, `instantiate` under `eapply subusage` | `names apply (renaming H _ _ _ _ (env_under …))`, … | 2.5, 3.6 |
| `LambdaPi.v` | corollaries | `names apply …` | 2.5 |
| `QTT.v` | `uk_psh` casts, the binder case, `APP`, `instantiate`, `open_any`, `typing0_along` | `names apply (IH x _ _ _ _ (lgreatest_lunder …) (tenv_under …))`, … | 2.1, 2.5 |
| `DTT.v` | `ctx_conv`, `retype` casts | `names apply (substitution H identity (tcons Γ x A'))`, `names apply (renaming H)`, `names apply Hi` | 2.4 (given), 2.5 |
| `NbE.v` | `R_conv` | — (left) | `R_conv` is the example's own conversion, not an equation |

**Uses of `names apply (IH x)`.** All 23 uses of `names apply (IH x)`
or `(IH2 x)` become `names apply IH` (2.6). Where the opening is under
a given type substitution (3.4, `tsubstitution`'s term-binder cases),
the call stays `names apply (IH x ρ Δ' Hρ)`.

**Arguments only premises mention** (`env_under …`, `lgreatest_lunder
…`) are still given (3.1).

## 7. Plan

**Stage 1 (done, commit 363b2ad).**
- The opening's name read off the goal (2.6).
- The term under a singleton (2.3).
- The statement reduced with `cbn` when it does not apply (3.7).
- `short_lift` in `fill_step`.
- The `lsub`/`gfsub` arity fix in `root_form` and `sub_head`.
- Tests in `ApplyTests.v`.

**Stage 2: adopt in the examples.** Re-apply commits 9fccd47 and 0e13ee2
if D1 accepts their cost (section 5), then update todo items 2 and 14.
This is mechanical: each line is listed in section 6.

**Stage 3: M1, the full table in the walk.**
- The inverse table of 2.1 written as a function from a context form
  to its inverse: any number of binders, renamings, entries,
  contractions, lifts and compositions.
- Post-inverses.
- The weakening-left rule with a fresh hole (2.2).
- The identity rule (2.4).
- `ucons` (2.7).
- The ordering of 2.9: unique classes first, canonical ones last.
- An error that names the holes not solved and why.
- Each class gets a test in `ApplyTests.v`.
- No extra `names` call.

**Stage 4: cost.** Prototype M4, the automatic cast. Measure it
against the hand casts and the current `names apply` on the files of
section 5. If it reaches the hand casts' cost, it answers D1.

**Stage 5 (only if needed): M2.** This is the reflected residual
solver on normal words, with its correctness lemma. Do it only if 3.4
(openings under another sort's substitution) or the display dependence
(3.8) matters in practice.

## 8. Decisions

1. **Cost (D1).** The rewritten examples are up to 11–12% slower per
   file than the base (`SystemFTyping.v`; 6–7% for `STLC.v`,
   `FSubTyping.v`, `FSubPure.v`), and a binder case takes about a
   third more time than with the cheapest hand cast. Either accept
   that, or wait for stage 4.
2. **Canonical choices.** Should `names apply` pick a solution when
   several exist?
   - The label `g` binds (2.6).
   - The abstraction where `g` binds (2.3).

   Both are checked, so they are sound. They may pick a solution the
   user did not mean, and they fail rather than guess when nothing is
   canonical.
3. **Reducing the statement.** `cbn` on the statement (3.7) and hnf on
   its head (3.5) are reductions of a hypothesis the tactic makes, never
   of the goal. Is that within the rule? The alternative for 3.5 is to
   state the induction hypothesis with the goal's head. For 3.7 there is
   no alternative short of a cast.
4. **Adopting the example rewrites** (stage 2). They are reverted here
   because the task was a study.
