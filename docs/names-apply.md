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

The code is the `names apply` section of `NamesTac.v`. The tests are
in `Tests/ApplyTests.v`.
The experiments behind the figures were scratch files and are not
kept. Decision D1 points here.

**What is implemented now.** The study was followed by the decisions
of section 8. The tactic solves only what has a unique solution:
- the rules kept are 2.1 (the full inverse table, pre- and
  post-inverses, with `⟦ x \ · ⟧ ⨾ lift s ⨾ ⟦ · \ x ⟧` written
  `⟦ x | R \ x | R[s] ⟧`), 2.2 (the weakening on the left, with a fresh hole),
  2.4 (the identity), 2.5 (bare holes) and 2.7 (`ucons`), unique
  classes first (2.9);
- the canonical choices are gone. The opening's name (2.6) is left a
  hole, as `eapply` leaves an argument: an atom for `names`, a goal
  of the user's after the premises, fixed by unification where
  something fixes it (a premise the user closes with `exact H`, the
  conclusion where no adjustment hole takes the opening), else left
  open; `names apply (IH x)` still gives it. The term under a
  singleton (2.3: `T_TApp`'s `B`) is given through the induction
  hypothesis;
- there is no `cbn` and no full reduction of the statement (3.5, 3.7):
  the conclusion and the goal are walked together, unified up to
  conversion where they differ (the statement's head unfolded once
  when it is another constant than the goal's), and a part that does
  not convert is proved equal by `names` as an equation, the goal
  moved along it (M4, an automatic cast on that part only);
- `names` on the goal and on the statement whole is kept as the
  fallback when this fails.

Sections 4, 5 and 7 say what changed; the rest is the study as it
was.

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
| `subst s (subst ⟦ · \ x ⟧ b)` (`o ⨾ ?σ`) | `subst (⟦ · \ x ⟧ ⨾ s) b` |
| `subst s (subst ⟦ x \ y ⟧ t)` | `subst (⟦ x \ y ⟧ ⨾ s) t` |
| `subst ⟦ \ x as _ ⟧ (subst s t)` (`?σ ⨾ q`) | `subst (s ⨾ ⟦ \ x as _ ⟧) t` |
| `subst ⟦ x := u ⟧ (subst s t)` | `subst (s ⨾ ⟦ x := u ⟧) t` |
| the goal `subst ⟦ · \ x ⟧ (subst (lift h) b)` | `subst ⟦ · \| G \ x \| G[h] ⟧ b` |

Three things follow.

1. **An atom on the right of known steps stays a block.** `o ⨾ ?σ`
   stays as it is: what follows `as` in a context form is a slot, never
   a variable, so no entry looks `x` up through `?σ`, and the hole is
   not spread over the word (when the experiment was run, such
   entries existed and the hole occurred twice in the normal form).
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
| contraction `⟦ x as a; x as a \ x as a ⟧` | weakening `⟦ \ x as _ ⟧` | none |
| weakening `⟦ \ x as _ ⟧` | none: see 2.2 | contraction `⟦ x as a; x as a \ x as a ⟧` |
| lift `⟦ x \| a ⟧`, `⟦ · \| a ⟧` | `⟦ x \| ā ⟧`, `ā` the pre-inverse of `a` | `⟦ x \| ā ⟧`, `ā` the post-inverse of `a` |
| `a ⨾ b` | `b̄ ⨾ ā` (pre-inverses) | `b̄ ⨾ ā` (post-inverses) |
| an atom | none | none |

Two points about the table:
- Bijections (openings, closings, renamings, and lifts of them) are on
  both sides.
- Entries and contractions are only surjective, so they have only a
  pre-inverse. Weakenings are only injective, so they have only a
  post-inverse.

**Implemented now:** the whole table, as `inv` in `NamesTac.v`, on
context forms (any number of binders in an opening or a renaming
written as one form). A hole with a known chain on either side,
`subst q (subst ?σ (subst p t))` against `subst g t` (`t` the same),
takes `p̄ ⨾ g ⨾ q̄`; a term hole under known steps,
`subst a ?t` against `subst g t₀`, takes `subst (g ⨾ ā) t₀`, `ā`
the post-inverse. Where the candidate has `⟦ x \ · ⟧ ⨾ lift s ⨾
⟦ · \ x ⟧`, or `⟦ x \ · ⟧ ⨾ ⟦ · | G \ x | G[s] ⟧` (the same lift as
`names` shows it), it is written `⟦ x | R \ x | R[s] ⟧`, the same
substitution, which `names` reads at the cost of a lift (section 5;
the study's `short_lift` in `fill_step`, which did this inside
`names`, is not needed any more and is gone). The candidate is
checked by the equation of the part (section 4).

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

**Status.** This is a canonical choice and not a most general solution.
It was implemented in the study (`under_single`) and removed: the user
gives `?B`. In `T_TApp` it comes with the induction hypothesis, after
the user's `cbn in H` (the substitution pushed through `all` is the
user's, not the tactic's).

### 2.4 The identity: `subst ?σ t = t`

In the free algebra, `subst σ t = t` for an atom `t` only when
`σ = identity`. So the hole is `identity`, and the solution is unique.

`narrow_last` (`sub_narrow`) and `ctx_conv` (`substitution`) need
this. In the examples the user gives `identity` there. **Implemented
now**, as the `?σ = g` case with `g` the empty word, tried after the
holes whose goal side has a substitution, and not when `t`'s head is a
constructor (`subst ?σ star` against `star` has any `?σ`).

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

**Status.** Sound, because any label gives a solution, but a choice.
It was implemented in the study (`shown_bound`, reading the label off
`names`' display of `g`) and removed.

**Now: a hole left to the user.** `names apply IH` makes `?x` a hole
like any other argument, but does not look for it:
- the chain rule (2.1) takes `⟦ · \ ?x ⟧` as a known step with an
  atom for a label, so `?σ := ⟦ ?x \ · ⟧ ⨾ g`, written
  `⟦ ?x | R \ x | R[s] ⟧` where `g` is a lift then `⟦ · \ x ⟧` (the
  same substitution as `⟦ ?x \ · ⟧ ⨾ lift s ⨾ ⟦ · \ x ⟧`);
- `names` proves the conclusion's equation with `?x` an atom: `⟦ · \
  ?x ⟧ ⨾ ⟦ ?x \ · ⟧` cancels, the two `?x` being `Constr.equal`, and
  nothing else about `?x` is needed;
- `apply`, then `names` on the premises, with `?x` in them, then `?x`
  added as a goal after the premises (as `eapply` leaves an argument;
  not shelved). When the user's tactic on a premise instantiates it
  (`exact H`, `eassumption`), the goal is closed with it.

**What `names` decides about `?x`.** Nothing that is not proved. A
label atom is entered in the atom table by `Constr.equal`
(`tbl_add`), so `?x` is equal only to itself; two labels are decided
distinct only by a literal comparison or a fact `label_lt` in the
context (`collect_facts`, `LabelDec.ldec`), and no fact mentions a new
evar. So the context and usage normalisers do not exchange an entry
`?x ~ A` with another, do not make a look-up past it (`Δ & ?x ~ A ∋
y` stays), and do not decide `x <> ?x`: every decision is the
reflected one, its proof checked by the kernel for any value of the
atom, so it stays valid once `?x` is instantiated. Tests in
`ApplyTests.v`: a context `Δ & ?y ~ tt & z ~ tt` keeps its order, a
look-up past `?y` is not made. (`names`' own `Std.unify` calls are on
evars it makes itself.)

**What fixes it, in the examples.** Not the premises: the relation
step of `names` reduces `⟦ ?x | R \ x | R[σ] ⟧ ∷ Γ & ?x ~ A ⇒ Δ & x ~
A` to `σ ∷ Γ ⇒ Δ` for any label, as it should, so `?x` leaves the
premise. The label goal is then closed by the user's `assumption`
(`names apply IH; assumption`), which takes the context's `x`: any
label is a solution. Where the opening is under another sort's given
substitution (3.4), the conclusion fixes it: `names` puts the
equation in normal form with `?x` an atom, and the two sides are then
unified (`na_close`), which instantiates `?x`. Where an argument the
user gives mentions it (`env_under … x x …`, `crel_tsub … ⟦ \ x as _
⟧ …`), pretyping does.

### 2.7 Usage vectors

- **`ucons ?u x ?r = w`** (implemented now). The solution is `?u := utail x w`,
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

With no canonical choices left, the order implemented (`na_solve`) is:
1. holes in a substitution chain whose goal side has substitutions
   (2.1, 2.2), and `ucons` (2.7);
2. the identity (2.4), where the goal side has none;
3. bare holes (2.5).

## 3. Limits

### 3.1 No unique solution

| case | example | what is done |
|---|---|---|
| label in an opening | `IH : ∀ y τ, … subst τ (subst ⟦ · \ y ⟧ b)` | left a hole, an atom for `names`, and a goal; fixed by unification where something fixes it, else open (2.6) |
| entry on the right / `?B[u/x]` | `T_TApp`'s `subst ⟦ · := C ⟧ ?B` | given by the user (2.3) |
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
at that substitution, so `fill_open` is never reached. With the label
a hole (2.6) this is no longer a limit: `names apply (IH _ ρ Δ' Hρ)`
proves the equation by `names` with `?x` an atom, and the normal forms
are unified, which fixes `?x`.

The goal has the two substitutions in the order `names` gives them, so
the walk, which compares heads, does not meet the two openings at the
same place. Solving this needs the statement in normal form with its
holes as atoms (mechanism M2, section 4). Alternatively, a rule could
read labels at any opening that `names` shows at the same position.

### 3.5 Heads that differ: `wfk` against `wf`

The walk compares heads. When the statement's head is not the goal's
(`wfk Δ A k`, defined as `wf Δ A`, in `SystemFTyping.v`), the two are
first unified up to conversion, as `apply` does; when the statement's
subterm has holes or does not convert, its head constant is unfolded
once (`red`, never the goal's) and the walk goes on if the heads then
agree. There is no hnf.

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

The study's tactic reduced the statement with `cbn` when `apply`
failed. That is gone: `names`, and the tactics built on it, never push
a substitution through a constructor. The user does it, in the
examples as `pose proof (IH _ _ Hρ) as H; cbn in H; names apply
(T_TApp _ _ _ _ _ _ H …)`, with no cast (test in `ApplyTests.v`).
Where a part of the statement converts with the goal's
(`kl (up 0 (asub ρ)) B` against `subst ⟦ · | ρ ⟧ B`, after `cbn`), the
conversion is `apply`'s; where it does not, it is an equation by
`names` (section 4).

### 3.8 Dependence on the display

The study read the label (2.6) off the shapes `names` displays. Now
nothing is read off the display: the holes are solved on the raw forms
of the statement and the goal. The goal's side is read past what the
user's `cbn` leaves of a substitution under binders, `kl (up 0 … (up 0
(asub s))) t` (or along `gsub`), as `subst ⟦ · | … ⟦ · | s ⟧ … ⟧ t`
(`kl_read`): the substitution it is by `names`' emptying lemma, read
only where `s` is an adjustment of the statement's family and each
binder of `s`'s sort; a reading, nothing rewritten, the candidate
checked with the rest. When a hole in a differing part is still open,
`names` is run on its equation with the hole as an atom, and the chain
rule is tried again against the goal's side as `names` shows it.

## 4. Mechanism

**The tactic now** is M1 and M4 together, by parts:
1. the statement's arguments that a later one or the conclusion
   depends on are holes, up to the first premise;
2. the walk (`na_pairs`) takes the conclusion and the goal apart while
   they have one head, and stops at a pair that differs, at a hole, or
   at a term `names` reads whole (a substitution, an adjustment, a
   context, a telescope, usage); at another head constant, the two are
   unified up to conversion, or the statement's side is unfolded once;
3. the holes are solved on those pairs with the table of section 2
   (`na_solve`), unique classes first;
4. each pair left either converts (plain unification, as `apply`; a
   pair `names` reads whole, syntactically only) or is an equation
   `c = g` proved by `names`, and the goal is moved along it
   (`eq_ind` with the goal abstracted at the pair's position): a cast
   on the differing parts only (`na_parts`);
5. `apply`, then `names` on the premises left; the holes not found are
   reported, or left as goals when they come from the table (2.2) or
   are labels (2.6).

When any of this fails, the fallback is the full mode: `names` on the
goal, the holes solved against it, `names in` on the statement, and
`apply`, with an error showing both normal forms when that fails. In
the examples every use goes by parts.

**The study's tactic** (commit 363b2ad):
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

**Done**, without the canonical rules (2.3, 2.6).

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
differing argument, each closed by `names; reflexivity`.

`names apply` could do the same:
1. Walk `C θ` and `G` (same heads).
2. Abstract the positions where they differ into a context `K`.
3. Refine with `eq_rect` over `K`, a Gallina term with no setoid
   rewriting.
4. Prove each equation with `names`.

Premises of `c` would then be left as they are and not normalised
(the casts did the same). The hand casts are this mechanism written
out, so their cost (section 5) is its estimate.

**Done**, with two differences: the motive is the goal with the pair's
position abstracted (`eq_ind`, one equation per differing part), and
the premises are put in normal form after all (they are goals the user
proves, and some examples need it: `DTT.v`, `QTT.v`, `FSubPure.v`).

### `names_eq`: the solver on its own

The hole solver is also a tactic, `names_eq`, on an equation `l = r`
whose sides have holes (`Tests/NamesEqTests.v`). The adjustment rule
of 2.1–2.2 is `solve_adjs` on two lists of adjustments; it serves a
hole in a substitution chain (`solve_chain`, as before) and, since,
a pair of adjustments the walk meets (`p ⨾ ?σ ⨾ q` against `g`, in
`names apply` too). `names_eq` walks `l` against `r` (`na_pairs`),
fills the holes (`na_solve`), moves `r` along an equation by `names`
for each part still differing (`na_parts`, its path under `eq`'s third
argument), and closes the rest by conversion; on adjustments, `names`
on the whole equation. Holes are looked for on the left, or on the
right (the equation turned round) when only it has some.

## 5. Cost

### Now

**Per case** (`STLC`'s binder case, `LAM`, 30 copies, three alternating
runs; milliseconds, tactic and `Qed`):

| version | tactic | `Qed` |
|---|---|---|
| hand cast, IH at `⟦ x \| R \ x \| R[σ] ⟧` | 45–52 | 19–22 |
| `names apply (IH x); assumption` | 75–78 | 17 |

Where the 75 ms go: `names` on the one equation, `subst ⟦ x | R \ x |
R[σ] ⟧ (subst ⟦ · \ x ⟧ b) = subst ⟦ · \ x ⟧ (subst (lift σ) b)`, 28
(36–41 in place, with the heap of the run); the premise, 3–4; the walk
and the holes, 10; the transport and `apply`, 2. The equation is what
the hand cast proves too. Writing the lift as `⟦ x | R \ x | R[σ] ⟧`
matters for the premise: as `⟦ x \ · ⟧ ⨾ lift σ ⨾ ⟦ · \ x ⟧` it takes
30–45 ms, as `⟦ x | σ ⟧` 26 ms without `short_lift`.

**Per file** (`rocq compile` of the example alone; base 3711d2d against
now; wall time, minimum of 5 alternating runs, in ms; and instructions,
`callgrind`, in 10⁹):

| file | base | now | | base | now | |
|---|---|---|---|---|---|---|
| `STLC.v` | 898 | 905 | +1% | 2.94 | 3.54 | +20% |
| `SystemFTyping.v` | 3608 | 3573 | −1% | 15.52 | 15.94 | +3% |
| `FSubTyping.v` | 4999 | 4916 | −2% | 21.42 | 21.60 | +1% |
| `FSubPure.v` | 5073 | 5242 | +3% | 22.51 | 23.59 | +5% |
| `FSubSub.v` | 2134 | 2337 | +10% | 8.77 | 9.47 | +8% |
| `Graded.v` | 4133 | 4493 | +9% | 17.79 | 19.39 | +9% |
| `Linear.v` | 909 | 945 | +4% | 2.82 | 3.10 | +10% |
| `LambdaPi.v` | 1647 | 1905 | +16% | 6.07 | 6.84 | +13% |
| `QTT.v` | 3100 | 3252 | +5% | 10.88 | 13.74 | +26% |
| `DTT.v` | 2938 | 3217 | +10% | 12.19 | 13.30 | +9% |

The wall times vary by 10–30% between runs on this machine; the
instruction counts are exact but do not follow the wall time
everywhere: `STLC.v`'s `LAM'` (`names apply H` for `apply (conv _ H);
names; same_form`) is 0.53·10⁹ instructions more but 36 ms more in
wall time (minimum of 6 runs). Where the time goes in `QTT.v`: the
binder cases' goals have the Kleisli form `kl (up 0 (asub σ)) B` that
`cbn` leaves. The hole was found only after `names` on the equation
(the hole an atom), and `names` ran again; the goal's side is now read
past that form (`kl_read`, section 3.8), and `names` runs once. That
was not where the time went: the walk and the equation of
`typing0_along`'s binder case take 70 ms instead of 86 (minimum of 5),
and the file 13.56·10⁹ instructions instead of 13.78 (−1.6%), wall
time within noise (3009 ms against 3019). Most of a binder case is
`names` on the premise (`trel P ⟦ x | R \ x | R[σ] ⟧ …`, 0.12 s of
0.3), which the hand cast has too. With the label a hole as well
(`names apply IH; assumption`), 13.69·10⁹ (−0.7%), 2985 ms.

**`names` itself.** The only change left in its code is the
`lsub`/`gfsub` arity fix (`SingleNames.v`). The 24 families of
`tests/bench/names` (D 300, PC 50, PN 30, SN 100, VR, VT and VA 300,
NS 30, MV, MO, FC and MB 20, LE and LX 30, CX, CL, TL, RW and RB 100,
UX 160, US and UT 100, RA and RN 30), base against now, alternating,
`Optimize Heap` before each timing, best of three: all within noise,
−3% to +4% on tactic + `Qed`, RW +10% on 0.1 s (0% on a rerun of
five).

### The study's figures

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

**Now.** The rewrites of commits 9fccd47 and 0e13ee2 are in, with the
label given at first (`names apply (IH x)` alone 21 times, `(IH x …)`
with more arguments 17 times; now a hole, below) and `T_TApp` as `pose proof (IH _ _ Hρ) as H; cbn
in H; names apply (T_TApp _ _ _ _ _ _ H …)`. In the examples, `names
apply` has 95 uses (40 at the base) and lines with a cast (`conv _`,
`conv0 _`, `retype _`, `same_form`) are 89 (173); in the ten files
rewritten, 7 (91): `FSubTyping.v`'s `P_Rcd`, and six `same_form` on
goals, not casts. Every use goes by parts; the full mode is reached
only by the `Fail` tests of `ApplyTests.v`.

**In the study**, the coverage was checked by rewriting the examples,
in commit 9fccd47 and commit 0e13ee2, both reverted in commit 770cd18
(the task was a study, not a rewrite of the examples). The full build
passes with them.

**`names apply` uses and cast lines in the examples:**
- `names apply` uses: 40 in A, 89 in C.
- Lines with a cast (`conv _`, `same_form`): 95 in A, 17 in C.
- Of those 17:
  - 6 go too (`QTT.v`'s `typing0_along`, `DTT.v`'s three `retype`;
    commit 0e13ee2);
  - 6 are `same_form` on goals, not casts;
  - 5 are left: `FSubTyping.v`'s `P_Rcd` and `NbE.v`'s `R_conv`.

**Todo item 10's casts:**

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

**Uses of `names apply (IH x)`.** None is left in the examples (2.6).
The 21 `names apply (IH x); assumption` (and `IH2`) are `names apply
IH; assumption`, the label goal closed by `assumption`; the four
openings under a given type substitution (3.4) are `names apply (IH _
ρ Δ' Hρ)`, the label fixed by the conclusion; the thirteen where a given
argument mentions it (`env_under … x x …`, `lgreatest_lunder x x …`,
`crel_tsub … ⟦ \ x as _ ⟧ …`) are `(IH _ …)`, the label fixed when
the argument is typed.

**Arguments only premises mention** (`env_under …`, `lgreatest_lunder
…`) are still given (3.1).

## 7. Plan

**Stage 1 (commit 363b2ad).** The opening's name read off the goal
(2.6), the term under a singleton (2.3), `cbn` on the statement (3.7),
`short_lift` in `fill_step`, the `lsub`/`gfsub` arity fix in
`root_form` and `sub_head`, tests. The first three were removed by the
decisions of section 8, and `short_lift` because `names apply` now
writes the lift in the form `names` reads cheaply; the arity fix and
the tests are kept.

**Stage 2 (done).** The rewrites of commits 9fccd47 and 0e13ee2,
re-applied with the label given (`names apply (IH x)`) and `T_TApp`'s
`B` given through `cbn in H`.

**Stage 3 (done): M1.** The inverse table of 2.1 (`inv`), post-inverses,
the weakening on the left with a fresh hole (2.2), the identity (2.4),
`ucons` (2.7), unique classes first; an error naming the statement
when holes are left; a test for each class in `ApplyTests.v`.

**Stage 4 (done): M4**, the automatic cast on the differing parts,
measured in section 5.

**Stage 5 (left): M2**, the reflected residual solver on normal words,
only if 3.4 (openings under another sort's substitution) matters in
practice. 3.4 itself is solved with the opening's label a hole
(2.6).

## 8. Decisions

Taken:
1. **Unique solutions only.** The canonical choices (2.3, 2.6) are
   removed; the most general solution with a fresh hole (2.2) is kept.
   The opening's label is a hole left to the user, an atom for
   `names` (2.6), fixed by Rocq's unification where something fixes
   it, else left open.
   `T_TApp`'s `B` is given, with no cast.
2. **No `cbn` and no full reduction of the statement.** Conversion as
   `apply` does it, one head unfolding of the statement's side, and an
   equation by `names` where conversion fails (M4).
3. **The cheap unique rules** (2.1 in full, 2.4, 2.7, the order of
   2.9) are added.
4. **The example rewrites** are adopted (stage 2).

Open:
- **Cost (D1)**: the figures of section 5 for M4 against the hand
  casts: a binder case 1.5–1.7 times the hand cast's tactic time; the
  files 0–16% slower in wall time, 1–26% in instructions.
