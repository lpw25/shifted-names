# Contexts: unopened contexts, telescopes, usage vectors (proposal)

Status: a proposal for review, second version, with the usage vectors
redone after Wood and Atkey, and contexts binding labelled variables
only. Nothing here is implemented. The first version (contexts as adjustments) is withdrawn:
an adjustment sends every variable somewhere, mostly to a variable,
which is not what a context is.

## How contexts are used

Only `Examples/STLC.v` uses contexts (`Core/Context.v`). Every use in
its proofs is one adjustment relating two contexts, in one of two
flavours:

| where | what is used | flavour |
|---|---|---|
| `weakening`, VAR | `Γ =[σ]=> Δ` gives `w` with `σ v = w` and `Δ ∋ w ~ A` | renaming |
| `weakening`, LAM | `ctx_map_under`: `Γ =[σ]=> Δ → Γ & x ~ A =[⟦ x \| R \ y \| R[σ] ⟧]=> Δ & y ~ A` | renaming |
| `substitution` | `forall_has Γ (fun v B => Δ ⊢ (tvar v) [σ] ~ B)` | substitution |
| `substitution`, LAM | `forall_has_cons`, `has_here`, and the old relation weakened (`ctx_map_weaken`, `ctx_map_id`) plus `vshift_free` rewritten by hand | substitution, under a binder |
| `weakening1`, `renaming1` | `ctx_map_weaken`, `ctx_map_under` on `ctx_map_id` | renaming |
| `substitution1` | the relation for `⟦ x := e' ⟧` from `Γ & x ~ B` to `Γ`, built by `forall_has_cons` | substitution |

No proof states an equation between contexts, and no proof looks a
variable up except through `has_here` and the relation. The properties
needed are all of the form "this adjustment relates these two contexts":

1. it holds for the identity;
2. it is preserved by going under a binder (`x` to `y`);
3. it is preserved by weakening the target by an entry;
4. a singleton substitution `⟦ x := u ⟧` relates
   `Γ & x ~ A` to `Γ` when `u` is a good term for `A` in `Γ`;
5. what it gives at a variable: `σ v` is a variable of `Δ` with `v`'s value
   (renaming), or a term judged against `v`'s value (substitution).

The other calculi in view need the same, plus a little:

- **System F**: two contexts (type variables, term variables whose values
  are types over the type variables). A type substitution relates the
  type contexts and *maps* the values of the term context; going under a
  type binder maps them by a weakening.
- **Dependent types**: values mention the variables of the context, so a
  relation carries the values across, `Δ`'s value at `σ v` is `A [σ]`;
  2 then also substitutes the binder's value.
- **Linear and graded systems**: the relation also carries usages, as a
  matrix whose rows are the usages of the images, with the target usage
  bounded by the source usage times the matrix (Wood and Atkey; see
  [Usage vectors](#usage-vectors)).

So the design starts from the relation, and the data type and its
constructors are chosen so that relation goals between concrete-ish
contexts reduce mechanically.

## The data type

One extensional structure for finite maps on variables, shared by
contexts and usage vectors:

    vmap D d N        a map from var N to D, equal to d almost everywhere

- **Raw form**: a trie keyed by labels' keys (the bound label included),
  each holding a skew-binary sequence of `D`, innermost first, built
  like adjustments' tries and sequences (`ATrie.v`, `Skew.v`), so a look-up
  is O(|key| + log n) and an extension O(|key|).
- **Canonical**: no sequence ends in `d`, no empty sequence is stored, and
  the bound label's sequence is at most `N` long. Checked by a boolean, its
  proof in `SProp` (as for adjustments), so two maps are equal exactly
  when they agree at every variable (`vmap_ext`).
- **Contexts**: `ctx V := vmap (option (V 0)) None 0`. A context binds
  labelled variables only, never bound ones: its keys are labels' keys
  (the bound label's sequence is empty at `N = 0`), its values have no
  bound variables, and a binder is gone under by opening it with a label
  (see [Binders](#binders)). A value is in the context's own scope: looking a variable up gives its value as it is
  seen from the whole context, already weakened past the entries inside
  it. A telescope is a context whose values mention only variables
  outside their entry; that is a property (a user's well-formedness
  judgement), not a shape, so contexts that differ only by the order of
  independent entries are equal. Domains may have gaps (a weakening
  without an entry leaves one), which a judgement can rule out.
- **Usage vectors**: `use R N := vmap R 0 N`, for `R` a partially ordered
  semiring with decidable equality (see [Usage vectors](#usage-vectors)).
  The usages of a context are a `use R 0`; vectors with bound entries
  exist only because vectors form a syntax, whose family must be defined
  at every scope (the rows of a matrix through an opening, for one).
  A context and a usage vector are separate: the types are shared by all
  premises of a rule, only the usages split.

Extending a context by `x` shifts the keys of label `x` (one cons on that
label's sequence) and weakens every value by `x`. For closed values (a
constant family, STLC's types) weakening is the identity and costs
nothing; for values with variables it is a pass over the values. A
pending weakening kept at the root, as adjustments do, would make it
O(1), but values stored with a pending weakening are no longer canonical
(the same value can be stored weakened or pending), so the first version
is eager and canonical.

## Constructors, and their normal form

What users write, and what `names` keeps open terms in:

    ∅                         the empty context
    Γ & x ~ A                 extension by an entry for the label x
    σ ▹ Γ                     transport along an adjustment σ of the keys' sort:
                              a variable σ renames moves (its value under σ),
                              one σ substitutes by a term leaves the context
    Γ {{ ρ }}                 values substituted by an adjustment of another
                              sort (System F's term contexts)

with `u & x ~ q`, `u + w`, `q · u`, `0`, `δ v` and `u [W]` (a vector
times a matrix) for usage vectors.

Every expression built from these over atoms (variables `Γ`) normalises to
a finite list of entries over one transported atom,

    ⟪ y ~ B; x ~ A | σ ▹ Γ ⟫        innermost first, as context forms are

with `σ` an adjustment in its normal form (`docs/hnorm.md`), and the
entries the values at the variables `σ`'s image leaves free. The rules:

- `Γ & x ~ A` is `⟪ x ~ A | ⟦ \ x as _ ⟧ ▹ Γ ⟫`;
- transport composes, `σ ▹ (τ ▹ Γ) = (τ ⨾ σ) ▹ Γ`, and moves each entry to
  its image under `σ` (or drops it, when `σ` substitutes it), its value
  under `σ`;
- maps of values fuse and go through entries and transports.

The transport laws need `σ` to be injective on the context's variables
(no two entries meet); every adjustment in the examples is (weakening,
renaming, opening, closing, lifting, singleton substitution).
Contraction, which is not, is stated through the relation instead.

## The relation

For a judgement `P : ctx V M → T M → V M → Prop` on terms,

    σ : Γ ⇒[P] Δ   :=   ∀ v A, Γ ∋ v ~ A → P Δ ((var v) [σ]) (A [σ])

with `var` the syntax's variable constructor, and `A [σ]` the value under
`σ` (`A` itself for closed values). Two judgements cover the uses:

- renaming: `P Δ t A := ∃ w, t = var w ∧ Δ ∋ w ~ A`;
- the user's typing: `P Δ t A := Δ ⊢ t ~ A`.

The library proves, for any `P`:

| lemma | needs of `P` |
|---|---|
| identity: `⟦⟧ : Γ ⇒[P] Γ` | `P Γ (var v) A` when `Γ ∋ v ~ A` |
| under: `σ : Γ ⇒[P] Δ → ⟦ x \| R \ y \| R[σ] ⟧ : Γ & x ~ A ⇒[P] Δ & y ~ A [σ]` | the variable case, and `P` stable under weakening |
| weaken: `σ : Γ ⇒[P] Δ → σ ⨾ ⟦ \ y as _ ⟧ : Γ ⇒[P] Δ & y ~ B` | stable under weakening |
| singleton: `P Γ u A → ⟦ x := u ⟧ : Γ & x ~ A ⇒[P] Γ` | the variable case |
| composition | `P` stable under the relation (the substitution lemma itself) |
| transport: for `σ` renaming `Γ` injectively, `σ : Γ ⇒[ren] Δ ↔ σ ▹ Γ ⊆ Δ` | — |

"Stable under weakening" for the renaming judgement is generic; for
typing it is the user's weakening lemma, proved first with the renaming
judgement. That is the usual two-step metatheory, and the library's part
of it is the table above.

**Reducing relation goals.** On normal forms, `σ : ⟪ e₁; …; eₙ | τ ▹ Γ ⟫ ⇒[P] Δ`
splits into one goal per entry, `P Δ ((var vᵢ) [σ]) (Aᵢ [σ])`, with the
term computed by `names` (it already computes `(var v) [σ]` for concrete
forms), and one for the tail, `τ ⨾ σ : Γ ⇒[P] Δ`, which is a hypothesis
or one of the lemmas above. A tactic (`ctx_rel`) does that split and
tries the lemmas, so STLC's LAM cases become `apply IH; ctx_rel` and its
substitution case needs no `vshift_free`.

## Binders

Typing is on terms with no bound variables (`tm 0`), and a rule goes
under a binder by opening it with a label, as STLC does now:

    | VAR v A : Γ ∋ v ~ A → Γ ⊢ tvar v ~ A
    | LAM b A B : (∀ x, Γ & x ~ A ⊢ b [⟦ · \ x ⟧] ~ B) → Γ ⊢ tlam b ~ Fn A B

Any label works: extending by `x` shifts the `x` already in `Γ`, and
opening with `x` shifts those in `b` the same way, so there is no
freshness side condition and no cofinite quantification. (STLC's rule
quantifies over `x`; with shifting, one `x` is as good as all, which is
its `LAM'`.) In the substitution lemma the LAM case is "under" for
`⟦ x | R \ y | R[σ] ⟧`, and the term equation it needs (the opened body
substituted under the binder against the substituted body opened) is a
`names` goal, as it is now.

## Unopened contexts

A context variable `Γ` is kept unopened: it is never expanded into
entries, and what is built on it (extensions, transports, maps of
values) stays as the normal form `⟪ entries | σ ▹ Γ ⟫` above, whose
look-ups at the entries compute and whose look-ups elsewhere go through
`σ` to `Γ`. Relation goals on unopened contexts reduce as in
[The relation](#the-relation), to one goal per entry and one on `Γ`.

## Usage vectors

This follows Wood and Atkey: the algebra and the matrices of *A Linear
Algebra Approach to Linear Metatheory* (LINEARITY/TLLA 2020, EPTCS 353,
2021, [arXiv:2005.02247](https://arxiv.org/abs/2005.02247)), in the
simpler form of *A Framework for Substructural Type Systems* (ESOP 2022,
[Strathprints 79767](https://strathprints.strath.ac.uk/id/eprint/79767)).
What they do, then what it becomes here.

### What Wood and Atkey do

- **Annotations** form a *partially ordered semiring* `(R, ≤, 0, +, 1, *)`:
  `(R, 0, +)` a commutative monoid, `(R, 1, *)` a monoid (not necessarily
  commutative), `+` and `*` monotone, `*` distributing over `0` and `+` on
  both sides. (The 2021 paper needs only a *left skew* semiring, its laws
  as inequalities; the 2022 paper uses equations.) `P ≤ Q` reads "`P`
  supplies at least what `Q` demands". Examples: `{0, 1, ω}` with
  `ω ≤ 0`, `ω ≤ 1`, `1 + 1 = ω` (linear/intuitionistic, DILL); `{□ ≤ 1 ≤ 0}`
  with `+` the meet (Pfenning–Davies); the variance semiring (monotone
  terms); the one-element semiring (STLC: every constraint is trivial).
- **Usage contexts** are row vectors over the context's variables, with
  `0`, `+`, scaling `r · P` and basis vectors `⟨i|`, ordered pointwise.
  Contexts' *types* are separate and shared: every rule repeats the
  typing context in all premises and only binders extend it; the
  usages are what premises split.
- **Rules state inequalities** on the conclusion's usage `R`:
  variables `R ≤ ⟨i|`; multiplicative rules `R ≤ P + Q` (app, `⊗`, `⊕`-E,
  `!`-E); units `R ≤ 0`; boxes `R ≤ r · P`; additive rules (`&`-I, the
  branches of `⊕`-E) share `R`; binders extend `R` by the binder's
  annotation (`R, 1A` or `R, rA`). The 2022 paper packages these as
  bunched connectives on usage predicates: `I∗ R := R ≤ 0`,
  `(T ∗ U) R := ∃ P Q, R ≤ P + Q ∧ T P ∧ U Q`, `(r · T) R := ∃ P, R ≤ r · P ∧ T P`,
  and `(T ×̇ U) R := T R ∧ U R`.
- **Environments** (renamings, substitutions) carry a *matrix* `Ψ`, one row
  `⟨j|Ψ` per variable `j` of the context being substituted into: the row is
  the usage, over the result context, of the thing put for `j`. An
  environment from `Q δ` (the term's context) to `P γ` (the result's) is
  `Ψ` with `P ≤ Q Ψ`, and for each `j : A` a thing typed at usage `⟨j|Ψ`.
  The row-vector convention matters without commutativity:
  `(Q Ψ)ᵢ = Σⱼ Qⱼ * Ψⱼᵢ`.
- **Renamings** have rows that are basis vectors: `Ψ = I_{f×id}`, row `j` is
  `⟨f j|`. Contraction (two rows on one column, so usages add), weakening
  (a zero column) and exchange are all just the shape of `Ψ`.
- **Going under a binder** extends `Ψ` by a block, `(Ψ 0; 0 I)`, and the new
  variables keep their annotation. **Single substitution** `N{M}` is the
  matrix `(I; P)` (`P` the usage of `M`), and `(Q, r) (I; P) = Q + r P`, which
  gives the rule `R ≤ r P + Q`, `M : P Γ ⊢ A`, `N : Q Γ, r A ⊢ B` ⟹ `N{M} : R Γ ⊢ B`.
- **The traversal** pushes an environment through a term: the matrix is
  linear, so a split of the term's usage `Q ≤ Q₁ + Q₂` gives the split
  `Q₁Ψ + Q₂Ψ` of the result's, scaling `Q ≤ r Q'` gives `r (Q'Ψ)`, and
  `Q ≤ 0` gives `0`. Renaming, subusaging (`P ≤ Q` and `Q Γ ⊢ A` ⟹
  `P Γ ⊢ A`) and substitution all come out of the one traversal. The
  environment's *rows* do not depend on `P` and `Q`, so an environment
  for `(P, Q)` is one for any `(P', Q')` with `P' ≤ Q' Ψ` ("relocation"); that
  is what lets it go into subterms. They state the linear algebra on its
  own, separately from the rows, and say that is easier than building
  environments by induction.
- **Writing derivations** by hand means writing these inequalities at
  every node (quadratic in the term). The 2022 paper elaborates usages
  instead: a term over the one-element semiring, plus the conclusion's
  usage, is annotated by search, using per-semiring inverse tables (all
  splits `p + q` of `r`, whether `r ≤ 0`, `r ≤ 1`, the `p` with `q ≤ r * p`).

### Here

**The semiring.** A class `PoSemiring R` with `≤`, the operations, the
2022 laws as Leibniz equations (no setoids) and decidable `=` and `≤`
(both needed: `=` to keep `use` canonical, `≤` to decide concrete goals).
Instances: `{0, 1, ω}`, `nat` with `=` (exact counting), the one-element
semiring.

**Vectors are a syntax.** `use N := vmap R 0 N` (the [data type](#the-data-type),
default `0`, so finite support) is a term family in the library's sense:

    var v      := δ v                    (the basis vector ⟨v|)
    u [W]      := Σ_v (u v) · W v        (W : adj use N M, a matrix)

`W v` is row `v`. The `SubstLaw` laws (`Core/NamesLaws.v`) are the
posemiring's: `δ v [W] = W v` is `1 · x = x`; `u [⟦⟧] = u` is `x * 1 = x`;
`u [W] [V] = u [W ⨾ V]` is associativity of `*` with distributivity. So a
matrix is an **adjustment of usage vectors**, and everything the library
does with adjustments it does with matrices, through the same `names`:

| Wood and Atkey | here |
|---|---|
| `Q Ψ` | `u [W]`, substitution in a vector |
| `Ψ Φ` (matrix product) | `W ⨾ V`, composition |
| `I` | `⟦⟧` |
| `I_{f×id}` (renaming) | the renaming adjustment itself, at `use` |
| `(Ψ 0; 0 I)` (under a binder) | `⟦ x \| R \ y \| R[W] ⟧`, as for terms |
| `(I; P)` (single substitution) | `⟦ x := p ⟧` |
| zero column (weakening) | `⟦ \ y ⟧` |

and for vectors given by entries, `u [W]` computes: `(u & x ~ q) [W]`
with `W` going under `x` to `y` is `u [W] & y ~ q`, and
`(u & x ~ q) [⟦ x := p ⟧] = u + q · p`. Contraction needs nothing special:
a renaming sending two variables to one adds their usages, because
`u [W]` is a sum. (This replaces the first version's `σ ▹ u`, "transport
with collisions adding", which is `u [σ]` for a renaming `σ`.)

**Contexts and usages stay apart.** A judgement is `Γ ; u ⊢ t ~ A`, with
`Γ : ctx V` the types and `u : use R 0` the usages. Rules split `u`, never
`Γ`, and binders extend both:

    | VAR v A    : Γ ∋ v ~ A → u ≤ δ v → Γ ; u ⊢ tvar v ~ A
    | LAM b A B  : (∀ x, Γ & x ~ A ; u & x ~ 1 ⊢ b [⟦ · \ x ⟧] ~ B) → Γ ; u ⊢ tlam b ~ Lol A B
    | APP f e A B u₁ u₂ : u ≤ u₁ + u₂ → Γ ; u₁ ⊢ f ~ Lol A B → Γ ; u₂ ⊢ e ~ A
                          → Γ ; u ⊢ tapp f e ~ B
    | BOX e r A u₁ : u ≤ r · u₁ → Γ ; u₁ ⊢ e ~ A → Γ ; u ⊢ tbox r e ~ Bang r A

A variable of `Γ` that `u` does not mention has usage `0`, so weakening is
free; with `ω ≤ 0` such a variable can also be discarded when it has `ω`.
The order of entries, and the tree-versus-list question the 2022 paper
deals with (they use trees so extension is injective and renaming smooths
the rest), do not arise: `vmap` is extensional and keyed by labels.

**The relation.** As in Wood and Atkey, the rows and the inequality are
separate. The rows are the [relation](#the-relation) of the plain design,
indexed by the matrix:

    σ ; W : Γ ⇒[P] Δ   :=   ∀ v A, Γ ∋ v ~ A → P Δ (W v) ((var v) [σ]) (A [σ])

with `P` now also taking a usage. A *usage-correct* environment from
`(Γ ; u)` to `(Δ ; w)` is that and `w ≤ u [W]`. Two judgements again:

- renaming: `P Δ r t A := ∃ y, t = var y ∧ Δ ∋ y ~ A ∧ r ≤ δ y`, with
  `W := σ` (its rows are the basis vectors `δ (σ v)`);
- the user's typing: `P Δ r t A := Δ ; r ⊢ t ~ A`, with `W` the usages
  of the terms put for the variables (and `δ` of the variables).

The library proves the rows' lemmas exactly as in the plain table (they
do not involve `u` or `w`: Wood and Atkey's relocation is free here), and
the inequality's lemmas, which are pure linear algebra:

| lemma | statement |
|---|---|
| split | `u ≤ u₁ + u₂ → w ≤ u [W] → w ≤ u₁ [W] + u₂ [W]` |
| scale | `u ≤ r · u₁ → w ≤ u [W] → w ≤ r · u₁ [W]` |
| zero | `u ≤ 0 → w ≤ u [W] → w ≤ 0` |
| under | `w ≤ u [W] → w & y ~ q ≤ (u & x ~ q) [⟦ x \| R \ y \| R[W] ⟧]` |
| weaken | `w ≤ u [W] → w [⟦ \ y ⟧] ≤ u [W ⨾ ⟦ \ y ⟧]` |
| single | `(u & x ~ q) [⟦ x := p ⟧] = u + q · p` (an equation, by `names`) |
| compose | `w ≤ u [W] → z ≤ w [V] → z ≤ u [W ⨾ V]` |
| subuse | monotonicity of `u [W]` in `u` and in `W` (pointwise on rows) |

plus subusaging for the renaming judgement. A user's substitution lemma
is then McBride's kit argument written out once: VAR takes its row,
multiplicative rules use *split* with `u₁ [W]` and `u₂ [W]` as the
premises' usages, boxes *scale*, units *zero*, binders *under*, and the
weakening lemma (renaming) comes first for the binder case, as in the
plain design. The rules a user writes are ordinary constructors with
`≤` premises; a generic description language (the 2022 paper's
`Premises`) would let the library derive all of this, but it needs a
generic syntax the library does not have, so it is left out.

**Normal forms in `names`.** Usage expressions are vector syntax, so
`u [W]` with `u` an atom normalises as any term with a pending
substitution does (`W` in adjustment normal form), and the
expressions normalise to

    q₁ · a₁ [W₁] + … + qₙ · aₙ [Wₙ] + ⟪ x ~ p; y ~ p' ⟫

atoms in the order of the goal's atom table, coefficients and the
entries computed in `R`. One reflective lemma from the semiring laws, no
setoids. The `≤` goals are then decided by a `usage` tactic, sound and
not complete: normalise both sides, compare coefficient by coefficient
and entry by entry (decidable `≤` on `R`), and use the hypotheses
`w ≤ u [W]` and `u ≤ u₁ + u₂` by transitivity, which is all the
substitution lemma needs.

**Building derivations.** For concrete terms the split premises are
existentials. The 2022 paper's elaborator becomes, later and optional,
a tactic that picks `u₁, u₂` from per-semiring inverse tables (all
`p + q = r`, and so on) with backtracking; for `{0, 1, ω}` only
variables used `1` split two ways. Until then users give the splits.

**Dependent types.** Out of scope for the first version. Quantitative
type theory (Atkey 2018) checks types at usage `0`, which in this design
would be a second judgement on the values of `Γ`, with `0 · u`; nothing
above prevents it.

## Plan

1. `Core/VMap.v`: the structure, canonicity, extensionality, look-up,
   extension, transport (injective case), maps; contexts and usage
   vectors on it.
2. The relation and its lemmas (`Core/Context.v`, rewritten); `ctx_rel`;
   STLC on the new contexts.
3. `names`: normal forms of context expressions (the display
   `⟪ … | σ ▹ Γ ⟫`, look-ups in them).
4. System F typing (`{{ ρ }}` on term contexts), and a small dependent
   calculus.
5. Usage vectors (`Core/Usage.v`): the posemiring class and instances,
   `use` as a syntax with its `SubstLaw`, the usage relation and its
   lemmas, the normaliser and `usage` tactic; a linear λ-calculus (the
   prototypical system above, over `{0, 1, ω}`) with its substitution
   lemma, and the same proof over the trivial semiring as the check that
   nothing is lost for STLC.

## Questions

1. Values in the context's own scope, weakened eagerly on extension
   (canonical), or a pending weakening (O(1) extension, not canonical)?
2. Gaps in domains: allowed (so transport along a weakening is total),
   or excluded by the type?
3. The relation as the primary interface, with `ctx_rel` reducing its
   goals: is a tactic separate from `names` right, or should `names`
   rewrite relation goals itself?
4. Contraction (non-injective transport): through the relation only, or
   should transport handle collisions for contexts too (as it does for
   usages, by adding)?
5. Matrices as functions (adjustments of usage vectors, so `names`
   computes with them), not Wood and Atkey's relational linear maps,
   which they chose for Agda's pattern matching and which they note must
   be functional anyway for a duplicability modality. Agreed?
6. Equational posemiring laws (2022), not the skew inequalities (2021):
   the `SubstLaw` route needs `1 · x = x`, `x * 1 = x` and associativity as
   equations. Every example semiring satisfies them.
