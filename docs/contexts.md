# Contexts: unopened contexts, telescopes, usage vectors (proposal)

Status: a proposal for review, second version. Nothing here is
implemented. The first version (contexts as adjustments) is withdrawn:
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
2. it is preserved by going under a binder, named (`x` to `y`) or bound;
3. it is preserved by weakening the target by an entry;
4. a singleton substitution `⟦ x := u ⟧` (or `⟦ · := u ⟧`) relates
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
- **Linear and graded systems**: the relation also carries usages: the
  target usage is the sum, over the source's variables, of each one's
  usage times its image's.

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
- **Contexts**: `ctx V N := vmap (option (V N)) None N`. A value is in the
  context's own scope: looking a variable up gives its value as it is
  seen from the whole context, already weakened past the entries inside
  it. A telescope is a context whose values mention only variables
  outside their entry; that is a property (a user's well-formedness
  judgement), not a shape, so contexts that differ only by the order of
  independent entries are equal. Domains may have gaps (a weakening
  without an entry leaves one), which a judgement can rule out.
- **Usage vectors**: `use R N := vmap R 0 N`, for `R` a commutative
  semiring with decidable equality (instances for `nat` and `{0, 1, ω}`).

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
    Γ & x ~ A,  Γ & · ~ A     extension by a named or a bound entry
    σ ▹ Γ                     transport along an adjustment σ of the keys' sort:
                              a variable σ renames moves (its value under σ),
                              one σ substitutes by a term leaves the context
    Γ {{ ρ }}                 values substituted by an adjustment of another
                              sort (System F's term contexts)

with `u & x ~ q`, `u + w`, `q · u`, `δ v` and `σ ▹ u` (collisions add,
which is contraction) for usage vectors.

Every expression built from these over atoms (variables `Γ`) normalises to
a finite list of entries over one transported atom,

    ⟪ y ~ B; x ~ A; · ~ C | σ ▹ Γ ⟫        innermost first, as context forms are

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
| under: `σ : Γ ⇒[P] Δ → ⟦ x \| R \ y \| R[σ] ⟧ : Γ & x ~ A ⇒[P] Δ & y ~ A [σ]`, and the bound version | the variable case, and `P` stable under weakening |
| weaken: `σ : Γ ⇒[P] Δ → σ ⨾ ⟦ \ y as _ ⟧ : Γ ⇒[P] Δ & y ~ B` | stable under weakening |
| singleton: `P Γ u A → ⟦ x := u ⟧ : Γ & x ~ A ⇒[P] Γ`, and `⟦ · := u ⟧` | the variable case |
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

## Unopened contexts

With `Γ : ctx V N`, typing is on `tm N` and goes under a binder with a
bound entry:

    | VAR v A : Γ ∋ v ~ A → Γ ⊢ tvar v ~ A
    | LAM b A B : Γ & · ~ A ⊢ b ~ B → Γ ⊢ tlam b ~ Fn A B

Opening is the relation `⟦ · \ x ⟧ : Γ & · ~ A ⇒[ren] Γ & x ~ A` (and
closing back), an instance of "under", so the opened rule is a
corollary of weakening. STLC would be rewritten unopened, with the opened
rule as a corollary, as the first test.

## Usage vectors

The relation with usages:

    σ : (Γ ; u) ⇒[P] (Δ ; w)  :=  ∃ W, (∀ v A, Γ ∋ v ~ A → P Δ (W v) ((var v) [σ]) (A [σ]))
                                     ∧ w = Σ_v u v · W v

with `P` now also taking the usage of the term. For renamings `W v` is
`δ (σ v)`, and `w` is the transport `σ ▹ u`. The lemmas are those above
with usages (`u & · ~ q` and `w & · ~ q` under a binder; weakening adds
an entry used `0`; `⟦ x := e ⟧` relates `(Γ & x ~ A ; u & x ~ q)` to
`(Γ ; u + q · w')` for an `e` used as `w'`), plus
linearity: relations for `(Γ; u₁)` and `(Γ; u₂)` add. A linear
λ-calculus's rules then split usages, never contexts:

    | APP f e A B : Γ ; u ⊢ f ~ Fn A B → Γ ; w ⊢ e ~ A → Γ ; u + w ⊢ tapp f e ~ B

`names` normalises usage expressions to `Σ qᵢ · aᵢ + c`, the `aᵢ`
transported atoms (`σ ▹ u`, `σ` normalised) in the order of the goal's
atom table, `qᵢ` and the concrete part `c` computed in `R`: one
reflective lemma from the semiring laws, no setoids.

## Plan

1. `Core/VMap.v`: the structure, canonicity, extensionality, look-up,
   extension, transport (injective case), maps; contexts and usage
   vectors on it.
2. The relation and its lemmas (`Core/Context.v`, rewritten); `ctx_rel`;
   STLC unopened, with the opened rule as a corollary.
3. `names`: normal forms of context expressions (the display
   `⟪ … | σ ▹ Γ ⟫`, look-ups in them).
4. System F typing (`{{ ρ }}` on term contexts), and a small dependent
   calculus.
5. Usage vectors' relation and normaliser; a linear λ-calculus with its
   substitution lemma.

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
