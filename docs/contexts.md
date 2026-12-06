# Contexts: unopened contexts, telescopes, usage vectors (proposal)

Status: a proposal for review. Nothing here is implemented yet, apart
from the experiments quoted (run against the current `names`).

## What there is now

`Core/Context.v` has contexts `ctx A` of **named** variables only, with
values in a fixed type `A`: a trie of per-label lists, innermost first,
so entries for different labels commute by `eq` (`ctx_cons_comm`). Look-up
is a relation `Γ ∋ v ~ a`; a bound variable is never in a context.
Morphisms `Γ =[σ]=> Δ` are renamings only. `Examples/STLC.v` uses them
and shows the limits:

- typing is on closed terms `tm 0`; a binder is typed by opening it
  with every name (`forall x, Γ & x ~ A ⊢ body [⟦ · \ x ⟧] ~ B`);
- values cannot mention variables, so there are no dependent contexts,
  and System F's term contexts (types over type variables) cannot be
  written;
- proofs leak the representation: `vshift_free`, `forall_has`, and
  `replace (tvar (vshift_free x y)) with ((tvar y) [⟦ \ x as _ ⟧])` by
  hand before `names` can finish;
- nothing for substructural systems.

## Goals

1. **Unopened contexts.** A context for a scope `N` gives values to its
   `N` bound variables as well as to named ones, so typing works on
   `tm N` and goes under a binder without opening it: `Γ & · ~ A ⊢ b ~ B`.
   Opening stays available, as a lemma.
2. **Telescopes.** A value may mention the variables outside its entry
   (dependent types; System F's term contexts, whose values mention type
   variables). Looking up a variable gives its value weakened past the
   entries inside it.
3. **Usage vectors.** A context's variables carry usages from a semiring
   (`0`, `1`, `ω`; or counts), added and scaled by the typing rules, so
   linear, affine and graded systems are written with one context and an
   algebra of usages, never by splitting contexts.
4. **`names` normalises** all of it: contexts built by extensions, maps and
   substitutions; look-ups in them; usage-vector arithmetic.

## The proposal: a context is an adjustment

A context for scope `N` with values in `V` (a family `nat → Type`) is an
adjustment `adj V N N`: a variable in the context goes to its value (a
`Bind` target, the value with a payload), a variable not in it to itself.

    ctx V N := adj V N N
    Γ & x ~ A := ⟦ x := A⟨ \ x as _ ⟩ | Γ ⨾ ⟦ \ x as _ ⟧ ⟧       (x named, ctx V N)
    Γ & · ~ A := ⟦ · := A⟨ \ · as _ ⟩ | Γ ⨾ ⟦ \ · as _ ⟧ ⟧       (ctx V (S N))
    ∅         := ⟦⟧

Everything the goals ask for then comes from what the library already
has:

- **Canonical, with exchange.** Adjustments are canonical, so two contexts
  are equal exactly when every variable has the same value, by `eq`. For
  closed values that is today's `ctx_cons_comm`; for a telescope it is
  exchange done right, each value weakened past the other entry. `names`
  proves it now (experiment, with `x ~ A⟨| r ⟩` taking a value with a
  payload):

      (Γ & x ~ A) & y ~ B⟨ \ x as _ ⟩ = (Γ & y ~ B) & x ~ A⟨ \ y as _ ⟩     names; same_form

  and leaves the same with `y := x` as it is, as it must.
- **Telescopes for free.** A value is stored with the weakening past the
  entries added inside it as its payload, composed lazily: extending a
  context costs one step, not a pass over it, and a look-up returns the
  value already in the context's scope.
- **Look-up is `apply_var`** (with `look Γ v`, the value as an
  `option (V N)`, and `v ∈ Γ`, on top), which `names` already computes
  through concrete entries: `apply_var (Γ & x ~ A) x` normalises to
  `Bind A ⟦ \ x as _ ⟧` today.
- **Substituting the values is composition.** `Γ ⨾ σ` sends each variable
  to its value under `σ`: the `A [σ]` of the substitution lemma, which
  `names` normalises (experiment: `(Γ & x ~ A) ⨾ σ` normalises to
  `⟦ x := A⟨| ⟦ \ x as _ ⟧ ⨾ σ ⟩ | Γ ⨾ ⟦ \ x as _ ⟧ ⨾ σ ⟧`).
- **Values of another sort are a map.** System F's term contexts have
  values `ty N` for term variables: `ctx (fun _ => ty N) K`. Going under a
  type binder weakens them all, `Γ <&> {{ ⟦ \ · as _ ⟧ }}`, a payload map,
  which `names` already reads (`docs/sorts.md`; not yet tried on
  contexts).
- **Telescopes over a context are context forms with a tail.**
  `Γ ++ Δ`, for `Δ` a list of entries, is `⟦ entries of Δ | Γ ⨾ wk Δ ⟧`,
  and lifting a substitution past `Δ`'s entries is the short form
  `⟦ labels of Δ | σ ⟧`.

The values need a substitution for a payload to mean something: `V` is a
syntax (an instance of `Syn`, which every syntax already has), and the
library provides one for constant families (`fun _ => ty`, the closed
types of STLC), whose substitution is the identity, so that
`A⟨| r ⟩` is `A` and `names` drops such payloads.

### Notation and printing

Contexts would print as contexts, not as the adjustment forms above:

    ⟪ y ~ B; x ~ A; · ~ C | Γ ⟫        innermost first, as context forms are

`names` shows a context's normal form in this notation when it is one
(every entry a value with exactly the weakening of the entries inside
it as its payload, the tail `Γ ⨾` those weakenings), and `x ~ A⟨| r ⟩`
when a value carries more (a telescope after a substitution). `Γ & x ~ A`
stays as input syntax.

### Morphisms

`Γ =[σ]=> Δ` generalises to any adjustment and any judgement on what a
variable is sent to, so one definition covers weakening, renaming and
substitution:

    ctx_map (J : ctx V M → target T M → V M → Prop) Γ σ Δ :=
      ∀ v A, look Γ v = Some A → J Δ (apply_var σ v) (A [σ])

with `A [σ]` the value under the substitution (for closed values, `A`).
For renamings, `J Δ (Rename w) A := look Δ w = Some A`; for the
substitution lemma, `J Δ t A := Δ ⊢ t ~ A`. The library proves the
generic lemmas once: identity, composition, going under an entry (named
or bound), weakening by an entry, and the singleton substitutions
`⟦ x := u ⟧` and `⟦ · := u ⟧`. Their statements mention only context
forms, look-ups and substitutions, so `names` closes the side goals
that `STLC.v` now does by hand.

## Unopened contexts

With `Γ : ctx V N`, typing is on `tm N`:

    | VAR v A : look Γ v = Some A → Γ ⊢ tvar v ~ A
    | LAM b A B : Γ & · ~ A ⊢ b ~ B → Γ ⊢ tlam b ~ Fn A B

Opening is a theorem from the renaming morphism
`Γ & · ~ A =[ ⟦ · \ x ⟧ ]=> Γ & x ~ A` (and back), so a development can
state rules either way and switch. `STLC.v` would be rewritten unopened,
with the opened rule as a corollary, as a test of both.

## Usage vectors

A usage vector gives each variable of a scope a usage from a commutative
semiring `R`, zero almost everywhere:

    use R N            canonical: per label, a list innermost first with
                       no trailing zeros; the bound list at most N long
    0, u + w, q · u    the module operations
    δ v                1 at v, 0 elsewhere
    u & x ~ q, u & · ~ q   extension, as for contexts
    u ⊛ W              the matrix action: Σ_v u(v) · W v, for
                       W : var N → use R M (a substitution's usages)
    σ_* u              u ⊛ (δ ∘ σ) for a renaming σ (pushforward)

`R` comes as a class with decidable equality and its laws (instances
for `nat`, counting uses, and for `{0, 1, ω}`). Contexts are never split:
a judgement is `Γ ; u ⊢ t ~ A`, with `Γ` shared and only the usages
divided:

    | VAR v A : look Γ v = Some A → Γ ; δ v ⊢ tvar v ~ A
    | LAM b A B : Γ & · ~ A ; u & · ~ 1 ⊢ b ~ B → Γ ; u ⊢ tlam b ~ Fn A B
    | APP f e A B : Γ ; u ⊢ f ~ Fn A B → Γ ; w ⊢ e ~ A → Γ ; u + w ⊢ tapp f e ~ B

The library proves the module laws, `⊛`'s linearity in both arguments,
`δ v ⊛ W = W v`, `(u & · ~ q) ⊛ ⇑W = (u ⊛ W) & · ~ q`, functoriality of
`σ_*`, and the shape of the linear substitution lemma
(`Γ ; u ⊢ t ~ A` and `Δ ; W v ⊢ σ v ~ Γ v` for each `v` give
`Δ ; u ⊛ W ⊢ t [σ] ~ A`), for a user's calculus to instantiate.

## What `names` needs

Free, from the representation: canonical contexts, exchange, extension
and composition with substitutions, maps of values of another sort,
look-ups through concrete entries. To add:

1. **Look-ups through an atom.** `apply_var (Γ ⨾ ⟦ \ x as _ ⟧) y` should
   become `apply_var Γ y` weakened (today it stays whole). The follower
   already reaches the atom with the rest of the word; this is a rewrite
   for `apply_var` and `look` where it now does one for substitution
   nodes.
2. **Constant values.** Drop payloads on values of a constant family, so
   that closed-type contexts normalise to `⟪ y ~ B; x ~ A | Γ ⟫`.
3. **The context display** above.
4. **A usage-vector normaliser.** Expressions in `0`, `+`, `·`, `δ`, `&`,
   `⊛`, `σ_*` normalise to a sum `Σ qᵢ · aᵢ + c`: `aᵢ` atoms (abstract
   vectors, or an atom under `⊛ W` or `σ_*`, its adjustment normalised as
   now), one per atom in the order of the goal's atom table, `qᵢ` and the
   concrete part `c` computed in `R` by `vm_compute`. One reflective
   lemma, `ueval e = ueval (unorm e)`, proved once from the semiring laws;
   no setoids. Scalars are constants of `R` at first; scalars that are
   variables would need a polynomial normaliser for the coefficients.

## Alternative considered

A dedicated structure, extending today's: per-label lists including the
bound label, values stored at their entry's scope, look-up weakening them
on the way out. It prints as itself without a display layer and needs no
`Syn` instance for closed values. But exchange for telescopes needs the
values in the context's scope to be canonical, which means weakening
every value at each extension (a pass per entry) or payloads, which are
the adjustments again; and every `names` step above that is free would be
new code (look-up, composition, maps, normal forms). I recommend the
adjustment representation.

## Plan

1. `Core/Context.v` rewritten on adjustments: `ctx`, `&`, `look`, `∈`,
   `ctx_map` with its generic lemmas; the constant-family syntax;
   `names` items 1 and 2. `STLC.v` unopened, opened rule as a corollary.
2. The context display (`names` item 3), and tests in
   `Tests/NamesTests.v`.
3. System F typing (`Examples/SystemF.v`: kinding context, term context
   with values over type variables, type substitution on contexts as
   `<&>`) and a small dependent calculus (λΠ with a universe of types,
   to exercise telescopes and `Γ ++ Δ`).
4. `Core/Usage.v`: `use`, the semiring class and instances, the
   operations and laws; the usage normaliser (`names` item 4); a linear
   λ-calculus example with its substitution lemma.

Each step keeps `names`' families at their times (`docs/names.md`).

## Questions

1. The representation: contexts as adjustments (recommended), or the
   dedicated structure?
2. Exchange as `eq` for telescopes (contexts equal when every variable
   has the same value): is that what you want, rather than telescopes as
   ordered lists?
3. Usages: is a commutative semiring with decidable equality the right
   generality, or do you want partial addition or an order
   (sub-usaging: affine `1 ≤ 0`)? Are constant scalars enough at first?
4. Examples: STLC unopened, System F typing, a small dependent calculus,
   a linear λ-calculus. Anything else you want covered, such as CBPV or
   regions?
