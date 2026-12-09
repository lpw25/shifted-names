# Contexts: unordered contexts, telescopes, usage vectors (proposal)

Status: steps 1 and 2 of the [plan](#plan) are implemented
(`Core/VMap.v`, `Core/Tele.v`, `Core/Context.v`, `names` on relation
goals, STLC on the new contexts); step 3 for the values' substitution
`Γ {{ ρ }}` and for maps of a substitution's payloads (the transport
`σ ▹ Γ` normal form is not done: no example needs it); and step 4: System F
(`Γ {{ ρ }}`, `Examples/SystemFTyping.v`, types and terms) and a
dependent calculus on telescopes (`Core/TeleRel.v`,
`Examples/LambdaPi.v`); and step 5 but for `names` on vector
expressions (`Core/Usage.v`, `Examples/Linear.v`; see
[what is done](#what-is-done)). What is not done is still a proposal. Contexts bind
labelled variables only, and there are two structures: unordered
contexts (no weakening) and telescopes (entries with delayed
weakenings). Usage vectors follow Wood and Atkey.

## How contexts are used

Before this design only `Examples/STLC.v` used contexts (the old `Core/Context.v`). Every use in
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

- **System F**: two unordered contexts (type variables, term variables
  whose values are types over the type variables). A type substitution
  relates the type contexts and *maps* the values of the term context;
  going under a type binder maps them by a weakening.
- **Dependent types**: values mention the variables of the context, so
  the context is a telescope, and a relation carries the values across,
  `Δ`'s value at `σ v` is `A [σ]`; 2 then also substitutes the binder's
  value.
- **Linear and graded systems**: the relation also carries usages, as a
  linear map relating the source's usages to the target's (Wood and
  Atkey; see
  [Usage vectors](#usage-vectors)).

So the design starts from the relation, and the data type and its
constructors are chosen so that relation goals between concrete-ish
contexts reduce mechanically.

## The data types

Two kinds of context, for two kinds of system:

- **Unordered contexts**, for systems whose values never need weakening:
  a value does not mention the context's own variables (STLC's types;
  System F's term contexts, whose values mention type variables only).
  Extension touches no value, so the context is a finite map, with no
  order: contexts that differ only in the order of their entries are
  equal.
- **Telescopes**, for systems whose values do mention the context's
  variables (dependent types): an entry's value is in the scope of the
  entries outside it. Extension would weaken every value already there,
  so, as adjustments do with their payloads, entries carry a *delayed*
  weakening instead. Telescopes are ordered; independent entries cannot
  be swapped on the nose, which is right: the order is part of a
  telescope.

Usage vectors are unordered (their values are scalars) and use the first
structure.

### Unordered: `vmap` (`Core/VMap.v`)

    vmap D            a map from named variables to D, equal to the
                      default (VDefault D) almost everywhere

- **Raw form**: a trie keyed by labels' keys, each holding a skew-binary
  sequence of `D`, innermost first (`Trie.v`, `Skew.v` with elements that
  use no variables), so a look-up is O(|key| + log n) and an extension
  O(|key|).
- **Canonical**: no sequence ends in the default and no empty sequence is
  stored; a sequence may hold defaults before its end (holes). Checked
  by a boolean, its proof in `SProp` (as for adjustments), so two maps are
  equal exactly when they agree at every variable (`vmap_ext`).
- **Operations**: `vget`, `vcons` (extension, O(|key|)), `vput`/`vupd`
  (replacing a label's entries, O(n) in them), `vmapf` and `vzip` (maps
  and pointwise combinations, for usage vectors), `vsupport` (the
  variables with values), `vrename` (transport along a renaming of
  variables, its laws under injectivity on the support).
- **Unordered contexts**: `ctx V := vmap (option V)` (default `None`). A
  context binds labelled variables only, never bound ones, and a binder is gone
  under by opening it with a label (see [Binders](#binders)). Domains may
  have gaps: `⟦ \ x ⟧ ▹ Γ` (`Γ` with its `x`s renamed one up) has nothing
  at `x⁰`, so a label's entries need not start at index 0 or be
  contiguous. The normal form below needs such contexts (`Γ & x ~ A` is
  the entry `x ~ A` over `⟦ \ x ⟧ ▹ Γ`).
- **Usage vectors**: `use := vmap R` (default `0`), for `R` a partially
  ordered semiring with decidable equality (see
  [Usage vectors](#usage-vectors)). A context and a usage vector are
  separate: the types are shared by all premises of a rule, only the
  usages split.

### Telescopes: `tele`

    tele V            entries x ~ A, each A in the scope of the entries outside it

- **Entries are payloads.** An entry is a label and a payload in the
  library's own form `u⟨ρ⟩` (`Bind u ρ`: a value `u : V K` with an
  adjustment `ρ` still to be applied to it). Extending by `x ~ A` stores
  `A⟨⟦⟧⟩`; nothing already there is touched.
- **Delayed weakenings.** The weakening of an entry past the entries
  inside it is never applied to the stored value. Each entry records the
  telescope's label counts when it was added (a persistent count map,
  shared between entries, one update per extension), and the telescope
  keeps the current counts; the weakening past the inner entries is the
  shift by the difference (`shiftc d`: an adjustment with root counts `d`
  and no entries, `y^j ↦ y^(d(y)+j)`, equal on the nose to the
  corresponding `⟦ \ x ⟧`s). Looking `x^i` up finds the entry
  (a trie keyed by labels' keys holding skew-binary sequences, as for
  `vmap`: O(|key| + log n)) and returns its payload with that shift
  composed onto `ρ`, still delayed: `u⟨ρ ⨾ ⟦ \ inner ⟧⟩`, which `names`
  normalises when a goal needs the value.
- **Adjustments act on payloads only.** Transporting a telescope along
  `σ` (`ttrans`, `Core/Tele.v`) moves each entry to its variable's image
  under `σ` (dropping it when `σ` substitutes it by a term) and composes
  `σ` onto its payload; no value is touched. The key structure is
  rebuilt, O(n) in the entries, and the entries' counts restart. A
  pending adjustment kept at the root would make transport O(1), but a
  look-up through it has to find which entry `σ` sends to the variable
  asked for, an inverse of `σ` the library does not compute; transport
  is rare next to look-up and extension, so it pays the O(n). A
  singleton substitution `⟦ x := u ⟧` on `Γ & x ~ A & Θ` drops the entry
  and leaves `Θ`'s payloads with `⟦ x := u ⟧` composed on. Outer entries
  are unaffected because their delayed weakening past `x` comes first.
- **Invariant.** A telescope carries a boolean check (its proof in
  `SProp`) that its counts are keyed, 0 by default and at the bound
  label, and that every entry's counts are below them; the shift for an
  entry is then exactly the number of entries added after it, per
  label. The check is never run: extension and transport build its proof
  from the previous one.
- **Equality** is on the nose, as for adjustments: same entries in the same
  order with the same payload data. Two payloads with the same value up
  to `names` are different data, as they are in adjustments. No proof in
  view states an equation between contexts; they are related by
  adjustments (the relation below), which compare values through look-ups
  and `names`.

## Constructors, and their normal form

What users write, and what `names` keeps open terms in, for both kinds:

    ∅                         the empty context
    Γ & x ~ A                 extension by an entry for the label x
    σ ▹ Γ                     transport along an adjustment σ of the keys' sort:
                              a variable σ renames moves (its value under σ),
                              one σ substitutes by a term leaves the context
                              (and, in a telescope, is substituted into the
                              entries inside it)
    Γ {{ ρ }}                 values substituted by an adjustment of another
                              sort (System F's term contexts)

with `u & x ~ q`, `u + w`, `q · u`, `0`, `δ v` and `σ ▹ u` (transport
along a renaming, collisions adding) for usage vectors.

Every expression built from these over atoms (context variables `Γ`,
which are never expanded) normalises to a finite list of entries over one
transported atom,

    ⟪ y ~ B; x ~ A | σ ▹ Γ ⟫        innermost first, as context forms are

with `σ` an adjustment in its normal form (`docs/hnorm.md`), and the
entries the values at the variables `σ`'s image leaves free. For an
unordered context the entries are a set (`names` lists them in a fixed
order); for a telescope they are in the telescope's order, each value in
the scope of the entries outside it, and `σ ▹ Γ` is outside them all. The
rules:

- `Γ & x ~ A` is `⟪ x ~ A | ⟦ \ x as _ ⟧ ▹ Γ ⟫`;
- transport composes, `σ ▹ (τ ▹ Γ) = (τ ⨾ σ) ▹ Γ`, and moves each entry to
  its image under `σ` (or drops it, when `σ` substitutes it), its value
  under `σ`;
- maps of values fuse and go through entries and transports.

The transport laws need `σ` to be injective on the context's variables
(no two entries meet); every adjustment in the examples is (weakening,
renaming, opening, closing, lifting, singleton substitution).
Contraction, which is not, is stated through the relation instead
(decision 7).

## The relation

For a judgement `P : C → T 0 → V → Prop` on terms, `C` either kind of
context and `V` its values,

    σ ∷ Γ ⇒[P] Δ   :=   All Γ (fun v A => P Δ ((var v) [σ]) A)

(`crel`, `Core/Context.v`; for a telescope the value is also moved,
`A [σ]`). As with substitution, the user never sees where `σ` sends a
variable as data (a renaming or a term with its payload): only the
term `(var v) [σ]`, which `names` computes. The syntax's variables and
substitution, with their laws, come from the sort's `Subst T tv`
instance (`Core/NamesLaws.v`), found from the term family `T`: the
instance `t [a]` (which is `subst a t`) is written with, from the
syntax's laws, which the user proves once:

    (* Lambda *)
    Definition lamS := Syn lam_sig kl (@tvar).
    Lemma lam_laws : Lawful lamS.
    Instance tm_subst : Subst tm _ := lawful_subst lam_laws.
    (* System F *)
    Definition sysF := Syn sysF_sig (kl_ty, kl_tm) (@tyvar, @tmvar).
    Lemma sysF_laws : Lawful sysF.
    Instance ty_subst : Subst ty _ := lawful_subst sysF_laws.
    Instance tm_subst K : Subst (tm K) _ := lawful_subst sysF_laws.

The instance is the library's substitution of that sort
(`lawful_subst_`: the syntax's laws, the sort, the other sorts' scopes)
with the user's variable constructor (`@tvar`, `@tmvar K`). Goals
therefore read `(tvar v) [σ]`, `names` leaves its
results as `subst`, and rewriting with hypotheses from the relation
matches the user's own terms.

Two judgements cover the uses:

- renaming (`ren`): `P Δ t A := ∃ w, t = var w ∧ Δ ∋ w ~ A`;
- the user's typing itself: `P := types`, `σ ∷ Γ ⇒[types] Δ`.

The library proves, for any `P` (`Core/Context.v`):

| lemma | needs of `P` |
|---|---|
| `crel_id`: `⟦⟧ ∷ Γ ⇒[P] Γ` | `P Γ (var v) A` when `Γ ∋ v ~ A` |
| `crel_under`: `σ ∷ Γ ⇒[P] Δ → ⟦ x \| R \ y \| R[σ] ⟧ ∷ Γ & x ~ A ⇒[P] Δ & y ~ A` | `P (Δ & y ~ A) (var y) A`, and `P` stable under weakening (`wk_stable`: `P Δ t A → P (Δ & y ~ B) (t [⟦ \ y as _ ⟧]) A`) |
| `crel_weaken`: `σ ∷ Γ ⇒[P] Δ → ⟦ \| R \ y as _ \| R[σ] ⟧ ∷ Γ ⇒[P] Δ & y ~ B` | stable under weakening |
| `crel_single`: `P Γ u A → ⟦ x := u ⟧ ∷ Γ & x ~ A ⇒[P] Γ` | the variable case |
| `incl_ctrans`: for `σ` renaming `Γ`'s entries injectively, `σ ▹ Γ ⊆ Δ ↔ σ ∷ Γ ⇒[ren] Δ` | — |
| composition | `P` stable under the relation (the substitution lemma itself): not in the library |

with `ren_id`, `ren_under`, `ren_weaken` the renaming instances.
"Stable under weakening" for the renaming judgement is generic
(`ren_wk`); for typing it is the user's weakening lemma, proved first
with the renaming judgement (STLC's `types_wk` is `weakening1`). That is
the usual two-step metatheory, and the library's part of it is the table
above.

Telescopes read values the same way: `tval Γ x i` is the entry's value
as a term of the whole telescope, its payload substituted through the
syntax's laws (`tval_here`: `tval (Γ & x ~ A) x 0 = Some (A [⟦ \ x as _ ⟧])`,
`tval_there`, `tval_other`, `tval_ttrans`). The side conditions of
transport (`σ` renames `x⁽ⁱ⁾` to `y⁽ʲ⁾`, injectivity) are still stated on
where `σ` sends a variable (`apply_var σ v = Rename w`), since transport
drops entries `σ` substitutes by a term even when the term is a
variable; `names` evaluates them.

**Reducing relation goals.** `names` splits `σ ∷ Γ ⇒[P] Δ` when `Γ` is
built by `&` (`crel_cons_intro`): one goal per entry,
`P Δ ((var x) [σ]) A`, and one for the rest,
`⟦ \ x as _ ⟧ ⨾ σ ∷ Γ' ⇒[P] Δ`; `∅` closes. Its usual pass then computes
the substituted variables and normalises the adjustments, and a goal
left with the rest is closed by a hypothesis or, when the adjustment is
the identity, becomes the variable case (`crel_id`). So
`⟦ x := e ⟧ ∷ Γ & x ~ B ⇒[types] Γ` becomes `Γ ⊢ e ~ B` and
`∀ v A, Γ ∋ v ~ A → Γ ⊢ tvar v ~ A`, and STLC's `substitution1` is
`apply (substitution He); names` with `exact He'` and the variable rule.
The lemmas above stay lemmas (`crel_under` in the LAM cases); `names`
does not apply them, since they leave the user's side conditions.

**Context expressions.** Before its pass, `names` pushes a values'
substitution through the entries (`ctx_subst_cons`, `ctx_subst_empty`)
and fuses two at an atom (`ctx_subst_comp`), so that one is left at each
context atom with its adjustment normalised by the pass; after it, an
identity there goes (`ctx_subst_id`). An equation between contexts built
from `∅`, `&` and `{{ }}` over the same atoms is then one between the same
forms (`same_form`). It looks for `{{ }}` where contexts are (an
argument of a proposition, along its `&`s, under connectives and
quantifiers), not inside terms, which would mean traversing every term.

**Maps of a substitution's payloads.** A relation goal under a type
binder maps a term substitution's payloads by a type substitution,
`σ <&> {{ w }}` (`pmap`, `Core/GPMap.v`). `names` fuses two such maps,
`σ <&> {{ a }} <&> {{ b }}` to `σ <&> {{ b ⨾ a }}` (`pmap_fuse`, with
`subst_on_comp`; the proof built from the two functions, not found by
unification), before its pass (as the user wrote it) and after it (as
it pushed a type substitution into a term substitution), and normalises
the composite. Its pass reads a type substitution inside a term
substitution through the term's own substitution, so `(t [σ]) {{ w }}`
is `(t {{ w }}) [σ <&> {{ w }}]` (`SingleNames`). This needs a syntax
with several sorts, and `names` only looks for maps there.

### System F: term contexts

A term context's values are types, which mention the type variables, so
a type substitution `ρ` maps them: `Γ {{ ρ }}` (`ctx_subst`,
`Core/Context.v`) is `cmap (subst ρ) Γ`, the keys unchanged, for any
sort with a `Subst` instance. `cmap g Γ` maps the values of any context;
its lemmas are the look-up (`has_cmap`, `has_cmap_inv`, `All_cmap`),
`cmap_empty`, `cmap_cons`, `cmap_id`, `cmap_cmap` and `cmap_ext`, and for
`{{ }}` the instances `ctx_subst_cons`, `ctx_subst_id` and
`ctx_subst_comp` (`Γ {{ τ }} {{ ρ }} = Γ {{ τ ⨾ ρ }}`). The notation is in
`ctx_scope`, which is bound to `vmap`: an argument of context type reads
`{{ }}` as `ctx_subst`, and every other position keeps System F's own
`t {{ a }}`. So the example does not open `ctx_scope`; a context outside
an argument position is written `(…)%ctx`.

`Examples/SystemFTyping.v` has two contexts, `Δ : ctx unit` for type
variables and `Γ : ctx (ty 0)`, and opens a type binder with any name,
weakening `Γ`'s types past it:

    TLAM : (∀ x, Δ & x ~ tt ;; Γ {{ ⟦ \ x as _ ⟧ }} ⊢ b {{ ⟦ · \ x ⟧ }} ~ B [⟦ · \ x ⟧])
           → Δ ;; Γ ⊢ tlam b ~ tyall B

The type substitution lemma is stated with the relation on type
contexts, `wfk Δ A _ := wf Δ A` as the judgement:

    ρ ∷ Δ ⇒[wfk] Δ' → Δ ;; Γ ⊢ t ~ A → Δ' ;; Γ {{ ρ }} ⊢ t {{ ρ }} ~ A [ρ]

The proof is the STLC one: `crel_under` under the type binder, and
`names` for every equation between terms, types, adjustments and
contexts. Its corollaries are weakening
by a type variable, instantiation (`Δ & x ~ tt ;; Γ {{ ⟦ \ x as _ ⟧ }} ⊢ t ~ B`
and `wf Δ A` give `Δ ;; Γ ⊢ t {{ ⟦ x := A ⟧ }} ~ B [⟦ x := A ⟧]`, with
`names` splitting the relation goal), one name sufficing for `TLAM`,
and preservation of types by the type β-rule. `wf` has the same two
steps as STLC's typing (renaming, then substitution).

Term renaming and substitution follow, for the judgement at fixed type
variables (`typesk Δ`). Under a type binder the relation is carried
across the type weakening, the contexts' values and the substitution's
payloads alike (`crel_tsub`, from `crel_cmap`):

    (∀ t A, P Γ' t A → Q (Γ' {{ w }}) (t {{ w }}) (A [w])) →
    σ ∷ Γ ⇒[P] Γ' → σ <&> {{ w }} ∷ Γ {{ w }} ⇒[Q] Γ' {{ w }}

its equation (`σ`'s variables mapped are `σ <&> {{ w }}`'s) shown by
`names`. Then weakening by a term variable, the substitution lemma
(type weakening, `tweakening`, as `crel_tsub`'s premise), instantiation
and the β-rule, each case `names; same_form` as in STLC.

### A dependent calculus: telescopes

`Core/TeleRel.v` states the relation for telescopes, where a value is
moved too:

    trel P σ Γ Δ   :=   ∀ v A, thas Γ v A → P Δ ((var v) [σ]) (A [σ])

with `thas Γ v A` the look-up (`tval`: the entry's payload, its delayed
weakening applied, as a term of the whole telescope), and the same
lemmas as for unordered contexts: `trel_id`, `trel_weaken`, `trel_under`
(the binder's value substituted, `Γ & x ~ A` to `Δ & y ~ A [σ]`),
`trel_single`, and the renaming instances (`tren`). Their proofs take an
entry apart (`thas_cons_cases`: the new entry, its value weakened past
itself, or an older one weakened past it) and need one adjustment
equation each, which `names` shows.

`Examples/LambdaPi.v` is a λΠ-calculus with `star : star`, its rules
opening binders as STLC does (`tcons Γ x A ⊢ B [⟦ · \ x ⟧] ~ star`), and
`APP` substituting the argument into the codomain. Renaming, weakening,
the substitution lemma, instantiation and the β-rule are the STLC proofs
with `trel`, every equation `names; same_form`. Context well-formedness
(`⊢ Γ`), which would need the ordered fold `AllT`, is not stated: the
lemmas do not need it.

### How general the relation is

`⇒[P]` is one instance of a more basic form, the conjunction over a
context's entries:

    All Γ Q   :=   ∀ v A, Γ ∋ v ~ A → Q v A
    σ : Γ ⇒[P] Δ   =   All Γ (fun v A => P Δ ((var v) [σ]) (A [σ]))

and `All` is complete for what can be "mapped out of" a context, in
these senses:

- **Unordered contexts** are finite maps: as an object, a context is the
  coproduct of its variables, so a map out of it is a product over its
  entries, and a map into a commutative monoid out of it is a fold.
  `All` is the fold into `(Prop, ∧, True)`. Any
  property computed entry by entry, independently of order, is a fold,
  and every fold into `Prop` is equivalent to an `All` (a conjunction is
  a conjunction of its parts).
- **Telescopes**: a map into `Γ` from `Δ` is, by the universal property of
  context extension, a substitution for the first entries and a term
  for the last whose type is the last value under that substitution: an
  iterated dependent pair. Once `σ` is given as data, every component's
  type is known (`A [σ]` uses `σ` on the entries outside `v`, which are
  all there), so the iterated pair is a product again: `⇒[P]`, with `P`
  the typing judgement, is exactly the well-typed substitutions. That is
  why the data (an adjustment) and the property (`All`) are kept apart.
- **Usage-annotated contexts**: a map out of `(Γ ; u)` at the resources `w`
  is an iterated separating conjunction of scaled entries,
  `(⊛ᵥ uᵥ · Qᵥ) w`, with Wood and Atkey's `∗` and `r ·` (a variable used
  `r` gets `r` copies). Unfolding them and collapsing the nested
  inequalities by monotonicity and transitivity,

      (⊛ᵥ uᵥ · Qᵥ) w   ↔   ∃ W, (∀ v, Qᵥ (W v)) ∧ w ≤ Σᵥ uᵥ · W v

  (with `W` the rows of a functional linear map). Wood and Atkey build
  environments this way entry by entry (`⟨⟩` from `I∗`, `⟨ρ, σ⟩` from `∗`,
  `⟨M⟩` from `r ·`), and their Definition 4, which the usage relation
  below follows, is equivalent for kits (`psh`). So the usage relation
  is complete in the same way.

What `All` does *not* cover:

- **Properties of a telescope's structure** rather than maps out of it,
  such as well-formedness (each value is a type in the entries outside
  it). These need the prefix, an ordered fold `AllT`, which may be added
  later; the relation does not need it, a dependent calculus's `⊢ Γ`
  does.
- **Non-local properties** (the number of entries, "no gaps"): ordinary
  folds, which the structure provides but which are not relations.
- **Environments of semantic values** (an interpreter, normalisation by
  evaluation, Wood and Atkey's denotational semantics) are not contexts
  and are not handled here. They are better handled as adjustments to
  closed terms (of a syntax of values), possibly later. Relations between two substitutions
  (binary logical relations) are `All Γ (fun v A => R A ((var v) [σ₁])
  ((var v) [σ₂]))`, two adjustments, and are covered.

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
  `(Q Ψ)ᵢ = Σⱼ Qⱼ * Ψⱼᵢ`. The 2022 paper states `Ψ` as a *relational*
  linear map (`Q` related to `P` meaning `P ≤ Q Ψ`), so that proofs of
  relatedness are built and taken apart by constructors, and the
  look-up for every pair it relates.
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

As they do it: relational linear maps, environments quantified over
related usages, kits; the library's own parts are the vectors, the
contexts, `All`, and `names` on the vector expressions.

**The semiring.** A class `PoSemiring R` with `≤`, the operations, the
2022 laws as Leibniz equations (no setoids) and decidable `=` and `≤`
(both needed: `=` to keep vectors canonical, `≤` to decide concrete
goals). Instances: `{0, 1, ω}`, `nat` with `=` (exact counting), the
one-element semiring.

**Vectors.** `use := vmap R` (default `0`, so finite support, keyed
by labels only, like contexts), with `0`, `u + w`, `r · u`, `δ v`,
`u & x ~ q`, the pointwise `≤`, and transport along a renaming
`σ ▹ u`, which adds the usages of variables sent to the same place.
Every vector over `Γ & x` is `u & x ~ q` for exactly one `u` and `q`
(`q` is its value at `x`, `u` the rest unshifted), which is how vectors
are taken apart.

**Contexts and usages stay apart.** A judgement is `Γ ; u ⊢ t ~ A`, with
`Γ : ctx V` the types and `u : use` the usages. Rules split `u`, never
`Γ`, and binders extend both:

    | VAR v A    : Γ ∋ v ~ A → u ≤ δ v → Γ ; u ⊢ tvar v ~ A
    | LAM b A B  : (∀ x, Γ & x ~ A ; u & x ~ 1 ⊢ b [⟦ · \ x ⟧] ~ B) → Γ ; u ⊢ tlam b ~ Lol A B
    | APP f e A B u₁ u₂ : u ≤ u₁ + u₂ → Γ ; u₁ ⊢ f ~ Lol A B → Γ ; u₂ ⊢ e ~ A
                          → Γ ; u ⊢ tapp f e ~ B
    | BOX e r A u₁ : u ≤ r · u₁ → Γ ; u₁ ⊢ e ~ A → Γ ; u ⊢ tbox r e ~ Bang r A

A variable of `Γ` that `u` does not mention has usage `0`. The order of
entries, and the tree-versus-list question the 2022 paper deals with
(trees so that extension is injective, renaming to smooth over the
rest), do not arise: `vmap` is extensional and keyed by labels.

**Linear maps** (their Definition 3), relational: `Ψ : lin` is a relation
`Ψ u w` between vectors (read "`w ≤ u Ψ`": `u` the usages of the term's
context, `w` those of the result's) with

- `u ≤ u' → w' ≤ w → Ψ u w → Ψ u' w'`;
- `u ≤ 0 → Ψ u w → w ≤ 0`;
- `u ≤ u₀ + u₁ → Ψ u w → ∃ w₀ w₁, Ψ u₀ w₀ ∧ Ψ u₁ w₁ ∧ w ≤ w₀ + w₁`;
- `u ≤ r · u' → Ψ u w → ∃ w', Ψ u' w' ∧ w ≤ r · w'`;
- `∀ u, ∃ w, Ψ u w ∧ ∀ w', Ψ u w' → w' ≤ w`.

The library's maps, each a relation stated by taking vectors apart, so
proofs of relatedness are built and taken apart by those statements:

| map | `Ψ u w` | theirs |
|---|---|---|
| `lid` | `w ≤ u` | `I` |
| `lren σ` (`σ` a renaming) | `w ≤ σ ▹ u` | `I_{f×id}`, Lemma 6.5 |
| `Ψ ⨾ Φ` | `∃ v, Ψ u v ∧ Φ v w` | `ΨΦ` |
| `lunder x y Ψ` | on `u & x ~ q` and `w & y ~ q'`: `Ψ u w ∧ q' ≤ q` | `(Ψ 0; 0 I)`, Lemma 6.11 |
| `lsingle x p` | on `u & x ~ q`: `w ≤ u + q · p` | `(I; P)`, Corollary 6.10 |

**Environments** (their Definition 4). For `σ` an adjustment (the data),
`Ψ` a linear map, and a judgement `P : ctx V → use → T 0 → V → Prop`,

    σ ; Ψ : Γ ⇒[P] Δ   :=   All Γ (fun v A => ∀ u w, Ψ u w → u ≤ δ v →
                                                P Δ w ((var v) [σ]) (A [σ]))

and an environment from `(Γ ; u)` to `(Δ ; w)` is that with `Ψ u w`. The
look-up is quantified over every pair `Ψ` relates, not just `(u, w)`, so
relocation (their Lemma 1) is immediate: the same `σ ; Ψ` serves any
`(u', w')` with `Ψ u' w'`, which is how it goes into subterms. Without
usages (the one-element semiring) it is the plain relation.

**Kits** (their Definition 6.1): what `P` must provide, `psh` (`w ≤ w' →
P Δ w' t A → P Δ w t A`), `vr` (a usage-checked variable is a `P`), and
`wk` (weakening by an entry used `0`). Two kits:

- renaming: `P Δ r t A := ∃ y, t = var y ∧ Δ ∋ y ~ A ∧ r ≤ δ y`, with
  `Ψ := lren σ`;
- substitution: `P Δ r t A := Δ ; r ⊢ t ~ A`, its `psh` the user's
  subusaging, its `wk` the user's weakening (from the renaming kit).

The library proves, for a kit:

| lemma | from |
|---|---|
| identity: `⟦⟧ ; lid : Γ ⇒[P] Γ` | `vr`, `psh` |
| under: `σ ; Ψ : Γ ⇒[P] Δ → ⟦ x \| R \ y \| R[σ] ⟧ ; lunder x y Ψ : Γ & x ~ A ⇒[P] Δ & y ~ A [σ]` | `vr` for `y`, `wk` for the rest (Lemma 6.11) |
| weaken: `σ ; Ψ : Γ ⇒[P] Δ → σ ⨾ ⟦ \ y ⟧ ; Ψ ⨾ lren ⟦ \ y ⟧ : Γ ⇒[P] Δ & y ~ B` | `wk` |
| singleton: `Γ ; p ⊢ e ~ A → ⟦ x := e ⟧ ; lsingle x p : Γ & x ~ A ⇒[⊢] Γ` | `vr`, `psh` |
| split, scale, zero | the linear-map laws |
| composition | the substitution lemma itself |

and a user's substitution lemma is the traversal written out for their
syntax: VAR looks up (`u ≤ δ v`), a multiplicative rule splits `u ≤ u₁ + u₂`
into `w ≤ w₀ + w₁` by the third law and recurses with the same `σ ; Ψ`
relocated, boxes scale, units use the zero law, binders go under. Rules
are ordinary constructors with `≤` premises; the 2022 paper's generic
description language (`Premises`, with `∗`, `×̇`, `r ·`, `I∗`) would let
the library derive the traversal, but needs a generic syntax the library
does not have, so it is left out.

**`names`** (with `Core/UsageNorm.v` loaded) normalises vector
expressions to sums of monomials and entries,

    c₁ · ↑κ₁ (τ₁ a₁) + … + cₙ · ↑κₙ (τₙ aₙ) + c · δ x^i + …

where each `aⱼ` is an atom (a vector variable, or `δ v` at a variable
atom), `τ` is a run of tails `utail`, `↑κ` a run of `ucons … 0` (shifts),
and each coefficient is a polynomial over the scalar atoms and heads
`uhead y (τ a)` (non-commutative products, commutative sums). One
reflective lemma from the semiring laws, no setoids. It takes the
library's linear maps apart (`lunder x y Ψ` to `Ψ` on the tails and `≤` on
the heads, `lsingle` and `lwk` to their inequalities, `lid` to `≤`),
closes `≤` and `=` between vectors when they hold for all values of the
atoms, and elsewhere shows each vector argument in normal form when that
is smaller.

**Completeness.** Put both sides in canonical form (each atom split into
its head and tail at every label the other monomials tail it by, so the
atoms are independent; labels decided by the goal's facts, as for
adjustments). Then `u ≤ w` holds for all values of the atoms if and only
if these coefficient conditions hold, and likewise for `=`
(`vconds_complete`):

- each entry `x^i`, compared position by position;
- for each atom `a`, label `y` and count `n`, the sum of the coefficients
  of `a`'s monomials whose shifts `κ` put `y` `n` times;
- for each atom, the sum of all its coefficients.

The necessity direction instantiates the atoms: all at `0` for the
entries, `a` at `δ (y, j)` with `j` large for the per-label sums, `a` at
`δ` of a label fresh for the goal for the totals. `names` closes the goal
only when every condition is trivial (both sides of the same
polynomial), and never leaves the conditions as goals: under hypotheses
about the atoms (`u ≤ w ⊢ utail x u ≤ utail x w`) the goal can hold
where the conditions do not.

**Building derivations.** For concrete terms the split premises are
existentials. The 2022 paper's elaborator becomes, later and optional,
a tactic that picks `u₁, u₂` from per-semiring inverse tables (all
`p + q` above `r`, and so on) with backtracking; for `{0, 1, ω}` only
variables used `1` split two ways. Until then users give the splits.

### What is done

`Core/Usage.v` has the class and its laws (`PoSemiring`,
`PoSemiringLaws`), the instances `{0, 1, ω}` (`lin3`), `nat` with `=` and
the one-element semiring; vectors (`use`, `uzero`, `uadd`, `uscale`,
`udelta`, `ucons`, taken apart by `uhead` and `utail`) with their
pointwise order and identities; relational linear maps (`lin`) with
`lid`, `lunder`, `lsingle`, `lwk y` (weakening by `y` used `0`) and
composition `lcomp`; environments (`env`) and kits (`kit`), the renaming
kit (`uren`), and `env_id`, `env_under`, `env_weaken` (with
`lcomp Ψ (lwk y)`) and `env_single`.

Differences from the proposal above:

- **No transport of vectors** (`σ ▹ u`) and no `lren σ`: a renaming's
  environment carries any linear map, and the ones the lemmas build
  (`lid`, `lunder`, `lcomp … (lwk y)`) are enough for weakening and
  renaming under binders. Contraction would need `lren`.
- **The fifth law** (a greatest related vector) is left out: no lemma
  uses it.
- **`names` on vectors is in `Core/UsageNorm.v`**, which installs itself
  in `names` (`SingleNames.names_hook`) when loaded, so developments
  without usage vectors do not pay for it. The example's linear-map goals
  after `env_under` and `env_single` are `names` (`Tests/UsageTests.v`
  has more).

`Examples/Linear.v` is the linear λ-calculus over any `R` (`LFn r A B`,
the argument used `r`, `APP` with `u ≤ u₁ + r · u₂`). Its traversal is
proved once for any judgement with a kit (`traverse`), and gives
renaming (`uren`) and the substitution lemma (`types`, its kit from
subusaging, the variable rule and weakening); then instantiation
(`u + r · p`) and the β-rule. Over the one-element semiring it is STLC:
`linear_iff_stlc` relates its typing to `Examples/STLC.v`'s through the
types' erasure.

**Dependent types.** Out of scope for the first version. Quantitative
type theory (Atkey 2018) checks types at usage `0`, which in this design
would be a second judgement on the values of a telescope, with `0 · u`;
nothing above prevents it.

## Plan

1. `Core/VMap.v`: the unordered structure, canonicity, extensionality,
   look-up, extension, transport (injective case), maps; unordered
   contexts and usage vectors on it. `Core/Tele.v`: telescopes, entries
   as payloads, delayed weakenings by count snapshots, look-up,
   extension, transport (injective case). *Done.*
2. `All` (unordered, at `Prop`) as the primitive; the relation, `⊆` and
   their lemmas from it (`Core/Context.v`, rewritten); `names` on
   relation goals; STLC on the new contexts. *Done.*
3. `names`: normal forms of context expressions (the display
   `⟪ … | σ ▹ Γ ⟫`, look-ups in them). *Done for `{{ }}` and maps of
   payloads* ([above](#the-relation)); transport `σ ▹ Γ` is not (its
   laws carry injectivity side conditions, and no example uses it).
4. System F typing (`{{ ρ }}` on term contexts), and a small dependent
   calculus on telescopes. *Done* (`Examples/SystemFTyping.v`,
   [System F](#system-f-term-contexts); `Core/TeleRel.v`,
   `Examples/LambdaPi.v`, [telescopes](#a-dependent-calculus-telescopes)).
5. Usage vectors (`Core/Usage.v`): the posemiring class and instances,
   vectors, relational linear maps and the library's maps, environments
   and kits with their lemmas, `names` on vector expressions and
   linear-map goals; a linear λ-calculus (the
   prototypical system above, over `{0, 1, ω}`) with its substitution
   lemma, and the same proof over the trivial semiring as the check that
   nothing is lost for STLC. *Done* ([what is done](#what-is-done)); the
   example is over any `R`.

## Decisions

1. Unordered contexts whose values mention another sort keep one pending
   adjustment at the root (it acts on the values, not the keys, so a
   look-up needs no inverse of it).
2. `names` reduces relation goals; there is no separate tactic.
3. Usage environments as Wood and Atkey do them: relational linear maps,
   look-ups quantified over related usages, kits.
4. Equational posemiring laws (the 2022 paper's).
5. `All`, unordered and at `Prop`, is the primitive; an ordered `AllT`
   for telescopes may come later. Environments of semantic values are
   not contexts; they would be adjustments to closed terms, possibly
   later.
6. Gaps in domains are allowed: a context is a finite map with `option`
   entries, so `⟦ \ x ⟧ ▹ Γ` (nothing at `x⁰`) is a context, transport is
   total, and the normal form's tail `σ ▹ Γ` is itself a context.
7. Contraction is stated only through the relation (`⟦ x¹ := x⁰ ⟧ :
   Γ & x ~ A & x ~ A ⇒[ren] Γ & x ~ A`). Transport is used only along
   adjustments injective on the context's entries (weakening, renaming,
   opening, closing, lifting, singleton substitution), and its laws
   carry that side condition; there is no collision rule for contexts.

## Questions

- Transport `σ ▹ Γ` in `names`'s normal forms (step 3's rest): its laws
  need injectivity side conditions; should `names` discharge them, or
  leave them as goals?
- `names` on usage vectors: the reflective normal form above, or the
  vector lemmas left to users?

Next: the POPLmark challenge (System F<: with records and patterns) as a
larger test of contexts and `names`.
