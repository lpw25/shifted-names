# Contexts: unordered contexts, telescopes, usage vectors (proposal)

Status: the [plan](#plan) is implemented, steps 1 to 8
(`Core/VMap.v`, `Core/Tele.v`, `Core/Context.v`, `names` on relation
goals, STLC on the new contexts; System F's term contexts,
`Examples/SystemFTyping.v`; a dependent calculus on telescopes,
`Core/TeleRel.v`, `Examples/LambdaPi.v`; usage vectors, `Core/Usage.v`,
`Examples/Linear.v`), and `names` normalises context expressions,
look-ups of every form, and usage vectors, each with a completeness
theorem ([normal forms](#constructors-and-their-normal-forms),
[what is done](#what-is-done)). Transport of a context along an
adjustment was in the proposal and is not in the library: contexts are
renamed along the renaming type instead ([renamings](#renamings),
`Core/Renaming.v`). POPLmark parts 1 and 2 (System F<: with records
and patterns) are done on telescopes and unordered contexts
([POPLmark](#poplmark)). What is not done is still a proposal.
Contexts bind labelled variables only, and there are two structures:
unordered contexts (no weakening) and telescopes (entries with delayed
weakenings). Usage vectors follow Wood and Atkey.

## How contexts are used

Before this design only `Examples/STLC.v` used contexts (the old `Core/Context.v`). Every use in
its proofs is one adjustment relating two contexts, in one of two
flavours:

| where | what is used | flavour |
|---|---|---|
| `weakening`, VAR | `Γ =[σ]=> Δ` gives `w` with `σ v = w` and `Δ ∋ w ~ A` | renaming |
| `weakening`, LAM | `ctx_map_under`: `Γ =[σ]=> Δ → Γ & x ~ A =[⟦ x \| R \ y \| R[σ] ⟧]=> Δ & y ~ A` | renaming |
| `substitution` | `forall_has Γ (fun v B => Δ ⊢ subst σ (tvar v) ~ B)` | substitution |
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
  `Δ`'s value at `σ v` is `subst σ A`; 2 then also substitutes the binder's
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
  variables with values), `vrename` (the keys renamed by a function on
  variables, its laws under injectivity on the support).
- **Unordered contexts**: `ctx V := vmap (option V)` (default `None`). A
  context binds labelled variables only, never bound ones, and a binder is gone
  under by opening it with a label (see [Binders](#binders)). Domains may
  have gaps (`vput`, `vrename`), so a label's entries need not start at
  index 0 or be contiguous.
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
- **Adjustments act on payloads only.** No operation of the library
  moves a telescope's keys along an adjustment; the relation
  ([below](#a-dependent-calculus-telescopes)) carries values across
  through look-ups instead.
- **Invariant.** A telescope carries a boolean check (its proof in
  `SProp`) that its counts are keyed, 0 by default and at the bound
  label, and that every entry's counts are below them; the shift for an
  entry is then exactly the number of entries added after it, per
  label. The check is never run: extension builds its proof
  from the previous one.
- **Equality** is on the nose, as for adjustments: same entries in the same
  order with the same payload data. Two payloads with the same value up
  to `names` are different data, as they are in adjustments. No proof in
  view states an equation between contexts; they are related by
  adjustments (the relation below), which compare values through look-ups
  and `names`.

## Constructors, and their normal forms

What users write:

    ∅, tempty                 the empty context
    Γ & x ~ A, tcons Γ x A    extension by an entry for the label x
    Γ & x, tskip Γ x          extension by an empty binding for x: a variable with no value
    ctx_subst ρ Γ, cmap g Γ   values substituted, or mapped (unordered contexts)

and the look-ups `vat Γ v`, `vget Γ x i` and `has Γ v A` (unordered),
`tval Γ x i` and `thas Γ v A` (telescopes). An empty binding shifts the
variables on its label as an entry does and has no value at `x⁰`
(`ctx_skip Γ x` is `vcons Γ x None`). There is no transport of a context
along an adjustment: contexts are related by adjustments
([the relation](#the-relation)), renamings among them.

`names` normalises all of these, labels decided by the goal's facts as
for adjustments (`Core/LabelDec.v`, shared with `Core/UsageNorm.v`), the
table of labels and the proof of the facts built once for a goal. Each
normal form is reached by computation (one reflective lemma and
`vm_compute`), read back, and rewritten in one step.

**Unordered contexts** (`Core/CtxNorm.v`). Maps are pushed into the
entries first (`cmap_cons`, `ctx_subst_cons`, `cmap_skip`,
`ctx_subst_skip`, `cmap_empty`, `ctx_subst_empty`), fused at an atom (`cmap_cmap`, `ctx_subst_comp`) and
dropped when they are the identity (`cmap_id`, and `ctx_subst_id` after
the pass), with the proof built from those lemmas. What is left is a base
(an atom or `∅`) with entries. Entries on labels decided distinct
commute (`ctx_cons_comm`), so the normal form keeps the entries sorted
by the order the facts give their labels, the greatest outermost; this
works for concrete labels and for label variables the context orders
(`label_lt x y`). Entries on one label keep their order, and an entry
whose label is not decided against its neighbour stays where it is. An
empty binding is an entry whose value is `None`: it is sorted with the
others, and a look-up that ends at it finds nothing.

- `cnorm_sound`: the normal form is the same context.
- `cnorm_complete`: for two context expressions all of whose labels are
  decided, if they are equal for every type of values and every value of
  their atoms, their normal forms are the same. The free model has
  values `nat + N`: entry `k` has `inl k`, and atom `n` is a context with
  one entry `inr n` at a label fresh for the goal.

**Look-ups in unordered contexts.** A variable is put in normal form, a
run of shifts (weakenings `rn_var ⟦ \ y as _ ⟧`) on `x^i` or on a
variable atom, a shift by a label decided against `x` going into the
index. The look-up removes an
entry on `y` for each shift by `y` (one is found past entries decided
distinct), then follows `x^i` down the entries: to the value, to nothing
(at `∅`), or stuck at an undecided label or at the base, as a look-up in
what is left. `names` makes the look-ups of the goal; a look-up
`has Γ v A` that is the goal becomes `B = A`, `False`, or a `has` in
less, and `names in H` does the same to a hypothesis (`B = A`, the goal
closed, or a `has` in less).

- `clook_sound`.
- `clook_complete`: for variables `x^i` and decided labels, two
  look-ups are equal for every value of the atoms exactly when their
  results are the same. The free model gives each atom a value at every
  label of the goal and every index below a bound, which records the
  atom, the label and the index.

**Look-ups in telescopes** (`Core/TeleNorm.v`, one of the passes
`names` calls, `Core/NamesTac.v`). A telescope has no
exchange, so it is its own normal form. A look-up, `tval Γ x i` or
`thas Γ v A`, follows the variable from the outermost entry inwards:
past an entry on a label decided distinct (`tval_other`), into the index
for one on its own label (`tval_there`), and past the entry that a
shift by its label skips, each step weakening the result past the entry
(an empty binding alike, `tval_skip_there`, `tval_skip_other`);
it ends at the value (`tval_here`), at nothing (`tval_skip_here`,
`tval_empty`), or stuck. So
`thas (tcons (tcons Γ x A) y B) (fvar x 0) C` becomes
`subst ⟦ \ y as _ ⟧ (subst ⟦ \ x as _ ⟧ A) = C`, which the pass then
normalises; stuck, the goal is `option_map (subst ⟦ \ y as _ ⟧) (…) = Some C`.

- `tlook_sound`.
- `tlook_progress`: for `x^i` and decided labels, the look-up is stuck
  only at a telescope atom, so no law of telescopes applies to what is
  left. This is weaker than the completeness of the others: the values
  are terms of the user's syntax, whose free model the library does not
  have.

## The relation

For a judgement `P : C → T 0 → V → Prop` on terms, `C` either kind of
context and `V` its values,

    σ ∷ Γ ⇒[P] Δ   :=   All Γ (fun v A => P Δ ((var v) [σ]) A)

(`crel`, `Core/Context.v`; for a telescope the value is also moved,
`subst σ A`). As with substitution, the user never sees where `σ` sends a
variable as data (a renaming or a term with its payload): only the
term `subst σ (var v)`, which `names` computes. The syntax's variables and
substitution, with their laws, come from the sort's `Subst T tv`
instance (`Core/NamesLaws.v`), found from the term family `T`: the
instance `subst a t` is written with, from the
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
therefore read `subst σ (tvar v)`, `names` leaves its
results as `subst`, and rewriting with hypotheses from the relation
matches the user's own terms.

### Relations as substitutions

**What `P` is.** `P Δ t A` is a judgement on a term `t` over the
context `Δ` at a value `A`: a family of sets of terms, `P(Δ, A)`, one
for each context and value. A context entry `x ~ A` binds a variable
standing for a `P`-term at `A`; `σ ∷ Γ ⇒[P] Δ` says that `σ` sends each
variable of `Γ` to a `P`-term over `Δ` at the entry's value. In the
terms of a category with families, or of Kaposi and Xie's
second-order generalised algebraic theories (SOGATs), `P` is the sort
of terms that the entries bind variables of, and `σ ∷ Γ ⇒[P] Δ` is a
context morphism `Δ → Γ`, a substitution whose components are `P`'s
terms. In a SOGAT `P` is intrinsic (`Tm Γ A`); here it is any
judgement on a raw syntax, and the adjustment `σ` is the data, the
relation its typing. The instances in the examples:

| `P Δ t A` | a `P`-substitution is | file |
|---|---|---|
| `is_var`: `t` is a variable of `Δ` at `A` | a renaming | library |
| typing, `Δ ⊢ t ~ A` | a typed substitution | STLC, LambdaPi |
| well-formedness, `wf Δ t` (`A : unit`) | a type substitution | SystemFTyping |
| a renaming, or `t` a variable whose bound is below `A` (`nrel`) | a narrowing | FSubSub |
| subtyping, `Δ ⊢ t <: A` | a substitution of types within their bounds | FSubSub |

**The operations.** The library has, for every `P`, the operations of a
substitution in a category with families, with what each needs of `P`:

| operation | lemma | needs of `P` |
|---|---|---|
| empty `ε : Δ → ∅` | `crel_empty` | nothing |
| pairing `⟨σ, t⟩`, and its inverse (`Δ → Γ & x ~ A` is a `σ : Δ → Γ` and a `P`-term at `A`) | `crel_cons_iff`, `crel_cons_intro` | nothing |
| identity | `crel_id_kit` (`crel_id`) | the variable rule |
| weakening `p` | `crel_wk_kit` (`crel_weaken`) | renaming (`kit_wk`) |
| weakening into an empty binding, and back | `crel_wk_skip_iff` | renaming (weakening, and contraction) |
| forgetting an entry's value | `crel_forget_kit` | renaming (the identity) |
| lifting `σ⁺` under a binder, `x` to `y` | `crel_lift_kit` (`crel_under`) | the variable rule and renaming |
| a single substitution `⟨id, u⟩` | `crel_single` | the variable rule, and `P Γ u A` |
| composition `σ ⨾ τ` | `crel_comp` | `P`'s terms along `Q`-substitutions (`stable_along P Q R`) |
| along a map of the values | `crel_cmap` | `P`'s terms mapped are `Q`'s |

The variable rule and stability along renamings are the kit, `Kit P`
(`Core/Renaming.v`): what Allais et al. call `VarLike` and `Thinnable`,
and Fiore and Szamozvancev a pointed □-coalgebra (their laws hold
trivially for a `Prop`-valued `P`). The renamings are the library's
(`renaming`: an adjustment that sends every variable to a variable,
contraction included), and a renaming `r` carries `P Δ t A` to
`P Δ' (rename r t) A` when it sends `Δ`'s entries to `Δ'`'s:

    kit_ren : ∀ r Δ Δ' t A, r ∷ Δ ⇒ Δ' → P Δ t A → P Δ' (rename r t) A

`r ∷ Δ ⇒ Δ'` is a notation for `vrel r Δ Δ'`: each entry of
`Δ` goes, by `apply_var` of the renaming, to a variable
(`Rename w`) that `Δ'` has at the same value. It needs no family of
terms; `crel_renaming_iff` states it as
`∀ v A, has Δ v A → has Δ' (rn_var r v) A`, and `crel_renaming_is_var`
makes it `crel is_var (to_adj r) Δ Δ'` at any family. Weakening is one renaming
(`kit_wk`). The kit is over renamings rather than weakenings as the rest
of the library is, and because some judgements are stable along
renamings but not along all `is_var`-substitutions: FSubSub's narrowing
relation carries `trans_ren B`, transitivity through every renaming of
`B` (`trans_ren_rename`), and a `is_var`-substitution is one on `Δ`'s
entries only, while `B` may mention variables outside them. Telescopes'
kits (`TKit`) take `trel tis_var (to_adj r) Δ Δ'`: the relation moves
the values too, so it is over the family of the values, and there is no
notation for it. The
identity, weakening, lifting and single substitutions are what Kaposi
and Xie's single-substitution calculus has; pairing and composition
are the parallel calculus' rest.

**Stable along substitutions.** `stable_along J P J'` says that a
judgement `J`, substituted along a `P`-substitution, holds in `J'`:

    stable_along J P J'  :=  ∀ Γ t A, J Γ t A → ∀ σ Δ, σ ∷ Γ ⇒[P] Δ → J' Δ (subst σ t) A

With `J' = J` it is `J`'s renaming lemma when `P` is `is_var`, and its
substitution lemma when `P` is `J`'s typing. The kit does *not* ask
that `P` be stable along `P`-substitutions: for typing that is the
substitution lemma itself, which is what the kit is for. None of the
frameworks above assumes it either: each asks for variables and
renaming, and closure under substitution is a theorem. The order is:

1. `is_var` is a kit (`is_var_kit`), with no lemma about the judgement.
2. One proof by induction on the judgement, for any `P` with a kit
   whose terms satisfy the judgement's variable rule (STLC's
   `typing_along`, FSubSub's `sub_along`, SystemFTyping's `wf_along`):

       typing_along P {Kit P} : (∀ Δ t A, P Δ t A → Δ ⊢ t ~ A) → stable_along types P types

   Its variable case is the premise; under a binder the relation goal
   is `σ⁺ ∷ Γ & x ~ A ⇒[P] Δ & x ~ A`, which `names` takes back to the
   hypothesis `σ ∷ Γ ⇒[P] Δ` by lifting with `P`'s kit; every other
   case only passes `σ` on. (This is Allais
   et al.'s generic traversal, and Bocquet, Kaposi and Sattler's
   `var•`.)
3. At `is_var`, its variable case is the variable rule: the renaming
   lemma. So typing is a kit (`kit_of_ren`).
4. At typing, its variable case is trivial: the substitution lemma.
5. Typed substitutions compose (`crel_comp` with the substitution
   lemma; STLC's `substitution_comp`), and a renaming followed by any
   `P`-substitution is one (`is_var_along`).

So asking for stability would be circular, and leaving it out costs
nothing: renaming and substitution are one proof. FSubSub gets
renaming, narrowing and substitution from `sub_along` at three
judgements. The term judgements of System F and F<: keep two proofs,
as their judgement changes with the type context under a type binder
(`crel_tsub`'s premise is a renaming of the type context for one,
type weakening for the other); one proof would need `P` to be a family
over type contexts with that transport.

Telescopes read values the same way: `tval Γ x i` is the entry's value
as a term of the whole telescope, its payload substituted through the
syntax's laws (`tval_here`: `tval (Γ & x ~ A) x 0 = Some (subst ⟦ \ x as _ ⟧ A)`,
`tval_there`, `tval_other`, `tval_empty`), which `names` makes
([above](#constructors-and-their-normal-forms)).

**Reducing relation goals.** A user registers their judgement's kit
once, as an instance: `Kit P` (`Core/Renaming.v`) and `TKit P`
(`Core/TeleRel.v`, for telescopes, the value renamed too); the renaming
judgements' kits (`is_var_kit`, `tis_var_kit`) are the library's. `names`
rewrites a relation goal `σ ∷ Γ ⇒[P] Δ`; it does not solve it. What it
leaves is closed by tactics that know nothing of `P`: `assumption`,
`exact H`. The steps:

- at `∅`, the goal goes (`crel_empty`);
- with `Γ` built by `&`, it splits (`crel_cons_entry`): one goal per
  entry, `P Δ (subst σ (var x)) A`, and one for the rest,
  `⟦ \ x as _ ⟧ ⨾ σ ∷ Γ' ⇒[P] Δ`; the pass then computes the entries'
  terms and normalises the rest's adjustment;
- by the kit's variable rule, an entry whose term is a variable of `Δ`
  at the entry's value goes (a look-up `names` makes), and so does the
  identity from `Γ` to itself (`crel_id_kit`);
- with `σ` lifted past binders that both contexts extend, the entries'
  values agreeing, the goal is the relation below them (`crel_lift_kit`,
  all the binders in one step);
- with `Γ` ending with an empty binding on `x`, there is nothing to
  relate there: the goal is `⟦ \ x as _ ⟧ ⨾ σ ∷ Γ' ⇒[P] Δ`
  (`crel_skip_iff`);
- with `σ` weakened past `y` (`σ' ⨾ ⟦ \ y as _ ⟧`) and `Δ` ending with an
  empty binding on `y`, the goal is `σ' ∷ Γ ⇒[P] Δ'`, `Δ` without it
  (`crel_wk_skip_kit`, and `crel_wk_skip_id_kit` for the identity
  weakened);
- with `σ` weakened past `y` and `Δ` ending with an entry on `y`, the
  entry's value is forgotten (`crel_forget_kit`: the goal at `Δ' & y`)
  and then the empty binding goes as above (`crel_wk_kit`, and
  `crel_wk_id_kit`). A weakening below others is brought out first when
  the pass shows they commute (labels it can compare).

Without a kit, the relation is left as it is, and the identity as its
variable case (`crel_id`). Every step but two is an equivalence. Past an
empty binding is one by the kit alone: weakening into it is a renaming,
and so is its inverse, contracting the binding into the next one on its
label (`⟦ y as a; y as a \ y as a ⟧`; `crel_wk_skip_iff`). Forgetting an
entry's value, and going under a binder (which forgets the binder's
value in the same way), are not for every judgement: going back needs
strengthening, dropping an entry that the terms do not mention, which is
not a consequence of the kit (a judgement that can derive anything from
an entry at an empty type is a counterexample). But it holds of typing,
subtyping and the like, so for them these steps are equalities too, and
`names` takes them. `names_equiv` is `names` without them: it splits,
peels empty bindings, and closes empty, variable and identity goals.

So going under a binder, weakening, renaming and a singleton
substitution are each `names`, leaving a hypothesis or a term's
judgement: STLC's LAM case is `intros x; names apply (IH x); assumption`
(`names apply` finds the substitution `⟦ x | σ ⟧` the induction
hypothesis is used at, and `names` leaves `σ ∷ Γ ⇒[P] Δ` of the
relation goal under the binder; see [design.md](design.md#the-names-tactic-corehnormv-corenamesv)),
and `substitution1` is `apply (substitution He); names; exact He'`.

So the one step that loses information is forgetting a value. With
contraction among renamings, weakening into an empty binding has an
inverse, and so is an equivalence; weakening into an entry the terms do
not use is the composite of forgetting its value and that equivalence.

Usage environments (`env`, `Core/Usage.v`) carry a linear map as well
as the adjustment, and splitting one over an entry would need the map's
restriction to the entry; they keep their lemmas (`env_under` and the
like, one line with the kit).

**Context expressions.** Before its pass, `names` puts the contexts
and look-ups of the goal in normal form
([above](#constructors-and-their-normal-forms)), so that one values'
substitution is left at each context atom with its adjustment
normalised by the pass; after it, an identity there goes
(`ctx_subst_id`). An equation between contexts equal in general is then
one between the same forms (`reflexivity`; the tests check them with
`same_form`). It looks for contexts where
they are (an argument of a proposition, along its `&`s, under
connectives and quantifiers), not inside terms, which would mean
traversing every term.

**Maps of a substitution's payloads.** A relation goal under a type
binder maps a term substitution's payloads by a type substitution,
`pmap_tsubst w σ` (`pmap`, `Core/GPMap.v`). `names` fuses two such maps,
`pmap_tsubst b (pmap_tsubst a σ)` to `pmap_tsubst (a ⨾ b) σ` (`pmap_fuse`, with
`subst_on_comp`; the proof built from the two functions, not found by
unification), before its pass (as the user wrote it) and after it (as
it pushed a type substitution into a term substitution, also when the
goal had no map before), and normalises the composite. Its pass reads a type substitution inside a term
substitution through the term's own substitution, so `tsubst w (subst σ t)`
is `subst (pmap_tsubst w σ) (tsubst w t)` (`SingleNames`). This needs a syntax
with several sorts, and `names` only looks for maps there.

### System F: term contexts

A term context's values are types, which mention the type variables, so
a type substitution `ρ` maps them: `ctx_subst ρ Γ` (`ctx_subst`,
`Core/Context.v`) is `cmap (subst ρ) Γ`, the keys unchanged, for any
sort with a `Subst` instance. `cmap g Γ` maps the values of any context;
its lemmas are the look-up (`has_cmap`, `has_cmap_inv`, `All_cmap`),
`cmap_empty`, `cmap_cons`, `cmap_id`, `cmap_cmap` and `cmap_ext`, and for
`ctx_subst` the instances `ctx_subst_cons`, `ctx_subst_id` and
`ctx_subst_comp` (`ctx_subst ρ (ctx_subst τ Γ) = ctx_subst (τ ⨾ ρ) Γ`).

`Examples/SystemFTyping.v` has two contexts, `Δ : ctx unit` for type
variables and `Γ : ctx (ty 0)`, and opens a type binder with any name,
weakening `Γ`'s types past it:

    TLAM : (∀ x, Δ & x ~ tt ;; ctx_subst ⟦ \ x as _ ⟧ Γ ⊢ tsubst ⟦ · \ x ⟧ b ~ subst ⟦ · \ x ⟧ B)
           → Δ ;; Γ ⊢ tlam b ~ tyall B

The type substitution lemma is stated with the relation on type
contexts, `wfk Δ A _ := wf Δ A` as the judgement:

    ρ ∷ Δ ⇒[wfk] Δ' → Δ ;; Γ ⊢ t ~ A → Δ' ;; ctx_subst ρ Γ ⊢ tsubst ρ t ~ subst ρ A

The proof is the STLC one: `names` for the relation under the type
binder (with `wfk`'s kit) and for every equation between terms, types,
adjustments and contexts. Its corollaries are weakening
by a type variable, instantiation (`Δ & x ~ tt ;; ctx_subst ⟦ \ x as _ ⟧ Γ ⊢ t ~ B`
and `wf Δ A` give `Δ ;; Γ ⊢ tsubst ⟦ x := A ⟧ t ~ subst ⟦ x := A ⟧ B`, with
`names` splitting the relation goal), one name sufficing for `TLAM`,
and preservation of types by the type β-rule. `wf` is kept along
substitutions by one proof, `wf_along`, at `is_var` and then at `wfk`, as
STLC's typing is.

Term renaming and substitution follow, for the judgement at fixed type
variables (`typesk Δ`). Under a type binder the relation is carried
across the type weakening, the contexts' values and the substitution's
payloads alike (`crel_tsub`, from `crel_cmap`):

    (∀ t A, P Γ' t A → Q (ctx_subst w Γ') (tsubst w t) (subst w A)) →
    σ ∷ Γ ⇒[P] Γ' → pmap_tsubst w σ ∷ ctx_subst w Γ ⇒[Q] ctx_subst w Γ'

its equation (`σ`'s variables mapped are `pmap_tsubst w σ`'s) shown by
`names`. Then weakening by a term variable, the substitution lemma
(type weakening, `tweakening`, as `crel_tsub`'s premise), instantiation
and the β-rule, each case `names; reflexivity` as in STLC.

### A dependent calculus: telescopes

`Core/TeleRel.v` states the relation for telescopes, where a value is
moved too:

    trel P σ Γ Δ   :=   ∀ v A, thas Γ v A → P Δ ((var v) [σ]) (A [σ])

with `thas Γ v A` the look-up (`tval`: the entry's payload, its delayed
weakening applied, as a term of the whole telescope), and the same
lemmas as for unordered contexts: `trel_id`, `trel_weaken`, `trel_under`
(the binder's value substituted, `Γ & x ~ A` to `Δ & y ~ subst σ A`),
`trel_single`, `trel_lift_kit`, `trel_comp`, and the renaming instances (`tis_var`). Their proofs take an
entry apart (`thas_cons_cases`: the new entry, its value weakened past
itself, or an older one weakened past it) and need one adjustment
equation each, which `names` shows.

`Examples/LambdaPi.v` is a λΠ-calculus with `star : star`, its rules
opening binders as STLC does (`tcons Γ x A ⊢ subst ⟦ · \ x ⟧ B ~ star`), and
`APP` substituting the argument into the codomain. Renaming, weakening,
the substitution lemma, instantiation and the β-rule are the STLC proofs
with `trel` (`typing_along` at `tis_var` and at typing, `tstable_along`,
`tkit_of_ren`, `trel_comp`), every
relation goal `names` and every equation `names; reflexivity`. Context well-formedness
(`⊢ Γ`) is not stated: the lemmas do not need it.

`Examples/DTT.v` is the same calculus with a conversion rule and the
metatheory that needs `⊢ Γ`:

- **Conversion.** Parallel reduction on terms of any scope, with binders
  as de Bruijn scopes, not opened. Its substitution lemma relates two
  substitutions pointwise (`ScopedRel.srel`), lifted under a binder by
  `srel_lift`. Then the complete development, confluence, Church–Rosser
  and Π-injectivity.
- **Typing** on telescopes, as in `LambdaPi.v`, plus `CONV`. Renaming,
  weakening, substitution and instantiation are `LambdaPi.v`'s proofs,
  plus one line for `CONV`.
- **`⊢ Γ`** is `TeleRel.twf J Γ`, with `J Γ A := Γ ⊢ A ~ star`. It is
  inductive over `tempty`, `tcons` and `tskip`, so it needs neither
  injectivity of `tcons` nor a prefix operation. `twf_thas` gives every
  value of a well-formed telescope as well formed in the whole
  telescope, for any `J` stable along renamings (`tren_stable`; a kit's
  judgement at a closed type is, `tren_stable_kit`).
- **Rules do not ask `⊢ Γ`; theorems take it.** `validity` (a term's
  type is a type) and `subject_reduction` (along parallel reduction)
  take `wf Γ`. Context conversion is the substitution lemma at the
  identity.

What the example needed from the library, and where it fell short:

1. **Lifts were shown as an entry over a weakening**, the bound
   variable `·⁰` entered over `σ ⨾ ⟦ \ · as _ ⟧`, so a hypothesis with
   `subst (lift σ) B` and a goal `names` had rewritten did not match.
   Fixed: `names` now shows `⟦ · | σ ⟧` ([docs/names.md](names.md)).
2. **`⊢ Γ`**: `twf` and `twf_thas`, added to `TeleRel.v`.
3. **Relations between two substitutions at scope `N`**: `ScopedRel.v`
   (`srel`, `srel_lift`, `srel_single`, and `tv_S_cases`, a variable of
   scope `S N` is the bound one or an old one weakened).
4. **`names` does not rewrite terms of an abstract `Subst` instance**, only
   of a syntax it can read (and adjustments). `ScopedRel.v`'s generic
   proofs use the laws by hand.
5. `subst σ star` still needs `cbn` before `names`, as everywhere.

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
  type is known (`subst σ A` uses `σ` on the entries outside `v`, which are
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
  it). These need the prefix: `twf` (`TeleRel.v`), an inductive over the
  telescope's constructors, is the ordered fold for `⊢ Γ`.
- **Non-local properties** (the number of entries, "no gaps"): ordinary
  folds, which the structure provides but which are not relations.
- **Environments of semantic values** (an interpreter, normalisation by
  evaluation, Wood and Atkey's denotational semantics) are not contexts
  and are not handled here. They are better handled as adjustments to
  closed terms (of a syntax of values), possibly later. Relations between two substitutions
  (binary logical relations) are `All Γ (fun v A => R A ((var v) [σ₁])
  ((var v) [σ₂]))`, two adjustments, and are covered.

## Renamings

`Core/Renaming.v`, which re-exports `Core/RenamingBase.v`: the
definitions `names` itself uses (`noterm`, `renaming`, `rn_var`,
`to_adj`, `rename`, `rename_var`), loaded before `Names`.
`renaming N M` is the type of renamings from `N`
bound variables to `M`. It is `adj noterm N M`, an abbreviation: the
adjustments over the family with no terms (`noterm K` is `Empty_set`),
whose every entry is therefore a variable. A renaming is written with the
context forms, as any adjustment is:

| renaming | form |
|---|---|
| identity | `⟦⟧` (`identity`) |
| weakening | `⟦ \ x as _ ⟧`, `⟦ \ · as _ ⟧` |
| opening, closing | `⟦ · \ x ⟧`, `⟦ x \ · ⟧` |
| renaming a name | `⟦ x \ y ⟧` |
| contraction | `⟦ x as a; y as a \ y as a ⟧` |
| under a binder | `⟦ · \| r ⟧`, `⟦ x \| r ⟧` |
| composition | `s ⨾ r` (`s` first) |

A substitution is not one: it has terms. Two variables may go to the
same one: contraction is a renaming, and `⟦ x as a; x as a \ x as a ⟧`
is the inverse of weakening by `x`. What follows `as` is a slot, so a
contraction is onto a variable written out: onto `y ^ n` with `n`
symbolic, an opaque `w` or `rn_var r w` there is no form, and
`⟦ x := tvar w ⟧` stays a substitution. Two renamings are equal when
they are equal as adjustments, and `names` decides that as for any
adjustments. Every variable goes to a variable, `rn_var r v`
(`apply_var_to_adj`).

- `to_adj r : adj T N M` is the renaming as an adjustment of any family:
  `pmap noterm_elim r`, by name only (an abbreviation), as there are no
  payloads to map.
- `rename r t` is `subst (to_adj r) t`, by the family's `Subst`
  instance, and `rename_on r t` is `subst_on (to_adj r) t`, by a
  `SubstOn` instance (types renamed in terms, say); both are
  abbreviations. A variable goes to `tv (rn_var r v)` (`rename_var`).
  `names` reads `tv (rn_var r v)` as `rename r (tv v)` (`tv_rn_var`),
  so `tv (rn_var ⟦ \ x as _ ⟧ v)`, which `has_cons_cases` gives, as
  `subst ⟦ \ x as _ ⟧ (tv v)`, and shows what it leaves of these the
  other way: a substitution by a renaming on a variable `v` not written
  out is the variable, `tv (rn_var r v)`, a weakening
  `tv (rn_var ⟦ \ x as _ ⟧ v)` or `tv (rn_var ⟦ \ · as _ ⟧ v)`, nested
  for a composite (`rename (⟦ \ x as _ ⟧ ⨾ r) (tv v)` is
  `tv (rn_var r (rn_var ⟦ \ x as _ ⟧ v))`), so a constructor for
  variables applies after `names` ([names.md, step 6](names.md#the-steps)).
  The variable past a new `x` (its index up by one if it is an `x`) is
  `rn_var ⟦ \ x as _ ⟧ v` itself: the library has no separate shift
  function (`rn_var_weaken_raw` says what it is).
- `r ∷ Γ ⇒ Δ`, for `r : renaming 0 0`, says that `r` sends each entry
  of `Γ` to an entry of `Δ` with the same value (`crel_renaming_iff`).
  It is `vrel r Γ Δ` (`Core/Context.v`), read off `apply_var`
  with no family of terms, and it is what a kit's `kit_ren` asks for.
  `names` reduces it as a relation goal of its own kind, which needs no
  kit: it splits it, peels weakenings and binders, and makes each
  entry's look-up (`vhas Δ (apply_var σ x⁰) A`, the variable by
  `names`'s evaluation of `apply_var`, then `has`).

`names` reads a renaming as the adjustment it is, and `to_adj r` as `r`
mapped: the normaliser reads `pmap h a` by reading `a` on its own and
mapping its atoms and terms (`Names.reify_pmap`). A mapped atom stands
for the same atom wherever it occurs (`to_adj r` in a payload and in a
node's adjustment), so `rename r (subst ⟦ · := u ⟧ t)` and
`subst ⟦ · := (rename r u) ⟧ (rename ⟦ · | r ⟧ t)` are one normal
form. Nothing is rewritten first: a renaming costs what the same
adjustment written at the family does (benchmark RN against RA, the
same chain of `n` renamings: 1.35 + 1.33 s against 1.30 + 1.20 s at
n = 240). A map of forms outside a node is an adjustment expression as
the forms are, so an equation between bare adjustments with `to_adj`,
`to_adj ⟦ · | r ⟧ = ⟦ · | to_adj r ⟧`, is decided as any other
(`RenamingTests`).

What `names` leaves, it shows with `rename` where it can: a
substitution whose adjustment is forms with no terms over atoms
`to_adj r` is shown as `rename R t` (on a variable, as the variable
above), `R` being the adjustment with
`to_adj` taken off its atoms. So `rename r (tlam b)` is
`tlam (rename ⟦ · | r ⟧ b)` after `cbn; names`, and a hypothesis
`∀ r, P (rename r b)` applies to it as it is. The step proves the
adjustment equal to `to_adj R` by the normaliser on that equation
alone (once for each adjustment, whatever the nodes on it), and looks first,
by the matcher, for `noterm_elim` in the goal, so that a goal with no
renaming pays for one look. `Tests/RenamingTests.v` has the examples,
with the λ-calculus and System F, and `tests/renaming/` tests
completeness at random: expressions over atoms that agree under 60
random concrete renamings at every variable tested are given to
`names` (about 800 goals over three seeds, all proved).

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

### Induction on closed terms

A judgement on closed terms is proved by induction on them with the
binders opened as the rules open them, with every name. The body opened
is not a subterm (where de Bruijn's body is), so structural induction on
the terms does not give it. As in `examples/Lambda.v`'s CPS example, the
user defines which closed terms are "closed" inductively, the binder's
case quantified over every name with the body opened, and `closed_all`
(`Core/ClosedAll.v`) proves that every closed term is one, as `lawful`
proves a syntax's laws. Three steps:

    Inductive ty_closed : ty 0 -> Prop :=
    | tc_var v : ty_closed (tyvar v) | tc_top : ty_closed top
    | tc_arr A B : ty_closed A -> ty_closed B -> ty_closed (arr A B)
    | tc_all A B : ty_closed A -> (forall x, ty_closed (subst ⟦ · \ x ⟧ B)) -> ty_closed (all A B).

    Lemma ty_closed_all A : ty_closed A.
    Proof. closed_all. Qed.

    Lemma sub_refl Δ A : Δ ⊢ A <: A.
    Proof. revert Δ; induction (ty_closed_all A); intros Δ; constructor; auto. Qed.

`induction (ty_closed_all A) as [v| |A B HA IHA HB IHB|A B HA IHA HB IHB]`
replaces `A` by each constructor's term; the binder's case has
`HB : forall x, ty_closed (subst ⟦ · \ x ⟧ B)` and
`IHB : forall x, P (subst ⟦ · \ x ⟧ B)`. Hypotheses that mention `A` are
reverted first, as with any induction on a term.

The predicate has one constructor for each of the family's, in any
order, at the scopes it gives (`0` as a rule; `tm 1` works too), each
concluding the predicate of a constructor with the predicate of the
parts as premises, a body opened under `forall x`
(`subst ⟦ · \ x ⟧ b`, `tsubst ⟦ · \ x ⟧ b` for a type binder in a term,
`subst ⟦ ·; · \ x; x ⟧ b` or `subst ⟦ ·; · \ x; y ⟧ b` for two variables
bound at once). It may be in `Prop`, or in `Set` or `Type`, so that a
function is defined by recursion on it, as `cps'` is on `Vclosed`
(`Tests/ClosedAllTests.v`, `apps'`). The proof does not compute: it
transports along equations `names` proves (with `Defined`, evaluating
`apps'` on a closed term does not finish), so `f t := f' (X_all t)`'s
equations (`apps (tapp t u) = S (apps t + apps u)`) are lemmas, each
`f'` at a proof built from the parts, given that `f'` does not depend
on the proof (`apps'_irr`: `apps' p = apps' q` for `p : X t`,
`q : X t'`, `t = t'`, by induction on `p` and cases on `q`; a body is
compared at the name `f'` opens it with, so no extensionality).

The tactic reads the family's scopes off its type: each is its own
sort's (the family's `Subst` instance) or another sort's (a `SubstOn`
instance), so the family may have several sorts (System F's terms, with
type and term variables; `Regions.v`'s, with three) or be no sort's own
(CBPV's computations). It proves, by induction at any scopes, that the
predicate holds of every renaming of a term to the statement's scopes
(`I (rename s (tsubst (to_adj r) t))` for `t : tm N K`). At each
constructor the renamings are pushed in, a constructor of the predicate
applies (found by the shape of its conclusion), and each premise is the
induction hypothesis: a part as it is (`I (rename r A)`), an opened
body at the renamings `names` shows (an opened body of a renamed body
is a renaming of the body, `rename ⟦ · | G \ x | G[r] ⟧ b`). The
statement's terms are the identity's renamings of themselves.

Pushing a renaming through a constructor is computation, not a `names`
step: `cbn` on the renamed term alone (never on the goal, so the
predicate and its parameters are left alone), whose result `names` reads
as the parts renamed. It cannot be done by conversion to forms the
tactic writes: under a binder the Kleisli function goes under with
`up 0 (asub a)`, which is equal to `asub ⟦ · | a ⟧` but not convertible
with it, and a variable's image is not convertible with
`tyvar (rn_var r v)`. A variable is left to `names`, which shows it as `tyvar (rn_var r v)`,
with no `cbn`. `names` rewrites `Prop` goals only, so in `Set` or `Type`
the goal is moved along an equation `names` proves (`ClosedAll.names_goal`),
which costs a second `names` on opened bodies. Not covered: mutual
families with one predicate each (CBPV's values and computations
together).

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
`u & x ~ q`, the pointwise `≤`, and the image of a vector along a
renaming, which adds the usages of variables sent to the same place.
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

The first four are the fields of `lin`; the fifth, a greatest related
vector, is a property of a map (`lgreatest Ψ`), which every map the
library builds has (`lgreatest_lid`, `_lunder`, `_lsingle`, `_lwk`,
`_lcomp`, `_limg`). It is what gives a rule's premises one usage each
in the result (`psem_lin`, below) and an environment at usage `0`
(`Examples/QTT.v`).

The library's maps, each a relation stated by taking vectors apart, so
proofs of relatedness are built and taken apart by those statements:

| map | `Ψ u w` | theirs |
|---|---|---|
| `lid` | `w ≤ u` | `I` |
| `lren r` (`r` a renaming, `UsageRen.v`) | `w ≤ uimg (rn_var r) u`, the image of `u` along `r` | `I_{f×id}`, Lemma 6.5 |
| `limg f` (`f : var 0 → var 0`) | `w ≤ uimg f u` | |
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
| under: `σ ; Ψ : Γ ⇒[P] Δ → ⟦ x \| R \ y \| R[σ] ⟧ ; lunder x y Ψ : Γ & x ~ A ⇒[P] Δ & y ~ subst σ A` | `vr` for `y`, `wk` for the rest (Lemma 6.11) |
| weaken: `σ ; Ψ : Γ ⇒[P] Δ → σ ⨾ ⟦ \ y ⟧ ; Ψ ⨾ lren ⟦ \ y ⟧ : Γ ⇒[P] Δ & y ~ B` | `wk` |
| singleton: `Γ ; p ⊢ e ~ A → ⟦ x := e ⟧ ; lsingle x p : Γ & x ~ A ⇒[⊢] Γ` | `vr`, `psh` |
| split, scale, zero | the linear-map laws |
| composition | the substitution lemma itself |

and a user's substitution lemma is the traversal written out for their
syntax: VAR looks up (`u ≤ δ v`), a multiplicative rule splits `u ≤ u₁ + u₂`
into `w ≤ w₀ + w₁` by the third law and recurses with the same `σ ; Ψ`
relocated, boxes scale, units use the zero law, binders go under.

**Rule descriptions.** Rules are ordinary constructors. Their usages
can be stated in the 2022 paper's description language (`Premises`),
for usages only: `premises` is `pv i` (the `i`th premise), `ptop`
(`⊤`), `punit` (`I∗`, `u ≤ 0`), `pand p q` (`×̇`, shared), `pstar p q`
(`∗`, `u ≤ u₁ + u₂`) and `pscale r p` (`r ·`, `u ≤ r · u₁`), and
`psem p a u` says how the conclusion's usage `u` is made of the
premises' `a` (a list, the `i`th at `nth i a uzero`). An application
is `psem (pstar (pv 0) (pscale r (pv 1))) [u₁; u₂] u`, with its premises
at `u₁` and `u₂` as usual. Then the usage part of every case of the
traversal is one lemma, `psem_lin`: along `Ψ` with the fifth law, if
`psem p a u` and `Ψ u w`, there are `b` with `Ψ aᵢ bᵢ` for each premise
and `psem p b w` (each `bᵢ` the greatest related to `aᵢ`, so that a
premise met on several paths has one usage). Subusaging is
`psem_sub`. Describing whole premises (subterms, binders) would let the
library derive the traversal, but needs a generic syntax the library
does not have; and a description holding the premises themselves
(`psem` applied to the judgement being defined) is accepted by Rocq as
a nested inductive whose induction principle has no hypotheses for
them, so the premises stay outside.

**`names`** (its pass in `Core/UsageNorm.v`) normalises vector
expressions to sums of monomials and entries,

    c₁ · ↑κ₁ (τ₁ a₁) + … + cₙ · ↑κₙ (τₙ aₙ) + c · δ x^i + …

where each `aⱼ` is an atom (a vector variable, or `δ v` at a variable
atom), `τ` is a run of tails `utail`, `↑κ` a run of `ucons … 0` (shifts),
and each coefficient is a polynomial over the scalar atoms and heads
`uhead y (τ a)` (non-commutative products, commutative sums). One
reflective lemma from the semiring laws, no setoids. It takes the
library's linear maps apart (`lunder x y Ψ` to `Ψ` on the tails and `≤` on
the heads, `lsingle` and `lwk` to their inequalities, `lid` to `≤`, `limg f`,
hence `lren r`, to `≤ uimg f u`, the image an atom),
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
polynomial) or, its scalars all closed, holds by the semiring's
decision procedures, and never leaves the conditions as goals: under hypotheses
about the atoms (`u ≤ w ⊢ utail x u ≤ utail x w`) the goal can hold
where the conditions do not.

**Building derivations.** For concrete terms the split premises are
existentials. The 2022 paper's elaborator becomes, later and optional,
a tactic that picks `u₁, u₂` from per-semiring inverse tables (all
`p + q` above `r`, and so on) with backtracking; for `{0, 1, ω}` only
variables used `1` split two ways.

`Examples/Graded.v` does it without search: each rule is restated with
its conclusion at the greatest usage the premises allow (`gPAIR` at
`u₁ + u₂`, `gLAM x` at `utail x w` with `r ≤ uhead x w`, `gWITH` at `u₁`
with `u₁ ≤ u₂`, and so on), so the derivation is built syntax-directed,
with the usages left as evars filled by the subterms, and one
`subusage` at the root leaves a single vector inequation, which `names`
decides. A binder needs one name only (`open_any`: the others are
renamings of it). Over `{0, 1, ω}` the usual examples (swap,
duplication through `!ω`, `twice`, `&` sharing, sums, an open term) are
typed with no splits given, by the rules applied as the term says, `cbn`
on the opened bodies and `names` for the rest, with no tactic of the
example's own; on `λx.(x, x)` `names` stops at `1 ≤ 1 + 1`, the reason
the term is not linear.

### What is done

`Core/Usage.v` has the class and its laws (`PoSemiring`,
`PoSemiringLaws`), the instances `{0, 1, ω}` (`lin3`), `nat` with `=` and
the one-element semiring; vectors (`use`, `uzero`, `uadd`, `uscale`,
`udelta`, `ucons`, taken apart by `uhead` and `utail`) with their
pointwise order and identities; relational linear maps (`lin`) with
`lid`, `lunder`, `lsingle`, `lwk y` (weakening by `y` used `0`) and
composition `lcomp`; the fifth law as a property (`lgreatest`) with its
proofs for each map; the image of a vector along a map of variables
(`uimg f u`, the sum of `uᵥ · δ (f v)` over `u`'s support: linear,
monotone, `uimg_comp`, `uimg_ucons`, `uimg_id`) and its linear map
`limg f`; rule descriptions (`premises`, `psem`, `psem_sub`,
`psem_lin`); environments (`env`) and kits (`kit`), the renaming
kit (`uis_var`), and `env_id`, `env_under`, `env_weaken` (with
`lcomp Ψ (lwk y)`) and `env_single`. `Core/UsageRen.v` has a renaming's
map, `lren r := limg (rn_var r)`, with weakening (`lrel_weaken`: the new
variable `0`), contraction (`lrel_contract`:
`⟦ x as a; x as a \ x as a ⟧` adds `x¹`'s usage to `x⁰`'s) and
`env_ren` (`r ∷ Γ ⇒ Δ` gives an environment `to_adj r ; lren r` for
any kit). It is a file of its own so that
`Usage.v` does not load `Renaming.v`.

Differences from the proposal above:

- **Renamings' environments** may carry any linear map: the lemmas build
  `lid`, `lunder` and `lcomp … (lwk y)` for weakening and renaming under
  binders, and `lren r` (`env_ren`) is needed only where usages meet,
  for contraction (`Linear.contraction`).
- **The fifth law** is not a field of `lin` (that would change `lin`):
  lemmas that need it take `lgreatest Ψ`.
- **`names` on vectors is in `Core/UsageNorm.v`**, a pass `names` runs
  last on each goal it leaves (`Core/NamesTac.v`, after `Renaming.v`'s
  display); it looks at the goal's head and arguments first, so a goal
  without usage vectors costs one look. The example's linear-map goals
  after `env_under` and `env_single` are `names` (`Tests/UsageTests.v`
  has more).

`Examples/Linear.v` is the linear λ-calculus over any `R` (`LFn r A B`,
the argument used `r`, `APP` with `u ≤ u₁ + r · u₂`). Its traversal is
proved once for any judgement with a kit (`traverse`), and gives
renaming (`uis_var`) and the substitution lemma (`types`, its kit from
subusaging, the variable rule and weakening); then instantiation
(`u + r · p`) and the β-rule. Over the one-element semiring it is STLC:
`linear_iff_stlc` relates its typing to `Examples/STLC.v`'s through the
types' erasure.

`Examples/Graded.v` is the larger calculus of Wood and Atkey: `⊗` and
`1` (split), `&` (shared), `⊕`, `!r` (scaled) and `LFn r`, over any `R`;
the tensor eliminator binds two variables, opened with one name as
`Γ & x ~ A & x ~ B`. The traversal is the same `traverse` as in
`Linear.v`, then subusaging, renaming, weakening, substitution,
instantiation of one or two variables, and subject reduction for every
β-rule and evaluation context. Every usage goal there (the two-binder
`lunder`, the instantiations, the β-rules) is one `names`. What it found:

- **Display**: an opening `⟦ · \ x ⟧` showed as a weakening followed by
  its entries; now as written (`names.md`, *Lifts and renamings*).
- **Closed scalars**: `names` treated `L1` and `Lw` as atoms, leaving
  `rle L1 (radd rone rzero)` and vector conditions over them open. With
  the semiring's `rle_dec`/`req_dec` it now decides conditions with
  closed scalars by computing (`sc_decide`, `shown_decide`), and closes
  the vector goal when they all hold. A false goal is left as it is.
- **Splits**: the greatest-usage rules above.
- **Look-ups whose type is an evar** (`Γ ∋ x ~ ?A`): `names` made the
  look-up but closed the `B = ?A` it left only when the two sides were
  the same term. The entry found is the only answer, so the evar is now
  filled from it (`CtxNorm.has_goal`, and `TeleNorm` for telescopes).

**Dependent types.** `Examples/QTT.v` is quantitative type theory
(Atkey 2018) in small: a λΠ-calculus over `{0, 1, ω}` whose function
type `pi r A B` records how its argument is used, with two judgements
on the same telescopes. `types0 Γ t A` is typing at usage `0`, the
dependent calculus of `LambdaPi.v` (every variable available);
`types Γ u t A` is typing at usages `u`, whose types are checked by
`types0` (a λ's domain), and whose application rule states its usages
as a rule description. `erase` takes the second to the first. The
traversal is proved once for any judgement with a kit, over
environments on telescopes with usages (`tenv`, `Usage.env` on a
telescope: the look-up at every related pair, the value substituted
too), and gives renaming, weakening, the substitution lemma,
instantiation and the β-rule. In it the application's usages go
through `psem_lin`, and a binder's type, checked at `0`, is substituted
along the environment taken at usage `0` (`tenv_erase`: each variable's
substitute at the greatest usage related to its basis vector, which
the fifth law gives, its usage then forgotten). The polymorphic
identity `λ (A :0 ★). λ (x :1 A). x` is typed with `A` used `0` though
`x`'s type mentions it; at `A :1` `names` leaves `1 ≤ 0`. `tenv` and its
lemmas (`tenv_under`, `tenv_single`, `tenv_erase`) live in the example;
in the library they would be `TeleRel.trel` with usages. Left out: a
conversion rule (`DTT.v` has one), and QTT's rule for an argument used
`0`, checked at usage `0`: here every argument is typed at usages
(scaled by `r`, so by `0` its usages vanish), and types have no rule at
usages, so a type cannot be passed (`poly_id ★`). With that rule, the
β-rule needs instantiating a variable used `0` by a term typed only at
`0`, which the environments above do not give: their look-up is at
every usage related to the variable's basis vector, not at the usage
the body gives it.

## POPLmark

Parts 1A, 1B, 2A and 2B of the POPLmark challenge: System F<: with
records and patterns, `Examples/FSub.v` (syntax, 157 lines),
`Examples/FSubSub.v` (subtyping, transitivity and narrowing, 393 lines)
and `Examples/FSubTyping.v` (typing, progress and preservation, 454
lines). They take 1.3 s, 1.5 s and 3.1 s to check.

The contexts:

- type variables with their bounds in a telescope (`tele (T := ty)`,
  `thas`), as in POPLmark, since a bound mentions the variables before
  it;
- term variables in an unordered context `ctx (ty 0)`, as in
  `SystemFTyping.v`; going under a type binder weakens its types,
  `ctx_subst ⟦ \ x as _ ⟧ Γ`.

The metatheory is relations on contexts throughout:

| Lemma | Relation |
|---|---|
| Subtyping is kept along a substitution | any `P` with a kit, whose images are below what the entry's bound is below (`sub_along`) |
| Renaming of type variables | `tis_var` |
| Narrowing | `nrel`: a variable with its bound, or a variable whose bound is below the entry's (one transitivity goes through) |
| Substituting types | `subk`: an entry goes to a type below its bound |
| Renaming and substituting terms | `is_var`, `typesk Δ`, carried under a type binder by `crel_tsub` |

Narrowing in the middle of a telescope is narrowing along a relation
whose entries are all variables, one of them with a smaller bound, so
it goes under binders as the others do. Transitivity and narrowing are
proved together by induction on the middle type, as in Autosubst's
ssreflect solution (its plain one inducts on the size instead): the property carried is transitivity through every renaming
of the type (`trans_ren`), since a quantifier's body is opened with a
name (a renaming) and narrowing weakens the narrowed bound (another).
The induction gives transitivity through a type's parts (`parts_ok`):
an arrow's and a quantifier's components, and a record's fields along
its chain. Transitivity through the type itself is then by induction on
the derivation into it (`trans_parts`); going down a record the middle
type becomes `rdrop l R`, whose parts are `R`'s, and the fields reached
by `rlook` are parts too. So there are no sizes and no arithmetic.
Autosubst's solutions cover 1A and 2A, without records or patterns, in
about 400 (ssreflect) and 500 (plain) lines, with de Bruijn indices and
contexts as lists. `Examples/FSubPure.v` proves exactly those parts, with
the ssreflect solution's rules (reflexivity at type variables, no
well-formedness, its evaluation), in one file of 389 lines that checks in
4 s. Counting lines of code (no comments or blank lines) and tokens:

| | ours | Autosubst ssreflect | Autosubst plain |
|---|---|---|---|
| Lines of code | 304 | 346 (331 + 15 in `Context.v`) | 660 (443 + 217 in `Context.v`, `Size.v`, `Decidable.v`) |
| Tokens | 6543 | 5233 | 7121 |

By part, ours against the ssreflect solution, in lines (tokens): the
syntax and its substitutions 62 (895) against 24 (242), as the Kleisli
functions are written out where Autosubst derives them; subtyping
113 (2357) against 102 (1615); typing's renaming and substitution
lemmas 74 (1941) against 123 (1876); inversion, progress and
preservation 55 (1350) against 82 (1289). Our lines are longer: fewer of
them, more tokens. The subtyping part defines closed types
(`ty_closed`: a quantifier's body opened with every name, as
`examples/Lambda.v`'s CPS example does for terms), which every type is
by `closed_all` ([Induction on closed terms](#induction-on-closed-terms)), and
pays for the kit of the narrowing relation. With it reflexivity is one line and every induction is on
closed types; the typing
part gains from one proof per judgement along a relation, where
Autosubst proves renaming, type substitution, term substitution and
two narrowings separately. Instantiating a type
variable in typing is the substitution lemma at `⟦ x := C ⟧` with
`subk`. So nothing substitutes into the middle of a telescope
([decision 9](#decisions)).

`names` proves every equation between terms, types, adjustments and
contexts that the proofs need, and every relation goal under a binder:
42 calls, each followed by `reflexivity` where it leaves `X = X`. What it
does not do: the equations of the records' own functions (`rlook`,
`rdrop`, `mk_rcd`) under substitution are lemmas by induction, and a
substitution is pushed through a constructor by `cbn`, as in the other
examples.

Differences from POPLmark's presentation, each said where it is made:

1. No well-formedness premises. Reflexivity is a rule for every type,
   `SA_Refl`, since without well-formedness there are types at which
   the lemma would fail (a chain of fields ending in a type variable).
2. Record types are chains of fields ending in `trnil`; the first field
   of a label is the one there is, in types (`rlook`) and records
   (`field`), so no rule needs labels distinct except the record
   pattern's (matching takes fields by label). `S <: {l : U, R}` when
   `S` has a field `l` below `U` and `S` is below `R` without its fields
   `l` (`rdrop`): width, depth and permutation in one rule.
3. Patterns are linear: `plet t k` matches `t` against `k`, which reads
   a stack of values, `pvar A k'` binding the top and `prcd ls k'`
   replacing a record on top by its fields `ls`. A pattern's binders
   are ordinary binders, one at a time, so binding a pattern is no
   different from binding a λ. Matching (`pm`) substitutes each value as
   it is bound, so progress for a `plet` (`pm_exists`) goes by
   induction on the pattern's typing under any substitution of its
   free names: a bound variable is opened with a name, and the
   substitution puts the value for it.

## Scaling

Goal families for the normalisers on contexts, run by
`tests/bench/names/run.sh FAMILY N…` (generated by `gen.py`); tactic
time + `Qed`, `OCAMLRUNPARAM='s=64M'`.

| family | goal | n = 10 | 30 | 60 / 100 |
|---|---|---|---|---|
| CX | an unordered context of n entries in descending label order, sorted | 0.03 + 0.01 s | 0.16 + 0.01 s | 100: 0.18 + 0.05 s |
| CL | a look-up past n entries of an unordered context | 0.03 + 0.00 s | 0.09 + 0.02 s | 100: 0.19 + 0.02 s |
| TL | a look-up past n entries of a telescope | 0.08 + 0.03 s | 0.21 + 0.05 s | 100: 0.32 + 0.22 s |
| RW | a relation goal, `σ` weakened past n entries | 0.02 + 0.01 s | 0.05 + 0.03 s | 100: 0.07 + 0.02 s |
| UX | usage vectors of n entries, descending = ascending | 0.12 + 0.00 s | 0.04 + 0.01 s | 100: 0.17 + 0.03 s |
| US | one atom shifted along each of n labels, summed in two orders | 0.03 + 0.01 s | 0.08 + 0.02 s | 100: 0.24 + 0.03 s |
| UT | one atom's tail along each of n labels, summed in two orders | 0.16 + 0.00 s | 0.04 + 0.01 s | 100: 0.14 + 0.02 s |
| RN | a term renamed along a composition of n renamings | 0.23 + 0.03 s | 0.44 + 0.13 s | 100: 1.6 + 0.51 s |
| RB | a relation goal, `σ` under n binders | 0.01 + 0.01 s | 0.02 + 0.03 s | 100: 0.02 + 0.03 s |

(Times under about 0.2 s are mostly start-up and noise.)  Six of these
were found wrong by the families and fixed:

- TL was exponential at `Qed` (0.16, 0.58, 3.5, 21 s for n = 4 to 7):
  the look-up's proof was cast to `tval Γ x i = …`, against which the
  kernel unfolds the telescope before the lemma's denotation, and each
  `tcons` mentions the telescope inside it more than once. The proof is
  now cast to the lemma's own form, `tvat Γ (fvar x i)`, and moved to
  `tval` by `tvat_fvar`.
- UX was about cubic in the tactic (10.3 s at n = 60): the normaliser
  closed goals by `refine`, whose type check unifies the denotation of
  the normal form with the goal's vectors. It now closes them with no
  check, as the adjustment normaliser does. That left the computation
  itself cubic (7.4 + 7.1 s at n = 160): the coefficient conditions
  were taken for every atom, label and number of shifts up to the
  largest, each counting the label in each monomial. Now the sorts
  are merge sorts and grouping reads runs of a sorted list; a chain of
  `ucons` is applied in one step (`nconsl`); the canonical form's tails
  are sorted multiset unions and differences; and the conditions are
  each coefficient tagged by its key and grouped, their exactness
  proved again (`conds_suff`, `conds_nec`). UX is n log n: 0.19 + 0.06 s
  at n = 160, 0.74 + 0.19 s at 640, 2.2 + 0.9 s at 2560.
- US (an atom shifted along each of n labels, summed in two orders)
  was quadratic: n monomials of one atom shifted along n labels give n²
  conditions, each label's count-0 sum lacking the others (0.31 +
  0.22 s at n = 80, 1.1 + 1.0 s at 160, 4.7 + 4.3 s at 320). The
  count-0 conditions are not needed when the others hold
  syntactically: the coefficients are formal sums, so a label's count-0
  sum is the atom's total less the sums at counts ≥ 1, and both sides
  cancel the same. `vconds` first compares the totals and the
  conditions at counts ≥ 1, each monomial put only at the labels it is
  shifted along (`fast_ok`, sorted pairs of a key and a word), and
  writes the conditions out only when that fails; `fast_holds` proves
  every condition from it by cancelling permutations. US is n log n:
  0.12 + 0.02 s at n = 80, 0.52 + 0.09 s at 320, 1.8 + 0.49 s at 1280;
  UX is unchanged.
- UT (an atom's tail along each of n labels, summed in two orders) was
  quadratic: the canonical forms give each monomial of an atom all of
  the atom's tails (`canon`, which makes the atoms independent of their
  heads), n monomials with n tails each (1.2 + 1.2 s at n = 80, 5.2 +
  5.0 s at 160, 23 + 22 s at 320). When the two sides agree with each
  atom and its tails (sorted) taken as an atom of its own, no tails need
  relating, and `vconds` tries that first: `tfast_ok` is `fast_ok` with
  each key paired with the monomial's tails, and `tfast_sound` proves it
  enough by relabelling each atom and its tails as a fresh atom, for
  which the forms are canonical (in the proof only; nothing is
  relabelled when the check runs). UT is n log n: 0.11 + 0.02 s at
  n = 80, 0.49 + 0.08 s at 320, 2.1 + 0.48 s at 1280; US and UX are
  unchanged (1.9–2.0 + 0.5–0.6 s at US 1280, 0.8 + 0.2 s at UX 640, before
  and after). Superlinear still: a goal that holds only by relating an
  atom's tails to one another (`u` against `ucons (utail x u) x (uhead
  x u)`) goes to the canonical forms, and so does a vector shown in
  normal form inside another proposition (`vshow`).
- RN was quadratic, 12.8 + 1.0 s at n = 60: each equation of a renaming
  was a rewrite of the whole goal. A pass that normalised each closed
  application in one walk made it linear (0.85 + 0.23 s at n = 60,
  3.7 + 1.6 s at n = 240). Now a renaming is an adjustment and `to_adj`
  a map the normaliser reads, so there is no pass: 1.35 + 1.33 s at
  n = 240, as RA (the same chain written at the family).

- RB was quadratic with a large constant (0.87 + 0.11 s at n = 10, 16.3
  + 3.2 s at n = 60): the relation was split one entry at a time, each
  split leaving a goal for the rest whose adjustment, `⟦ \ x as _ ⟧ ⨾ σ`,
  was normalised afresh, and each entry's goal computed the substituted
  variable through the whole of `σ`. Now a lifted `σ` against two
  extended contexts is taken in one step (`crel_lift_kit`,
  `trel_lift_kit`), the extension of a substitution in a category with
  families ([relations](#relations-as-substitutions)). The steps under
  all the binders are made as one term from the goal's own parts, with
  no unification, and the contexts and adjustments each step names are
  shared by `let`s. The tactic was linear, but `Qed` was not (1.0 s at
  480, 3.5 s at 960): the kernel types a `let` by putting its value in
  the type of its body, which grows by a level at each `let`. Now the
  steps are data, a list (`Core/Chain.v`), and one lemma,
  `chain_sound`, gives the relation at the adjustment and contexts the
  list computes, each step's form read off its lemma's statement. The
  proof is linear as a tree as well as a graph (the first version
  repeated, in each step, the type of the conditions below it, and the
  proof's hash-consing at `Qed`, which does not keep sharing, was
  quadratic), and the kernel unfolds the list's functions against the
  goal one step at a time: 0.09 + 0.15 s at n = 480, 0.16 + 0.36 s at
  960. A binder whose equation mentions the adjustment (a telescope's
  `B = subst σ A`) keeps the `let`s.
- RW was quadratic (5.7 + 6.2 s at n = 480): the weakenings were matched
  against a hypothesis by an equation of adjustments, and each was then
  a step checked by unification. Now weakenings against the target's
  entries are steps of the same chain as binders (`crel_wk_kit`), built
  as one term: 0.45 + 0.69 s at n = 480, and with the chain as data
  (above) 0.37 + 0.19 s. The renaming pass
  (`Renaming.rn_show`) looks through the whole goal for
  renamings; it runs after these steps, on what they leave.

## Plan

1. `Core/VMap.v`: the unordered structure, canonicity, extensionality,
   look-up, extension, maps; unordered contexts and usage vectors on it.
   `Core/Tele.v`: telescopes, entries as payloads, delayed weakenings by
   count snapshots, look-up, extension. *Done.*
2. `All` (unordered, at `Prop`) as the primitive; the relation, `⊆` and
   their lemmas from it (`Core/Context.v`, rewritten); `names` on
   relation goals; STLC on the new contexts. *Done.*
3. `names`: normal forms of context expressions and look-ups, with
   exchange, `names in H`, and completeness. *Done*
   ([normal forms](#constructors-and-their-normal-forms)). Transport
   of a context is not in the library.
4. System F typing (`ctx_subst ρ` on term contexts), and a small dependent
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
6. Relation goals with kits: `names` moving a relation under a binder
   and the like, with completeness with respect to the initial model.
   *Done* for unordered contexts and telescopes
   ([reducing relation goals](#the-relation)); usage environments keep
   their lemmas.
7. A renaming type (identity, weakening, opening, closing, `x \ y`,
   contraction, lift, composition), with its own support in `names`,
   conversion to an adjustment, and application through `Subst` and
   `SubstOn`. *Done* ([renamings](#renamings)), with `r ∷ Γ ⇒ Δ` for
   one between contexts.
8. The POPLmark challenge (System F<: with records and patterns) as a
   larger test of contexts and `names`. *Done*, parts 1A, 1B, 2A and 2B
   ([POPLmark](#poplmark)).

## Decisions

1. Unordered contexts whose values mention another sort keep one pending
   adjustment at the root (it acts on the values, not the keys, so a
   look-up needs no inverse of it).
2. `names` reduces relation goals; there is no separate tactic.
3. Usage environments as Wood and Atkey do them: relational linear maps,
   look-ups quantified over related usages, kits.
4. Equational posemiring laws (the 2022 paper's).
5. `All`, unordered and at `Prop`, is the primitive; the ordered fold
   for telescopes is `twf`, an inductive (`⊢ Γ`). Environments of semantic values are
   not contexts; they would be adjustments to closed terms, possibly
   later.
6. Gaps in domains are allowed: a context is a finite map with `option`
   entries.
7. Contraction is a renaming (`⟦ x as a; y as a \ y as a ⟧`), stated
   through the relation
   (`⟦ x as a; x as a \ x as a ⟧ ∷ Γ & x ~ A & x ~ A ⇒ Γ & x ~ A`). There
   is no transport of a context along an adjustment or a renaming.
8. The context normaliser is separate from the adjustment one, which is
   much more complicated than contexts need; they share the decision of
   labels (`Core/LabelDec.v`).
9. There is no substitution into the middle of a telescope
   (`Γ & x ~ A & Θ` to `Γ & subst ⟦ x := u ⟧ Θ`). POPLmark, where it would
   first be needed, does without: narrowing and type substitution are
   relations on telescopes ([POPLmark](#poplmark)).
