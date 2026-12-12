# What is still to do

Every piece of work that has been deferred, found missing, or proposed
and not yet done, in one place. Each item says where it came from and
where it is described at more length. Items marked **(design)** change
the library's design and are to be agreed before they are started.

## `names`

1. **Usage-vector sums with one atom and different tails, still
   superlinear:** goals that hold only by relating
   an atom's different tails (`u = ucons (utail x u) x (uhead x u)`
   summed with many other tails of `u`), which go to `canon` and expand
   each monomial to all of the atom's tails; and `vshow` (a vector shown
   in normal form inside another proposition), which always
   canonicalises. [contexts.md, Scaling](contexts.md#scaling).
3. **`names apply`, what is left** (`SingleNames.v`, `Tests/ApplyTests.v`).
   - *Openings recognised*: `⟦ · \ x ⟧` and `⟦ ·; · \ x; y ⟧`, by
     pattern; more binders, or another invertible renaming (`⟦ x \ y ⟧`)
     in that place, are a pattern each, or a general inverse of a
     renaming written as a context form.
   - *The opening's name* is given when it is an argument of the
     hypothesis (`names apply (IH x)`): it could be read off `g` (what
     `g` sends the bound variable to).
   - *Arguments only premises mention* are given
     (`Graded.v`, `Linear.v`: `names apply (IH x _ _ _ _ (env_under …))`).
   - *The statement is not reduced*: an induction hypothesis concluding
     `subst ρ (all A B)` (`FSubPure.v`, `FSubTyping.v`, the `T_TApp`
     case) still needs `cbn` on it, so a cast; and a goal with an evar
     (inside a `refine`) is not handled.
4. **Completeness for renamings, what is left**
   ([names.md, Completeness](names.md#1-adjustments-mechanised);
   `RenComplete.v`, `RenScoped.v`).
     - *Scoped atoms:* the typing `aty` is stated on the
       reflected syntax; that `names`'s reading of a well-typed Rocq
       term is `aty`-typed is by construction, not proved.
     - *`TLookE` entries* (an entry read through an adjustment). Its
       value carries a word of its own, not a suffix of the main word,
       so `good` and the probe have to recurse into those words.
     - *Label atoms, index atoms.* Completeness for concrete readings
       fails for them already (case splits, names.md section 3); the
       statement to prove there is relative to comprehension models
       with renaming atoms.
     - Term atoms are excluded by the type: a renaming has no terms.
5. **Terms of a syntax only known by its `Subst` instance.** In a
   development generic over any syntax (`Context {T} {tv} {Sb : Subst
   T tv}`, as in `ScopedRel.v`), `names` proves equations between
   adjustments (`compose (lift a) ⟦ \ · as _ ⟧ = compose ⟦ \ · as _ ⟧ a`)
   but leaves terms alone: it does not turn `subst ⟦ x := u ⟧ (tv N x)`
   into `u`, nor `subst b (subst a t)` into `subst (compose a b) t`. It
   reads terms only of a syntax whose constructors it can see, and the
   laws of an abstract instance are not reflected. `ScopedRel.v` uses
   the laws by hand (`subst_lift_bvar0` and the like).
7. **Substitutions under a binder that uses the bound variable**
   (`map (fun z => subst ⟦ x := tvar z ⟧ t) l`), and `names in H` under
   the quantifiers of `H` when the nodes mention them, beyond what is
   handled (an operation with a congruence of `map_ext`'s shape, and
   the leading variables of `H`): any other binder, for
   which a rewrite needs functional extensionality (a `fun` under an
   operation with no congruence, several binders at once as in
   `fold_right`, `∃` in a proposition), and quantifiers of `H` after a
   premise (`∀ x, A x -> ∀ y, B x y`, its `y` not opened).
   [names.md](names.md#3-what-is-not-covered-and-why).
7a. **Variables computed from an opaque one.** Done: a sort's variable
   at `vshift_free x v`, `vshift_bound v` or `rn_var r v` is read as
   `subst ⟦ \ x as _ ⟧ (tvar v)`, `subst ⟦ \ · as _ ⟧ (tvar v)`,
   `rename r (tvar v)`, by lemmas (`Context.tv_shift_free`,
   `tv_shift_bound`, `RenamingBase.tv_rn_var`), from a fixed list
   (`SingleNames.var_laws`, no hook: the renaming definitions it needs
   are in `Core/RenamingBase.v`, before `Names`, and `Renaming.v`
   re-exports them; `Names.pmap_atom` is a fixed function too).
   The other way, `names` shows a substitution by a renaming left on
   such a variable as the variable (`SingleNames.var_show`): the
   adjustment's normal form split at its composites, the first step
   innermost, a weakening as `vshift_free x`/`vshift_bound`, an atom
   `to_adj r` as `rn_var r`, any other renaming as `rn_var` of it
   (`rename (⟦ \ x as _ ⟧ ⨾ r) (tvar v)` is
   `tvar (rn_var r (vshift_free x v))`), each step proved by a lemma
   (`RenamingBase.subst_wk_tv`, `rename_var`, `subst_ren_tv`,
   `subst_compose_tv`). A function of the normal form, so one form per
   meaning, read back to it, so `names` is idempotent and decides both
   ways of writing. `NbE.v`, `Interp.v`, `DTT.v` and the FSub files
   no longer rewrite with `rename_var` (`Tests/ShiftedVarTests.v`).
   Left:
   - such a variable as an adjustment's entry
     (`⟦ y := tvar (vshift_free x v) ⟧`) is an opaque term: terms inside
     an adjustment are read by conversion only;
   - generic proofs over an abstract `Subst T tv` (`TeleRel.v`,
     `Usage.v`, `ScopedRel.v`, `UsageRen.v`) are not read by `names` at
     all, and keep `sub_tv_rename` with `apply_var_weaken` (or
     `rename_var`);
   - a contraction onto an opaque variable, `⟦ \ x as _ ⟧ ⨾ ⟦ x as w ⟧`
     with `w` not written out, is not normalised to the identity: the
     form is read as an atom. For the same reason
     `subst ⟦ x as w ⟧ (tvar v)` stays a substitution (its equation with
     `to_adj ⟦ x as w ⟧` is not proved).
   [names.md](names.md#3-what-is-not-covered-and-why).
7b. **Elaborating large adjustments is superlinear.** Diagnosed, not
   fixed.
   - **Cause.** The entry notations use class methods (`cnil`, `cent`,
     ...), one class evar per entry. Rocq solves them all in a single
     typeclass search at the end, and that search is quadratic in their
     number: at n = 200 it is 1.4 of the 1.5 s of an LE statement.
     Chains with no class evar (`IEmpty`, or every entry given its type)
     are linear.
   - **Tried: canonical structures** for the entries with no payload
     (`cnil`, `cent`, `cbnd`, `cren`, `crenb`), with bidirectionality
     hints. The expected type then picks the form during elaboration.
     Elaboration became linear: a chain of 400 `⟦ a ⟧` took 0.9 s
     instead of 9.6 s, and the LE statement at n = 200 took 2.6 s instead
     of 7.2 s. Reverted, because `names` got slower: VR 300 by 36%, and
     LE 100 and RN 240 by 20% (tactic), with Qed up too. The terms'
     types become projections (`ren_R (cren_short …)`) in the structure's
     own universe. When `names` instantiates evars with them, the
     universe check against the context's universe fails only after a
     search of the whole universe graph, and unification falls back to
     unfolding. This showed in profiles as `UGraph.check_leq` →
     `AcyclicGraph.search_path`.
   - **Entries with a payload** (`csub`, ...) cannot be canonical
     structures at all. They commit to a family as soon as the payload
     is elaborated, which is too early. In `subst ⟦ x := tsubst a u ⟧ b`
     the family is only fixed by `b`, which is elaborated later. The
     payload's type `(fun K => tm K 0) 1` is then split as the wrong
     family, `fun K => tm K 0`. The typeclass search works because it
     runs at the very end.
   - **Left.** Either canonical structures whose fields live in the
     contexts' own universe (if that removes the failing checks), or a
     grammar that tells full from short before the entries (the custom
     entries share their leftmost non-terminal, so this needs separate
     entries). Only goals with hundreds of entries are affected.
7c. **A substitution's family read off a beta-redex.** In System F,
   `rename r (tsubst a t)` does not elaborate: the type of `tsubst a t`
   is `(fun K => tm K 0) N`, and instance search looks for
   `Subst (fun K => tm K 0)` instead of `Subst (tm N)`. The tests in
   `RenamingTests.v` write `@subst (tm 0) _ _ _ _ …` for it. Same root
   as the payload half of 7b: the family is split off a type nobody
   beta-reduced. Possible fixes: give `subst_on` (or the `tsubst`
   abbreviation) a result type that is already reduced, or a hint that
   reduces the family before the search.
8. **Look-ups that keep a step, memoised per label and cell**:
measured,
   not done. No benchmark family had such look-ups (concrete labels keep
   steps only at atoms); LE and LX (label variables) now do. A memo is
   hit only when several look-ups of one label keep their first step at
   one cell: about 4% of LX 100 in `names`, nothing on LE or any other
   family, so it does not pay for the proofs. Left, if goals with many
   label variables ever matter: LE's time is the walk after the first
   kept step, which needs a summary per cell of the labels still to come
   (`hcost.py`'s `fast`), paid by every `hcons`.
   [names.md, Look-ups that keep a step](names.md#look-ups-that-keep-a-step),
   [comprehension.md, Still open](comprehension.md#still-open).

## Library

9. **Closed terms (`closed_all`, `Core/ClosedAll.v`), what is left**
   ([contexts.md, Induction on closed terms](contexts.md#induction-on-closed-terms)).
   - *Mutual families* (CBPV's values and computations with one
     predicate each): a combined scheme, one generalised statement per
     family.
   - *Computation.* The proof transports along equations `names` proves,
     so a function defined on a `Set` predicate does not compute on
     concrete terms (with `Defined`, `apps (tconst 1)` does not finish);
     its equations are lemmas, from the function not depending on the
     proof (`apps'_irr`, six lines by hand). The tactic could prove that
     for a given function, or the transports could be along a decided
     equality; neither is done.
   - *`cbn`.* Pushing the renamings through a constructor is `cbn` on
     the renamed term (not the goal): under a binder the Kleisli
     function's `up 0 (asub a)` is not convertible with a lifted
     renaming's `asub`, so no form the tactic could write converts.
     `names` pushing renamings through constructors itself (it knows
     the syntax) would remove it.
   - *`Set` goals.* `names` rewrites `Prop` goals only (`eq_ind_r`, a
     `Prop` motive); in `Set` the tactic moves the goal along an
     equation `names` proves, read off a `Prop` copy, two `names` on an
     opened body where `Prop` takes one.
   - *Cost.* Lower than `closed_ind` (minima of 3 runs, tactic + `Qed`,
     against `closed_ind` on the same families at 9dcd910):
     `FSubPure.ty_closed_all` 0.27 + 0.04 s (`ty_cind` 0.32 + 0.03);
     `ClosedAllTests.v`: λ 0.24 s (0.29), System F types 0.15 s (0.26),
     terms 0.70 s (0.90), `Graded.v` 0.65 s (0.92), `Regions.v` terms
     1.73 s (2.16) and types 0.63 s (0.75), CBPV 0.36 s (0.46); a `Set`
     predicate on λ-terms 0.35 s.
10. **Usage vectors, what is left** (`Usage.v`, `UsageRen.v`, `Examples/QTT.v`).
    - `names` reads `uimg f u` as an atom: it does not push an image
      through sums, scalings and `ucons` (`uimg_uadd`, `uimg_ucons`, …),
      so goals at `lren r` other than `UsageRen`'s (identity, weakening,
      contraction of `x¹` into `x⁰`) are proved with those lemmas.
    - Rule descriptions cover usages only: the premises themselves
      (subterms, binders) stay ordinary constructor arguments, so the
      library does not derive a traversal from a description (that needs
      a generic syntax; `psem` over the judgement being defined is a
      nested inductive with no usable induction principle).
    - QTT: the environments on telescopes with usages (`tenv`,
      `tenv_under`, `tenv_single`, `tenv_erase`) are in the example; in
      the library they would be `TeleRel.trel` with usages. No conversion
      rule, and no rule for an argument used `0` checked at usage `0`
      (so a type cannot be passed as an argument); with it, the β-rule
      needs a substitution by a term typed only at `0`.
    [contexts.md, Usage vectors](contexts.md#usage-vectors).
11. **A Rocq 9.2 deprecation warning left:** a chain of three or more outputs after `\` in
    `⟦ … ⟧` (`⟦ "z" \ "a"; "p"; "q" ⟧`) warns `level-tolerance` in the
    `adj_out` grammar (`o ; y` at level 4, left associative); the
    leftmost operand's level cannot be declared. Two uses, in
    `NamesTests.v`.

## Examples

12. **NbE (`NbE.v`), what is left:**
    - *A cast in `NbE.ext`.* Evaluation recurses on a typing derivation
      in `Type` (`deriv`), as `STLC.types` is in `Prop`, with an
      environment `forall v A, Γ ∋ v ~ A -> sem A`. Extending it at `x⁰`
      casts the value along `A = B` (`cons_view`, decided so that `nbe`
      runs): `Γ ∋ v ~ A` is a `Prop` look-up, so no typing of variables
      gives the value's type by construction. An environment that is a
      context of typed values (`ctx {A & sem A}`, extended by `&`) moves
      the cast to the look-up; it does not remove it.
    - *Completeness* (βη-convertible typed terms have the same normal
      form) is not attempted: it needs a typed conversion and a second,
      binary, logical relation (the model's values equal at every
      renaming).
    - *Environments of a library structure in a value type.* A closure
      cannot hold a context, a telescope or an adjustment of values:
      each is a record with a canonicity proof that reads the data
      (`vok : Is_true_s (vokb vtree)`), and a nested inductive may not
      occur in such a field. The raw tree under `vmap` nests, as do
      lists and functions `var N -> dom`. The proofs are already in
      `SProp`; the sort does not matter. The checker rejects any
      mention of the nested type inside the proof's type, also through
      an `SProp` inductive predicate (its indices mention the element
      type) or a value-reading function parameter (`vdefb`). What
      nests: a proof about a shape free of the element type, with the
      values in a family indexed by that shape (`{ sh : S; ok :
      Is_true_s (okb sh); vs : vals D sh }`), so non-default entries
      are non-default by construction. Options: that split
      representation, or a raw form with the canonicity stated apart.
      **(design)**
13. **Casts left after induction hypotheses and lemmas:** the `T_TApp` cases of
    `FSubPure.v` and `FSubTyping.v` (item 3, the statement needs `cbn`);
    casts after a constructor applied to induction hypotheses where
    `names` cannot read the statement (`T_App`/`APP` in the
    `tsubstitution`s of `FSubPure.v`, `FSubTyping.v`, `SystemFTyping.v`:
    `names: no SubstOn instance for a family's function`), and after the
    constructors `T_Var`, `T_Abs`, `T_TAbs` there; and casts after
    lemmas, not induction hypotheses (weakening and renaming
    corollaries, `instantiate`, `sub_narrow`, `ctx_conv`), which
    `names apply` may also replace.
## Decisions to take

D1. **`names apply`.**
   - Its cost: the binder cases of `STLC.v`, `FSubTyping.v` and
     `SystemFTyping.v` are shorter with it than with the rewrites and
     casts they had, but those files take 8–18% longer to compile.
   - When the hypothesis's conclusion has another head than the goal
     (`wfk` against `wf` in `SystemFTyping.v`), it unfolds that head once
     with hnf (never the goal's). The alternative is to state the
     induction hypothesis with the goal's head.
   - Whether it reads the opening's name off the goal, so that
     `names apply IH` replaces `names apply (IH x)` (item 3).
D2. **`lin` and its fifth law.** `lin` (`Usage.v`) is the record of
   linear maps on usage vectors (Wood and Atkey 2022): a relation `lrel`
   and four laws. The fifth law, `lgreatest Ψ` (each input has a
   greatest output; QTT's substitution lemma needs it), is a separate
   property that lemmas take as a hypothesis. Making it a field of
   `lin` (or a function `lmax : use → use` with `lrel Ψ u (lmax u)` and
   `lrel Ψ u w → ule w (lmax u)`) changes `lin`'s definition, and every
   `lin` a user builds must then prove it.

D3. **The cost of always loading the usage pass.** `NamesTac` loads
   every pass, so every development loads `Usage` and `UsageNorm`
   (1.4 MB of `.vo`, about 5% more live words). The major GC then does
   more marking inside `names`: PN 60's `names` is +0.77% in callgrind
   instructions (11921M against 11830M), its wall-clock time with
   `Optimize Heap` at or below base; without the usage libraries the gap
   is +0.04%. Splitting `UsageNorm`'s lemmas out does not help (the
   theorems the pass applies depend on nearly all of them). The way to
   remove it is to load the pass only when `UsageNorm` is loaded
   (`Env.get` on a pass constant, `Usage` re-exporting `UsageNorm`):
   `names` would again depend on what is imported, as with hooks.
   Currently accepted.

## Possibilities

Ideas that might be done, after their uses are looked at further.

15. **Extensionality for lawful syntaxes** (`subst_ext`: substitutions
    equal at every variable give equal substitutions), from the square
    law, as `SingleNamesLaws.asub_rv` does for results equal at every
    depth. `Interp.v` proves it for its syntax (`subst_seq`, six lines).
    Where it is needed: weakening a closure, whose meaning is
    `tlam (subst ⟦ · | esub ρ ⟧ b)`, `names` leaves
    `tlam (subst ⟦ · | ⟦ \ x as _ ⟧ ⨾ esub (ewk x ρ) ⟧ b) =
    subst ⟦ \ x as _ ⟧ (tlam (subst ⟦ · | esub ρ ⟧ b))`: `esub (ewk x ρ)`
    is opaque, and a lemma by induction on `ρ` has to relate it to
    `esub ρ`. Stated as `esub (ewk x ρ) = ⟦ x | esub ρ ⟧` it is false:
    at `·` the left gives `Bind (subst ⟦ \ x as _ ⟧ q) ⟦⟧`, the right
    `Bind q ⟦ \ x as _ ⟧`, different data. Inside a term `names` does
    identify the two, but the lemma's statement is not inside a term,
    so it is stated at every variable. Possibly: equality as
    substitutions (`seq`, the library's `srel` at `eq`) decided by
    `names` with payloads pushed into their terms, with hypotheses
    `seq σ τ` usable under the forms, and `subst_ext` to use one under
    `subst`.
16. **Judgements at scope `N`** **(design)**: contexts and relations are
    stated at scope 0, so a judgement's rules open binders with names,
    and inductions on types go through every renaming. Stated at scope
    `N`, with the bound variables in the context, a rule could keep the
    body as it is, as de Bruijn does (the second cause of POPLmark's
    extra lemmas against Autosubst).
