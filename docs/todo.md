# What is still to do

Every piece of work that has been deferred, found missing, or proposed
and not yet done, in one place. Each item says where it came from and
where it is described at more length. Items marked **(design)** change
the library's design and are to be agreed before they are started.

## `names`

1. **Usage-vector sums with one atom and different tails.** Done when
   the two sides agree with each atom and its tails taken as an atom of
   its own: `vconds` tries `tfast_ok` before the canonical forms (UT is
   n log n). Left, still superlinear: goals that hold only by relating
   an atom's different tails (`u = ucons (utail x u) x (uhead x u)`
   summed with many other tails of `u`), which go to `canon` and expand
   each monomial to all of the atom's tails; and `vshow` (a vector shown
   in normal form inside another proposition), which always
   canonicalises. [contexts.md, Scaling](contexts.md#scaling).
2. **Symbolic indices, what is left.** `fvar x (S^n j)` and
   `bvar (S^n j) H` are read with `j` an opaque index atom.
   - *`j + n` with `Nat.add`* is an atom of its own, not `j` with `n`
     added: `x ^ (j + 1)` and `x ^ S j` are different variables.
     **(design)** The two are not convertible for an opaque `j`
     (`Nat.add` recurses on its first argument), so `names` cannot
     read one as the other and prove the result by conversion, as it
     does now. Two ways:
     (a) a flag on a read variable saying its index is written `j + n`,
     its meaning `j + n` rather than `n + j`; the proof layer relates
     the two by `Nat.add_comm` wherever it uses an index's meaning
     (every `idenB`), and the display writes the form that was read.
     Everything stays inside the reflection; the cost is a pass over
     the proof layer like the one that added index atoms.
     (b) before reading, rewrite (Leibniz, at those occurrences) each
     index `j + n` with `n` a numeral to `S^n j`. Small and local, but
     the goal afterwards writes those indices as `S^n j`.
   - *Case trees on index atoms*, for equations true at every `j` only
     by cases on `j` (`IndexTests.opaque`). This is the index analogue
     of a case split on labels, which is not to be done; not attempted.
   [names.md, Completeness](names.md#3-what-is-not-covered-and-why).
3. **A `names`-aware `apply`.** *Done*: `names apply c`
   (`SingleNames.v`, [design.md](design.md#the-names-tactic-corehnormv-corenamesv),
   `Tests/ApplyTests.v`) applies `c` up to `names`, finding an adjustment
   `σ` that `c` concludes with as `subst σ (subst o t)`, `o` an opening,
   from the goal's `subst g t` as `o`'s inverse then `g`
   (`⟦ x \ · ⟧ ⨾ g`, which `names` writes `⟦ x | σ ⟧`), and an argument
   that stands alone from the goal's term there. What is left:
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
4. **Renamings, what is left.**
   - *Completeness.* Proved for atoms read as raw renamings
     (`RenComplete.ren_complete`, `ren_complete_decision`): on concrete
     labels, with entries that are variables possibly shifted, and no
     index or term atoms, two expressions equal under every reading of
     the atoms as raw renamings have the same normal word. The
     separation lemma is `probe_eq`.
     [names.md, Completeness](names.md#1-adjustments-mechanised).
     What is left:
     - *Scoped atoms* (done, `RenScoped.ren_complete_scoped`,
       `ren_complete_renaming`). For expressions typed by the scopes of
       their atoms (`aty`), equality under every instantiation of the
       atoms by renamings of their types (`r : renaming N M` read as a
       raw adjustment that is `scoped N M`) implies equal normal words,
       so `names` proves them equal. No counterexample exists: a normal
       word of a typed expression reads a variable in scope, through an
       atom, only within that atom's scope, and the bound variables out
       of scope only pass on to the next atom with their index shifted
       (`wsc`, `norm_wsc`); the probing renamings are made scoped
       (`srho`). A search before the proof (random and exhaustive small
       typed expressions, comparing raw against scoped instantiations)
       found none either. Left: the typing `aty` is stated on the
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
   - *An equation between bare adjustments with `to_adj`* (done).
     `names` took only adjustments headed by a form, `⨾`, `at_scope`
     or `share` outside nodes, not a map `pmap h a`; a map of one of
     those is now taken too (`Names.is_adj_head_in`), and the display
     step proves `to_adj R = A` rather than the equation of whole nodes.
5. **Terms of a syntax only known by its `Subst` instance.** In a
   development generic over any syntax (`Context {T} {tv} {Sb : Subst
   T tv}`, as in `ScopedRel.v`), `names` proves equations between
   adjustments (`compose (lift a) ⟦ \ · as _ ⟧ = compose ⟦ \ · as _ ⟧ a`)
   but leaves terms alone: it does not turn `subst ⟦ x := u ⟧ (tv N x)`
   into `u`, nor `subst b (subst a t)` into `subst (compose a b) t`. It
   reads terms only of a syntax whose constructors it can see, and the
   laws of an abstract instance are not reflected. `ScopedRel.v` uses
   the laws by hand (`subst_lift_bvar0` and the like).
6. **`names` on telescope relations needs `Require TeleNorm`.** Goals
   about relations on telescopes (`trel`, as in `DTT.v` and the FSub
   files) are read by a plug-in pass that `TeleNorm` installs when it is
   loaded (`rel_kinds`, `names_pre_hook`). A development that imports
   `Tele` and `TeleRel` but not `TeleNorm` gets no error: `names` leaves
   those goals as they are. Wanted: a warning from `names` when it meets
   a telescope relation and the pass is not installed, or `TeleNorm`
   loaded with `TeleRel`.
7. **Substitutions under a binder that uses the bound variable**
   (`map (fun z => subst ⟦ x := tvar z ⟧ t) l`), and `names in H` under
   the quantifiers of `H` when the nodes mention them. Done for the
   function argument of an operation with a congruence of `map_ext`'s
   shape (`map`, `flat_map`, `filter`, and those a development adds to
   `SingleNames.binder_congr`), and for `names in H` under the leading
   variables of `H` (`Tests/BinderTests.v`). Left: any other binder, for
   which a rewrite needs functional extensionality (a `fun` under an
   operation with no congruence, several binders at once as in
   `fold_right`, `∃` in a proposition), and quantifiers of `H` after a
   premise (`∀ x, A x -> ∀ y, B x y`, its `y` not opened).
   [names.md](names.md#3-what-is-not-covered-and-why).
7a. **Variables computed from an opaque one.** Done: a sort's variable
   at `vshift_free x v`, `vshift_bound v` or `rn_var r v` is read as
   `subst ⟦ \ x as _ ⟧ (tvar v)`, `subst ⟦ \ · as _ ⟧ (tvar v)`,
   `rename r (tvar v)`, by lemmas (`Context.tv_shift_free`,
   `tv_shift_bound`, `Renaming.tv_rn_var`), through a hook a development
   can extend (`SingleNames.var_laws`); `NbE.v`, `Interp.v` and `QTT.v`
   no longer prove or rewrite these by hand (`Tests/ShiftedVarTests.v`).
   Left:
   - such a variable as an adjustment's entry
     (`⟦ y := tvar (vshift_free x v) ⟧`) is an opaque term: terms inside
     an adjustment are read by conversion only;
   - `names` leaves the substitution, not the variable: a proof that
     needs `tvar (rn_var r v)` (a constructor for variables, as
     `ne_var` in `NbE.v` and `Interp.v`, `par_var` in `DTT.v`, the
     variable case of `ClosedInd.closed_ind`) still rewrites with
     `rename_var`;
   - generic proofs over an abstract `Subst T tv` (`TeleRel.v`,
     `Usage.v`, `ScopedRel.v`) are not read by `names` at all, and keep
     `sub_tv_rename` with `apply_var_weaken`.
   - a contraction onto an opaque variable, `⟦ \ x as _ ⟧ ⨾ ⟦ x as w ⟧`
     with `w` not written out, is not normalised to the identity: the
     form is read as an atom.
   [names.md](names.md#3-what-is-not-covered-and-why).
7b. **Elaborating large adjustments is superlinear.** Done for chains
   of forms; a single form with hundreds of entries is as before.
   - **Cause.** The entry notations use class methods (`cnil`, `cent`,
     ...), one class evar per entry, and Rocq solved the evars of the
     whole term in one typeclass search at the end. The forms of a chain
     `⟦ … ⟧ ⨾ ⟦ … ⟧ ⨾ …` share their scopes, so all their goals are one
     component of that search, and each goal of a component is checked
     against all the others (`Proofview.unifiable`): quadratic in the
     number of entries of the chain.
   - **Fix.** Each form `⟦ c ⟧` (and `⟦ c | g ⟧`, `⟦ c | g [ σ ] ⟧`) is
     elaborated on its own, by the Ltac2 `elab_form` in its notation: a
     nested elaboration with instance search for that form's evars only,
     against the type the form is expected to have. The form's output
     context (`\` or not) fixes the form of every entry, so its search
     needs nothing from the rest of the term. The syntax is the same and
     so is the term built; the notations are now parsing-only, with a
     printing-only copy. A form is no longer a pattern (it is
     elaborated): `SingleNames.divide` matches the terms it stands for,
     and the tactics write the forms they build as terms. The entries'
     instances take their family in the contexts' own universe
     (`ctx_u`): with one of their own, each form elaborated before its
     family is known added a constraint between the two universes to the
     statement (the kind of local constraint `names` checked slowly in
     the attempt with canonical structures below).
     Chains of n forms, seconds (`Check` of `subst (chain) t`; `E`
     `⟦ a ⟧`, `W` `⟦ \ a as _ ⟧`, `S` `⟦ b := t ⟧`, `R` `⟦ a as v ⟧`,
     `SA` `⟦ b := t⟨| ⟦ ⟧ ⟩ ⟧`, `RF` `⟦ a as w \ b as w ⟧`, `WB`
     `⟦ \ · as _ ⟧ ⨾ ⟦ · := t ⟧`, `SW` S then W):

     | n | E | W | S | R | SA | RF | WB | SW |
     |---|---|---|---|---|---|---|---|---|
     | 100 | 0.35 → 0.20 | 0.29 → 0.22 | 0.42 → 0.24 | 0.45 → 0.22 | 0.40 → 0.22 | 0.44 → 0.24 | 1.34 → 0.33 | 1.32 → 0.33 |
     | 200 | 1.64 → 0.32 | 1.05 → 0.32 | 1.70 → 0.38 | 1.63 → 0.34 | 1.68 → 0.39 | 1.75 → 0.42 | 6.43 → 0.82 | 6.59 → 0.84 |
     | 400 | 8.27 → 0.84 | 4.77 → 0.77 | 9.22 → 0.89 | 8.20 → 0.91 | 8.69 → 0.80 | 9.23 → 1.05 | 47.92 → 2.18 | 48.20 → 1.94 |

   - **Left.** (1) What superlinearity remains is Rocq's own: chains
     written with the constructors, no class at all, grow the same way
     (`⟦ a ⟧` × 800: 1.5 s with constructors, 2.6 s now, 65 s before).
     Evar normalisation follows the chains of scope evars that the
     `compose`s alias to one another, and a form that changes the scope
     makes every later type carry a unary `S (S …)`, so `WB` and `SW`
     are quadratic in the size of the terms themselves. (2) The entries
     of one form are still one search: a single form of 400 entries
     takes 0.3 s short (`LS`), 2.3 s with payloads or renamings
     (`LP`, `LR`) and 3.1 s in full form (`LF`, whose positional
     indices are unary too), as before (0.3, 2.2, 3.6 s).
   - **Measuring `names` on such goals.** The goals of the benchmark
     families are hundreds of forms, and their old elaboration did a
     great deal of allocation, so the major GC had done its work by the
     time `names` ran; now that work falls in the tactic, and `run.sh`
     shows VR 300, VT 300 and LE 100 15-25% slower. The tactic does the
     same work: on VT 300 it allocates the same (262 M minor words,
     586 k against 588 k promoted); with the major GC quiet
     (`OCAMLRUNPARAM=o=10000`) the families take the same time within
     noise (VR 300 is the exception at +20% of 0.24 s, with the same
     allocation as before); and `names` takes the old time again after
     any allocation-heavy command. The files are
     much faster as a whole (VT 300: 5.3 s to 2.5 s).
   - **Tried and dropped.** Canonical structures instead of classes:
     keyed by the projected type (cc46ed5, reverted in db863f7), `names`
     got slower (VR 300 +36%) through universe checks on the projected
     types; parameterised by the types with a separate key field forced
     by a bidirectionality hint, the types stay plain but a nested entry
     is elaborated through a hole that is then unified with the whole
     elaborated subterm, at every level: one form of 400 entries took
     98 s.
7c. **A substitution's family read off a beta-redex.** Not fixed: it
   needs a change to how a family with a second, fixed index is
   declared, so it is a proposal.
   - **Cause.** In System F `rename r (tsubst a t)` does not elaborate.
     `tsubst a t` is `subst_on a t` at the family `fun K => tm K N`, so
     its type is `(fun K => tm K N) K'`, a beta-redex, and no one reduces
     it: unifying it with `rename`'s `?T ?M` splits the application as
     it stands (first-order, before any reduction), giving
     `?T := fun K => tm K N`, the types' family, where `tm K'` is meant.
     Any type `T K'` with `T` a `fun` is such a redex; a `Definition`
     for the family (`tm_at N K := tm K N`) is split the same wrong way,
     as `tm_at N` and `K'`.
     The tests in `RenamingTests.v` still write `@subst (tm 0) _ _ _ _ …`.
     (A payload `⟦ x := tsubst a t ⟧` is fine: its type is matched
     against a bare evar, which Rocq beta-reduces first.)
   - **Proposal.** A class for families with a second index that the
     substitution keeps, stated on the two-index type itself:
     `Class SubstAt A {tvA SA} (T : nat -> nat -> Type)` with
     `subst_at : forall {K K' N}, adj A K K' -> T K N -> T K' N` and its
     law, and an instance `SubstAt A T -> forall N, SubstOn A (fun K => T K N)`
     so every law and lemma about `subst_on` applies. System F would
     declare `Instance tm_tysubst : SubstAt ty tm` and
     `tsubst := subst_at`; the type of `tsubst a t` is then `tm K' N`,
     split as `tm K'` and `N`, and the casts go. `names` would read a
     `subst_at` node as the `subst_on` node it unfolds to (one more head
     where it recognises `subst_on`: `Renaming.v`, `SingleNames.v`).
     The lighter variant keeps `SubstOn` as users state it and adds only
     `subst_at {A T N} {_ : SubstOn A (fun K => T K N)} {K K'} :
     adj A K K' -> T K N -> T K' N := subst_on`, for the user's
     abbreviation (`tsubst := subst_at`), with the same reading in
     `names`.
8. **Tidy-ups**: done: one route for proving a normalisation (`sl_rel`
   and `adj_eq` share their plumbing, `shown_proof`; the materialised
   cases share theirs, `mat_proof`), and `names_apply`'s read-back shared
   with step 3.3 (`look_var`, `look_term`), the feature kept.
   [names.md, What could be simpler](names.md#what-could-be-simpler).
   *Look-ups that keep a step memoised per label and cell*: measured,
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

9. **Induction principles for closed terms, derived.** Done:
   `closed_ind` (`Core/ClosedInd.v`) proves a principle for closed
   terms, binders opened with every name, from its statement, by
   induction through every renaming; several sorts (a family's scopes
   read off its `Subst` and `SubstOn` instances), several binders
   (`⟦ ·; · \ x; x ⟧`), a family no sort's own, cases in any order,
   closed scopes other than 0. `Tests/ClosedIndTests.v` (λ, System F,
   `Graded.v`, `Regions.v`, CBPV's computations). `names` leaves a
   stack of renamings of several sorts normal in one pass, and shows a
   renaming's payloads mapped (`to_adj s <&> h`, under another sort's
   binder) as `to_adj s` (`Names.pmap_atom`, `pmap_noterm`), so
   `closed_ind` runs it once, with no `pmap_to_adj` rewrite
   ([names.md, step 2](names.md#the-steps); `Tests/RenamingTests.v`).
   [contexts.md, Induction on closed terms](contexts.md#induction-on-closed-terms).
   Left:
   - *Mutual families* (CBPV's values and computations with one
     predicate each): a combined scheme, one generalised statement per
     family.
   - *Cost.* A little over the proof by hand: 0.31 s for
     `FSubPure.ty_cind` (0.25 s by hand), mostly `names` on the opened
     bodies. With one pass of `names` (it used to repeat it up to the
     number of sorts), `ClosedIndTests.v`'s System F terms take 1.0 s
     (1.7 s before), `Regions.v`'s terms 2.8 s (4.6 s) and types 1.1 s
     (1.5 s), on a machine where `FSubPure.ty_cind` takes 0.4 s.
10. **Usage vectors** (done: the fifth law, `lgreatest`; images along
    renamings, `uimg`/`limg`/`UsageRen.lren`, and `Linear.contraction`;
    rule descriptions for usages, `premises`/`psem`/`psem_lin`; QTT,
    `Examples/QTT.v`). Left:
    - *(design)* the fifth law is a property (`lgreatest Ψ`), not a field
      of `lin`: lemmas that need it take it as a hypothesis. Making it a
      field (or a function `lmax : use → use` with `lrel Ψ u (lmax u)` and
      `lrel Ψ u w → ule w (lmax u)`) changes `lin`'s definition and every
      `Lin` built by a user.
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
11. **Rocq 9.2 deprecations** (abbreviations and the Ltac2 level
    warnings done). Left: a chain of three or more outputs after `\` in
    `⟦ … ⟧` (`⟦ "z" \ "a"; "p"; "q" ⟧`) warns `level-tolerance` in the
    `adj_out` grammar (`o ; y` at level 4, left associative); the
    leftmost operand's level cannot be declared. Two uses, in
    `NamesTests.v`.

## Examples

12. **NbE proper, and the definitional interpreter.** Done: `NbE.v` is
    NbE proper for STLC (Kripke model over `renaming 0 0`, reify and
    reflect at each type, soundness up to βη with β-normal results by a
    Kripke logical relation, every `STLC.v`-typed term normalised); the
    former `NbE.v` is `Interp.v`. Left:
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
13. **Casts after induction hypotheses.** *Done* with `names apply`
    (item 3) in `STLC.v`, `LambdaPi.v`, `DTT.v`, `FSubSub.v`,
    `FSubPure.v`, `FSubTyping.v`, `SystemFTyping.v`, `Linear.v` and
    `Graded.v` (`wconv` and `par_eq` gone). Left: the `T_TApp` cases of
    `FSubPure.v` and `FSubTyping.v` (item 3, the statement needs `cbn`);
    casts after a constructor applied to induction hypotheses where
    `names` cannot read the statement (`T_App`/`APP` in the
    `tsubstitution`s of `FSubPure.v`, `FSubTyping.v`, `SystemFTyping.v`:
    `names: no SubstOn instance for a family's function`), and after the
    constructors `T_Var`, `T_Abs`, `T_TAbs` there; and casts after
    lemmas, not induction hypotheses (weakening and renaming
    corollaries, `instantiate`, `sub_narrow`, `ctx_conv`), which
    `names apply` may also replace.
14. **Closed induction elsewhere.** Done: `FSubPure.ty_cind` is
    `closed_ind` (11 lines to 1). `FSubSub.trans_all` stays an
    induction through every renaming at scope `N` (`parts_rename`): the
    property it carries, `trans_ren`, is itself about every renaming,
    so the binder's case is the hypothesis at the lifted renaming, with
    no name. Through a derived `ty_cind` (with records) it was tried: 3
    lines more and 0.6 s slower (the principle stated, the opened body
    brought back to a renaming with `names`), against `trans_ren_open`
    saved. No other induction on types goes through every renaming.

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
