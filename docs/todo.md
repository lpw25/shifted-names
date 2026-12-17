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
2. **Completeness for renamings, what is left**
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
3. **`names` on an instance it cannot look inside.** `names` reads
   a term `subst a t` through its `Subst` instance only when the
   instance is the library's `lawful_subst` of a syntax description: it
   takes the description out of the instance and works with the
   constructors. An instance it cannot look inside (a section variable
   `Sb : Subst T tv`, as in `ScopedRel.v`, `TeleRel.v`, `Usage.v`,
   `UsageRen.v`; or one written by hand) gives it nothing, so it leaves
   the terms alone: not `subst ⟦ x := u ⟧ (tv N x)` to `u`, not
   `subst b (subst a t)` to `subst (a ⨾ b) t`, not `subst ⟦⟧ t` to `t`.
   The class's own laws (`sl_var`, `sl_id`, `sl_comp`) are enough for
   these, as for terms `names` treats as opaque in a known syntax
   ([names.md, section 2](names.md#2-substitutions-on-opaque-terms-mechanised));
   `names` does not use them. Those files apply the laws by hand
   (`subst_lift_bvar0` and the like).
4. **Contractions with no form, left unreduced (accepted loss).**
   What follows `as` in a context form is a slot, never a variable:
   the short-form entries sending an input to a variable, and the
   look-up entries sending it to a variable looked up through an
   adjustment, were removed, and with them the contraction onto a
   variable that is not written out. `names` shows a contraction
   onto a written variable with slots (`⟦ x as a; y as a \ y as a ⟧`,
   `⟦ x as a; y; y as a \ y; y as a ⟧` for `y¹`), and leaves these as
   they are (`Tests/ShiftedVarTests.v`;
   [names.md](names.md#3-what-is-not-covered-and-why)):
   - a term entry on a variable with an index atom or an opaque one,
     `⟦ x := tvar (y ^ n) ⟧`, `⟦ x := tvar (· ^ n) ⟧`, `⟦ x := tvar w ⟧`,
     `⟦ x := tvar (rn_var r w) ⟧`: a term entry, so a renaming over
     one, `rename r (subst ⟦ x := tvar (y ^ n) ⟧ t)`, stays a
     substitution, `subst (⟦ x := tvar (y ^ n) ⟧ ⨾ to_adj r) t`, not
     `rename` of a form;
   - an entry whose variable is looked up through an atom,
     `⟦ x := subst r (tvar y) ⟧`, `⟦ "y" := tvar (rn_var r "x"¹) ⟧`:
     stays as written;
   - a composite that would need such a look-up to be shown in one
     form, `⟦ z \ y ⟧ ⨾ ⟦ x | r ⟧ ⨾ ⟦ x as a; y as a \ y as a ⟧` with
     `r` an atom: stays as written (it was shown as one form, with a
     look-up entry for `z`).
   Before, `⟦ x := tvar (y ^ n) ⟧` was shown with `y ^ n` as an entry's
   target, and an entry looked up through `s`, `⟦ x := tvar y | s ⟧`
   with `y` written out, as a look-up entry; it is now
   `⟦ x | s ⟧ ⨾ ⟦ x as a; y as a \ y as a ⟧` (or
   `⟦ x as a; y as a \ y as a ⟧ ⨾ s` when the payload is `s`).
   Showing the first two in a form would need a form whose output is a
   given variable, which the decision rules out.
5. **Elaborating large adjustments, what is left.** Chains of forms
   are no longer quadratic: each form is elaborated on its own
   (`Indexed.elab_form`; [implementation-plan.md](implementation-plan.md)).
   - What superlinearity remains is Rocq's own: chains
     written with the constructors, no class at all, grow the same way
     (`⟦ a ⟧` × 800: 1.5 s with constructors, 2.6 s now, 65 s before).
     Evar normalisation follows the chains of scope evars that the
     `compose`s alias to one another, and a form that changes the scope
     makes every later type carry a unary `S (S …)`, so `WB` and `SW`
     are quadratic in the size of the terms themselves.
   - The entries
     of one form are still one search: a single form of 400 entries
     takes 0.3 s short (`LS`), 2.3 s with payloads or renamings
     (`LP`, `LR`) and 3.1 s in full form (`LF`, whose positional
     indices are unary too), as before (0.3, 2.2, 3.6 s).
   - **Measuring `names` on such goals.** `names` does the same work
     as before on the same goal: the statement is the same term with
     the same universe constraints, it allocates the same, and the
     instructions it and `Qed` execute (callgrind, the call alone, after
     `Optimize Heap`) are within 0.3% of before on VR 300, VT 300,
     LE 100, RN 240, SN 100, US 100, UX 100 and RW 100 with the major
     GC off, and on VR 300 and VT 300 with it on. Its time, though, depends on the heap left by what
     ran before it, which the old elaboration made much larger: VR 300
     and VT 300 take 40% and 20% longer after the new elaboration even
     with `Optimize Heap` before each timing, and the same time as
     before when the major GC is off (`OCAMLRUNPARAM=o=1000000`), with
     a smaller minor heap (`s=4M`), with a larger initial heap
     (`h=40M`), or after an unrelated command that allocates a lot.
     The files are much faster as a whole (VT 300: 5.3 s to 2.5 s).
   - **Tried and dropped.** Canonical structures instead of classes:
     keyed by the projected type (cc46ed5, reverted in db863f7), `names`
     got slower (VR 300 +36%) through universe checks on the projected
     types; parameterised by the types with a separate key field forced
     by a bidirectionality hint, the types stay plain but a nested entry
     is elaborated through a hole that is then unified with the whole
     elaborated subterm, at every level: one form of 400 entries took
     98 s.
## Library

6. **Closed terms (`closed_all`, `Core/ClosedAll.v`), what is left**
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
     (`names` itself never pushes a substitution through a constructor:
     [design.md](design.md).)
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
7. **Usage vectors, what is left** (`Usage.v`, `UsageRen.v`, `Examples/QTT.v`).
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
8. **A Rocq 9.2 deprecation warning left:** a chain of three or more outputs after `\` in
    `⟦ … ⟧` (`⟦ "z" \ "a"; "p"; "q" ⟧`) warns `level-tolerance` in the
    `adj_out` grammar (`o ; y` at level 4, left associative); the
    leftmost operand's level cannot be declared. Two uses, in
    `NamesTests.v`.

## Examples

9. **NbE (`NbE.v`), what is left:**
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
10. **Casts left after induction hypotheses and lemmas:** `FSubTyping.v`'s
    `P_Rcd` (`rsubst` on field lists, which `names` does not read);
    the casts after lemmas in `Interp.v` (`conv_eq _ (c_beta …)`), which
    `names apply` may also replace.
## Decisions to take

D1. **`names apply`, its cost.** A binder case (`STLC.v`'s `LAM`) takes
   1.5–1.7 times the tactic time of the cheapest hand cast (75 against
   45–52 ms, `Qed` the same), most of it `names` on the one equation
   the hand cast proves too. The rewritten examples are 0–16% slower
   per file in wall time and 1–26% in instructions; figures in
   [names-apply.md, section 5](names-apply.md#5-cost). The Kleisli
   form `cbn` leaves is now read directly, so `QTT.v`'s binder
   equation is normalised once (−0.7% on the file: most of its time is
   `names` on the premise, which the hand cast pays too). Accept, or
   look for further savings.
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
D4. **How renamings are shown.** With the short entries onto a variable
   removed, two renamings or more onto distinct outputs are one form,
   `⟦ x; y \ y; z ⟧`, up to 16 entries (`HDisplay.rmax`), and nested
   renamings `⟦ x | Γ \ y | Γ[⟦ y | Γ \ z | Γ[…] ⟧] ⟧` beyond: the
   one form's variables are written past the outputs before them, so
   its size, and that of the proof, is quadratic in its entries (RA
   240 took 6.5 s and a 13 s `Qed` as one form, against 1.4 s and
   1.3 s nested). Accept the threshold, change it, or keep one style
   for every length.

## Possibilities

Ideas that might be done, after their uses are looked at further.

11. **Extensionality for lawful syntaxes** (`subst_ext`: substitutions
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
12. **Judgements at scope `N`** **(design)**: contexts and relations are
    stated at scope 0, so a judgement's rules open binders with names,
    and inductions on types go through every renaming. Stated at scope
    `N`, with the bound variables in the context, a rule could keep the
    body as it is, as de Bruijn does (the second cause of POPLmark's
    extra lemmas against Autosubst).
