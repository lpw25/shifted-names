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
   - *Bound results in scopes written differently.* A result on `·` is
     written with a proof read in its node, which fits only when its
     scope is `S` over the same base (`succ N` against `S N` does not,
     `IndexTests.bound_mismatch`).
   - *`j + n` with `Nat.add`* is an atom of its own, not `j` with `n`
     added: `x ^ (j + 1)` and `x ^ S j` are different variables.
   - *Case trees on index atoms*, for equations true at every `j` only
     by cases on `j` (`IndexTests.opaque`). This is the index analogue
     of a case split on labels, which is not to be done; not attempted.
   [names.md, Completeness](names.md#3-what-is-not-covered-and-why).
3. **A `names`-aware `apply`.** An induction hypothesis under an opened
   binder concludes `subst ?σ (subst ⟦ · \ x ⟧ B)`, the goal
   `subst ⟦ · | G \ x | G[σ] ⟧ B`: they meet only at `?σ := ⟦ x | σ ⟧`,
   which unification cannot find (it is the goal's adjustment divided
   by the opening, which is invertible). Today the user gives
   `⟦ x | σ ⟧` and then `names in IH; names; apply IH` needs no cast.
   Autosubst does not meet this, because its rules keep the body
   unopened.
4. **Renamings, what is left.**
   - *Completeness.* No proof. `tests/renaming/run.sh` tests it at
     random (about 3,100 goals over five seeds so far, all proved). A
     proof needs a separation lemma: distinct normal words are told
     apart by some instantiation of the atoms by renamings (each atom
     sending what it reads to labels fresh for the goal).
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
8. **Tidy-ups**: one route for proving a normalisation (`sl_rel` and
   `adj_eq` share their plumbing, about 40 lines each); `names_apply`'s
   read-back shared with step 3.3 or dropped; look-ups that keep a step
   memoised per label and cell. [names.md, What could be simpler](names.md#what-could-be-simpler),
   [comprehension.md, Still open](comprehension.md#still-open).

## Library

9. **Induction principles for closed terms, derived.** The CPS
   example's technique (`examples/Lambda.v`, `Vclosed`): a binder's
   body opened with every name. `FSubPure.ty_cind` is proved by hand
   through every renaming (11 lines); a tactic proving such principles
   from their statement, as `lawful` proves the laws, would make it
   free. It should handle several sorts and binders (FSub's terms bind
   types and terms; `Graded.v`'s pair eliminator binds two).
10. **Usage vectors**: the fifth law (a greatest related vector), the
    image of a vector along a renaming (`lren`, for contraction), the
    rule description language (`Premises`), and usages in dependent
    types (QTT: a second judgement at usage 0).
    [contexts.md, Usage vectors](contexts.md#usage-vectors).
11. **Rocq 9.2 deprecations** (abbreviations and the Ltac2 level
    warnings done). Left: a chain of three or more outputs after `\` in
    `⟦ … ⟧` (`⟦ "z" \ "a"; "p"; "q" ⟧`) warns `level-tolerance` in the
    `adj_out` grammar (`o ; y` at level 4, left associative); the
    leftmost operand's level cannot be declared. Two uses, in
    `NamesTests.v`.

## Examples

12. **NbE proper, and `NbE.v` as the definitional interpreter.**
    `NbE.v` is an environment-and-closure interpreter with a read-back:
    the interpreter is most of it. NbE proper evaluates into Rocq's own
    functions, Kripke-style (a function type's meaning quantifies over
    renamings), and reifies at each type: typed STLC, its normal forms
    and soundness. It is the natural user of first-class renamings. The
    present file is then the definitional interpreter, renamed.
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
13. **Casts after induction hypotheses**: the examples use `sconv`,
    `conv`, `refine (… _ _)` and `same_form` where
    `specialize (IH … ⟦ x | σ ⟧); names in IH; names; apply IH` now
    works without a cast (item 3).
14. **Closed induction elsewhere**: once item 9 is done, `FSubPure.v`
    with a derived `ty_cind`, and the other inductions on types through
    every renaming (`FSubSub.trans_ren` at scope `N`).

## Possibilities

Ideas that might be done, after their uses are looked at further.

15. **Extensionality for lawful syntaxes** (`subst_ext`: substitutions
    equal at every variable give equal substitutions), from the square
    law, as `SingleNamesLaws.asub_rv` does for results equal at every
    depth. `NbE.v` proves it for its syntax (`subst_seq`, six lines).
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
