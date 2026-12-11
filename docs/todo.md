# What is still to do

Every piece of work that has been deferred, found missing, or proposed
and not yet done, in one place. Each item says where it came from and
where it is described at more length. Items marked **(design)** change
the library's design and are to be agreed before they are started.

## `names`

1. **Cancellation in formal sums of usage vectors (UX, US).** The
   coefficient conditions are written out as sums of n − 1 terms, so the
   check is n² in size. Checking each atom's total and the conditions at
   counts ≥ 1 first, and the count-0 conditions only when those are not
   syntactic, makes it n log n with the same reflective lemma.
   [contexts.md, Scaling](contexts.md#scaling).
2. **Variables with a symbolic index.** `x ^ j` and `· ^ i` are read
   only when `j`, `i` are numerals; otherwise the variable is not read,
   and `subst ⟦ · := q | e ⟧ (tvar (x ^ j))` is not reduced to
   `subst e (tvar (x ^ j))`, though `x ^ j` is free whatever `j` is.
   `Examples/NbE.v` met it twice (`esub_fvar`, `esub_bvar`, where the
   evaluator looks a bound variable up by its index). Fix: an index that
   is an atom plus a numeral; a variable passes entries of other labels
   whatever its index, and an entry of its own label when the numeral
   is not 0.
3. **A `names`-aware `apply`.** An induction hypothesis under an opened
   binder concludes `subst ?σ (subst ⟦ · \ x ⟧ B)`, the goal
   `subst ⟦ · | G \ x | G[σ] ⟧ B`: they meet only at `?σ := ⟦ x | σ ⟧`,
   which unification cannot find (it is the goal's adjustment divided
   by the opening, which is invertible). Today the user gives
   `⟦ x | σ ⟧` and then `names in IH; names; apply IH` needs no cast;
   the examples still use `sconv`/`conv` casts (next section). Autosubst
   does not meet this, because its rules keep the body unopened.
4. **Renamings read back as renamings.** A renaming `r` is an
   adjustment with no terms, and a lemma about renamings states its
   goal at `to_adj r` (`NbE.nf_rename`: `nf M (subst (to_adj r) t)`).
   Under a binder `names` leaves `subst ⟦ · | to_adj r ⟧ b`, which is
   `to_adj (rn_lift r)` only by a lemma (`to_adj_lift`: `to_adj` maps
   the payloads, and the map is pushed under the lift by a proof, not
   by computation). So the induction hypothesis, at `to_adj ?r`, does
   not unify with it, and the proof rewrites `<- to_adj_lift` itself.
   Fix: `names` shows an adjustment built only from renaming operations
   on `to_adj r` as `to_adj` of the renaming.
5. **Terms of an abstract `Subst` instance** are not rewritten: `names`
   reads only syntaxes it can see. `ScopedRel.v`'s generic proofs use the
   laws by hand. [contexts.md, DTT](contexts.md).
6. **Relation goals on telescopes need `Require TeleNorm`**, and without
   it `names` leaves them unchanged, silently. A warning, or loading it
   with `Tele`.
7. **Equations that need a case split on labels** (`⟦ x; y | a ⟧ =
   ⟦ y; x | a ⟧`): a split inside `names`, at most three cases per pair
   of unordered labels that matter. [names.md](names.md#3-what-is-not-covered-and-why).
8. **Atoms equal only up to computation** (`f (1 + 1)` and `f 2`).
   [names.md](names.md#3-what-is-not-covered-and-why).
9. **Substitutions under a binder that uses the bound variable**
   (`map (fun z => subst ⟦ x := tvar z ⟧ t) l`), and `names in H` under
   the quantifiers of `H` when the nodes mention them.
   [names.md](names.md#3-what-is-not-covered-and-why).
10. **Tidy-ups**: one route for proving a normalisation (`sl_rel` and
    `adj_eq` share their plumbing, about 40 lines each); `names_apply`'s
    read-back shared with step 3.3 or dropped; look-ups that keep a step
    memoised per label and cell. [names.md, What could be simpler](names.md#what-could-be-simpler),
    [comprehension.md, Still open](comprehension.md#still-open).

## Library

11. **Extensionality for lawful syntaxes** (`subst_ext`: substitutions
    equal at every variable give equal substitutions), from the square
    law, as `SingleNamesLaws.asub_rv` does for results equal at every
    depth. `NbE.v` proves it for its syntax (`subst_seq`, six lines),
    needed because adjustments are data and `⟦ · := (subst r u) | a ⟧`
    and `⟦ · := u⟨| r ⟩ | a ⟧` are equal only as substitutions.
12. **Induction principles for closed terms, derived.** The CPS
    example's technique (`examples/Lambda.v`, `Vclosed`): a binder's
    body opened with every name. `FSubPure.ty_cind` is proved by hand
    through every renaming (11 lines); a tactic proving such principles
    from their statement, as `lawful` proves the laws, would make it
    free. It should handle several sorts and binders (FSub's terms bind
    types and terms; `Graded.v`'s pair eliminator binds two).
13. **Judgements at scope `N`** **(design)**: contexts and relations are
    stated at scope 0, so a judgement's rules open binders with names,
    and inductions on types go through every renaming. Stated at scope
    `N`, with the bound variables in the context, a rule could keep the
    body as it is, as de Bruijn does (the second cause of POPLmark's
    extra lemmas against Autosubst).
14. **Usage vectors**: the fifth law (a greatest related vector), the
    image of a vector along a renaming (`lren`, for contraction), the
    rule description language (`Premises`), and usages in dependent
    types (QTT: a second judgement at usage 0).
    [contexts.md, Usage vectors](contexts.md#usage-vectors).
15. **Rocq 9.2 deprecations**: `Notation` for abbreviations
    (`TeleRel.v` and others) to `Abbreviation`.

## Examples

16. **A stand-alone definitional interpreter.** `NbE.v`'s evaluator is
    an environment interpreter, and `interp_correct` proves it against
    substitution, but it shares the evaluator with NbE. A separate one
    (to be agreed: a typed interpreter into Rocq's functions, with
    `⟦ subst σ e ⟧ = ⟦ e ⟧ ∘ ⟦ σ ⟧`, or an untyped one with fuel and type
    soundness by the interpreter).
17. **Casts after induction hypotheses**: the examples use `sconv`,
    `conv`, `refine (… _ _)` and `same_form` where
    `specialize (IH … ⟦ x | σ ⟧); names in IH; names; apply IH` now
    works without a cast (item 3).
18. **Closed induction elsewhere**: once item 12 is done, `FSubPure.v`
    with a derived `ty_cind`, and the other inductions on types through
    every renaming (`FSubSub.trans_ren` at scope `N`).
19. **Examples use only standard and library tactics** (done for
    `Graded.v`, which had its own derivation tactic); keep it so.
