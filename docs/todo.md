# What is still to do

Every piece of work that has been deferred, found missing, or proposed
and not yet done, in one place. Each item says where it came from and
where it is described at more length. Items marked **(design)** change
the library's design and are to be agreed before they are started.

## `names`

1. **Cancellation in formal sums of usage vectors (UX, US)** (done).
   `vconds` checks the totals and the conditions at counts ≥ 1 first
   (`fast_ok`) and writes the count-0 conditions out only when those are
   not syntactic; US is n log n (0.52 + 0.09 s at n = 320, before
   5.9 + 5.4 s). Left: monomials of one atom with different tails are
   each expanded to all of them, superlinear when the tails differ.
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
   **(design, awaiting a decision)** In `follow`, an entry on `h` met
   by `h ^ (j + 0)` is kept, as a step on a label unordered with `h` is,
   so the lookup is stuck with that payload; a weakening on `h` adds 1
   to the numeral. Completeness: widen comprehension models with an
   element `cvar h j` per index atom (law: it ignores pops of labels
   known distinct from `h`); concrete models with a value for `j` are
   instances, and the term model reads it as `lookup h (j, 0)`, so
   `cn_complete` should go through. But equality for every natural `j`
   *is* coarser than equality in the widened models:
   `x ^ j` through `⟦ x := x ^ j ⟧` and through `⟦ x := x ^ 0 ⟧` are
   equal for every `j` (at `j = 0` both give `x ^ 0`), with different
   stuck forms. Full completeness needs case trees on `j` (the `k`-th
   entry's value read at `j = k`, the rest at `j ≥ m`, and an η for a
   redundant case), so normalising instances inside the normaliser.
   Decision needed: completeness for `j` opaque (the widened models),
   or case trees. A fresh-label reading of `x ^ j` was tried and
   reverted as a hack.
3. **A `names`-aware `apply`.** An induction hypothesis under an opened
   binder concludes `subst ?σ (subst ⟦ · \ x ⟧ B)`, the goal
   `subst ⟦ · | G \ x | G[σ] ⟧ B`: they meet only at `?σ := ⟦ x | σ ⟧`,
   which unification cannot find (it is the goal's adjustment divided
   by the opening, which is invertible). Today the user gives
   `⟦ x | σ ⟧` and then `names in IH; names; apply IH` needs no cast;
   the examples still use `sconv`/`conv` casts (next section). Autosubst
   does not meet this, because its rules keep the body unopened.
4. **Renamings first-class** (done, but for a proof of completeness).
   `renaming N M` is `adj noterm N M`; the operations are the forms;
   `to_adj`, `rename`, `rename_on` are abbreviations for `pmap`,
   `subst` and `subst_on` at it. `names` reads them with no pass of
   their own (a mapped atom is now the same atom wherever it occurs,
   `Names.reify_pmap`) and shows a node over renaming atoms as
   `rename R t`. RN 1.35 + 1.33 s against RA 1.30 + 1.20 s at n = 240
   (before: 3.8 + 1.7 s). Left:
   - *Completeness.* No proof. `tests/renaming/run.sh` tests it at
     random (about 3,100 goals over five seeds so far, all proved). A
     proof needs a separation lemma: distinct normal words are told
     apart by some instantiation of the atoms by renamings (each atom
     sending what it reads to labels fresh for the goal).
   - *An equation between bare adjustments with `to_adj`.* `names`
     reads `to_adj` inside terms but leaves
     `to_adj ⟦ · | r ⟧ = ⟦ · | to_adj r ⟧` as it is; the display step
     works around it by proving the equation of whole nodes.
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
    depth. `NbE.v` proves it for its syntax (`subst_seq`, six lines).
    Where it is needed: weakening a closure, whose meaning is
    `tlam (subst ⟦ · | esub ρ ⟧ b)`, `names` leaves
    `tlam (subst ⟦ · | ⟦ \ x as _ ⟧ ⨾ esub (ewk x ρ) ⟧ b) =
    subst ⟦ \ x as _ ⟧ (tlam (subst ⟦ · | esub ρ ⟧ b))`: `esub (ewk x ρ)`
    is opaque, and a lemma by induction on `ρ` has to relate it to
    `esub ρ`. Stated as `esub (ewk x ρ) = ⟦ x | esub ρ ⟧` it is false:
    at `·` the left gives `Bind (subst ⟦ \ x as _ ⟧ q) ⟦⟧`, the right
    `Bind q ⟦ \ x as _ ⟧`, different data. Inside a term `names` does
    identify the two (one level down it leaves
    `⟦ ·; · := (quote d)⟨ \ x as _ ⟩ | … ⟧` on both sides), but the
    lemma's statement is not inside a term, so it is stated at every
    variable.
    The equation depends on what consumes the adjustments and what it
    does with a `Bind`: `subst` substitutes the payload, and `names`
    knows it. Here the consumer is `subst` again (through `quote`), and
    `esub (ewk x ρ)` holds `quote (dwk x d)` where `⟦ \ x as _ ⟧ ⨾ esub ρ`
    holds `quote d` with a pending weakening: `quote ∘ dwk` is a function
    that does a substitution, and the induction hypothesis
    `quote (dwk x d) = subst ⟦ \ x as _ ⟧ (quote d)` says so. Wanted: a way
    to tell `names` that, so it can relate the two as substitutions.
    Possibly: equality as substitutions (`seq` here, the library's
    `srel` at `eq`) decided by `names` with payloads pushed into their
    terms, with hypotheses `seq σ τ` usable under the forms (lifting,
    composition), and `subst_ext` to use one under `subst`.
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

16. **NbE proper, and `NbE.v` as the definitional interpreter.**
    `NbE.v` is an environment-and-closure interpreter with a read-back:
    the interpreter is most of it. NbE proper evaluates into Rocq's own
    functions, Kripke-style (a function type's meaning quantifies over
    renamings), and reifies at each type: typed STLC, its normal forms
    and soundness. It is the natural user of first-class renamings
    (item 4). The present file is then the definitional interpreter,
    renamed.
16a. **Environments of a library structure in a value type.** A closure
    cannot hold a context, a telescope or an adjustment of values: each
    is a record with a canonicity proof that reads the data
    (`vok : Is_true_s (vokb vtree)`), and a nested inductive may not
    occur in such a field. The raw tree under `vmap` nests, as do lists
    and functions `var N -> dom`. The proofs are already in `SProp`; the
    sort does not matter. The checker rejects any mention of the nested
    type inside the proof's type, also through an `SProp` inductive
    predicate (its indices mention the element type) or a
    value-reading function parameter (`vdefb`). What nests: a proof
    about a shape free of the element type, with the values in a family
    indexed by that shape (`{ sh : S; ok : Is_true_s (okb sh); vs :
    vals D sh }`), so non-default entries are non-default by
    construction. Options: that split representation, or a raw form
    with the canonicity stated apart.
17. **Casts after induction hypotheses**: the examples use `sconv`,
    `conv`, `refine (… _ _)` and `same_form` where
    `specialize (IH … ⟦ x | σ ⟧); names in IH; names; apply IH` now
    works without a cast (item 3).
18. **Closed induction elsewhere**: once item 12 is done, `FSubPure.v`
    with a derived `ty_cind`, and the other inductions on types through
    every renaming (`FSubSub.trans_ren` at scope `N`).
19. **Examples use only standard and library tactics** (done for
    `Graded.v`, which had its own derivation tactic); keep it so.
