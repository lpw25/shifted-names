# What is still to do

Every piece of work that has been deferred, found missing, or proposed
and not yet done, in one place. Each item says where it came from and
where it is described at more length. Items marked **(design)** change
the library's design and are to be agreed before they are started.

## `names`

1. **Usage-vector sums with one atom and different tails.** `vconds`
   expands each monomial of one atom to all of that atom's tails, which
   is superlinear when the tails differ (US and UX are otherwise
   n log n). [contexts.md, Scaling](contexts.md#scaling).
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
   - *Completeness.* No proof. `tests/renaming/run.sh` tests it at
     random (about 3,100 goals over five seeds so far, all proved). A
     proof needs a separation lemma: distinct normal words are told
     apart by some instantiation of the atoms by renamings (each atom
     sending what it reads to labels fresh for the goal).
   - *An equation between bare adjustments with `to_adj`.* `names`
     reads `to_adj` inside terms but leaves
     `to_adj ⟦ · | r ⟧ = ⟦ · | to_adj r ⟧` as it is; the display step
     works around it by proving the equation of whole nodes.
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
   the quantifiers of `H` when the nodes mention them.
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
