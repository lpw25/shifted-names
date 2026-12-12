# Shifted names

A Rocq library for name binding that combines locally nameless binders with
free names that carry a *shift index* (`x₍ᵢ₎` is "the `x` that is `i` binders
of `x` further out"), so that opening a binder never needs a freshness side
condition.

- [`docs/design-history.md`](docs/design-history.md) traces how the design
  evolved across the branches of this repository (and its use in an OCaml
  effect system).
- [`docs/design.md`](docs/design.md) describes the current
  design: the substitution interface, the representation of adjustments,
  composition and the costs of the operations.
- [`docs/implementation-plan.md`](docs/implementation-plan.md) is the
  overall plan, including the later stages (context form, normaliser).
- [`docs/todo.md`](docs/todo.md) lists everything still to do.

## Layout

- `theories/Core/`: the internal, unindexed core, then the public layer:
  - `Trie.v`: canonical binary tries (Appel & Leroy), with extensionality.
  - `Counts.v`, `Based.v`: weakening counts (canonical count maps) and
    elements stored relative to a base.
  - `Skew.v`, `ATrie.v`: skew-binary sequences and label tries whose nodes
    carry weakening counts; `Prune.v`: maps over them that move a subtree
    by its counts alone when the function is a pure shift there.
  - `Repr.v`: the representation of adjustments (per-label targets naming
    output variables directly, weakenings applied lazily through counts),
    its meaning `napply` and its normal form; `Point.v`: identity, weaken,
    extend and lift; `Deep.v`: deep well-formedness as a structural check.
  - `Compose.v`: pruned eager composition and its correctness.
  - `Lookup.v`: lookups with continuations, used by substitution.
  - `Label.v`, `Var.v`: labels with trie keys, variables.
  - `Strict.v`: booleans as strict propositions.
  - `Adjustment.v`: raw adjustments `radj T`, records with an SProp proof of
    deep well-formedness so equality is Leibniz: `rapply`,
    `rextensionality` and the constructors (`ridentity`, `rcompose`,
    `rpush_inner`, `rpush_outer`, `rlift`).  Raw names carry an `r` prefix;
    the indexed layer takes the plain names.
  - `Laws.v`: the equational laws of the raw constructors.
  - `Scoped.v`: scoping of adjustments (from `N` to `M` bound variables),
    checked on the data, with preservation by every constructor.
  - `Indexed.v`: the public indexed types `adj T N M`, `var`, `padj`,
    `target`; context forms (`⟦ a as x | Γ \ b as x | Γ[σ] ⟧`, short
    `⟦ · | σ ⟧`), composition `⨾` (diagrammatic order), and their laws.
  - `Normalise.v`: label expressions, the known order, and the expressions
    the tactic reifies goals into, with their meaning.
  - `HNorm.v`, `CNorm.v`, `Comp.v`, `CSound.v`, `CComplete.v`,
    `HRefine.v`, `KnownOrder.v`, `HConcrete.v`: the normaliser and its
    proofs (`docs/comprehension.md`, `docs/hnorm.md`); `RenComplete.v`,
    `RenScoped.v`: its completeness for renamings, raw and scoped.
  - `Names.v`, `NamesLaws.v`: the steps of the `names` tactic, which
    rewrites adjustments to their normal forms, shown as context forms,
    and the laws its proofs use; the tactic itself is defined in
    `NamesTac.v`, from the passes of the files it imports, and a
    development gets it by importing `NamesTac` (which exports
    `SingleNames`).
  - `GApply.v`, `GPMap.v`: an adjustment's morphism, generic in the
    syntax, and maps over an adjustment's payloads.
  - `Single.v` and `Single*.v`: syntaxes with any number of sorts of
    variable, a substitution acting on one sort; the user's Kleisli
    functions and their laws (`SingleLaws.v`), substitution by an
    adjustment and its laws, and `names`'s passes on it (`SingleNames.v`).  See
    `docs/sorts.md`.
  - `VMap.v`, `Tele.v`, `Context.v`, `TeleRel.v`: contexts, unordered
    (finite maps keyed by labels) and telescopes (entries with delayed
    weakenings), and the relation an adjustment makes between two of
    them, with its lemmas (`twf`: well-formed telescopes); `ScopedRel.v`:
    two substitutions related pointwise, under binders; `Usage.v`: usage vectors over a partially
    ordered semiring, linear maps and environments, images of vectors
    and rule descriptions (Wood and Atkey); `UsageRen.v`: a renaming's
    linear map (contraction, weakening).
    See `docs/contexts.md`.
- `theories/Examples/Lambda.v`: the λ-calculus as a client of the library;
  `STLC.v`: its simply typed version, weakening and the substitution
  lemma; `SystemF.v`: System F's types and terms, with type substitution
  in both (`tsubst a t` in terms) and term substitution in terms, under
  type binders too, and commuting; `SystemFTyping.v`: its typing, with
  type and term contexts (`ctx_subst ρ Γ`), and the type and term
  substitution lemmas; `LambdaPi.v`: a dependent calculus on telescopes; `DTT.v`: the
  same with conversion, confluence, `⊢ Γ`, validity and subject reduction; `NbE.v`:
  normalisation by evaluation for STLC, into Rocq's functions over a Kripke
  model of renamings, its normal forms βη-convertible to the term (a Kripke
  logical relation); `Interp.v`: an environment-and-closure interpreter for
  the untyped calculus with a read-back, proved against substitution; `Linear.v`: a
  linear λ-calculus over any semiring of usages, STLC over the trivial one,
  and contraction;
  `Graded.v`: the graded calculus with `⊗`, `&`, `⊕`, `!r` and `1`, subject
  reduction, and concrete derivations typed with every split found;
  `QTT.v`: quantitative type theory, a dependent calculus with usages
  whose types are checked by a second judgement at usage 0;
  `Regions.v`: System F with regions
  (three sorts); `CBPV.v`: call-by-push-value (mutually inductive
  families).
- `theories/Extraction/Extraction.v`: extraction settings (Zarith numbers,
  native strings); `tests/extraction/run.sh` extracts the λ example,
  compiles it and runs a smoke test.
- `theories/Tests/`: executable tests.
- `src/`, `examples/`, `TyDE-2019/`: the original 2019 development, kept for
  reference.

## Building

Requires Rocq 9.2 with its stdlib (`opam install rocq-prover.9.2.0`, or
`scripts/install-rocq.sh` to build from source on Ubuntu). Then:

```bash
make
```
