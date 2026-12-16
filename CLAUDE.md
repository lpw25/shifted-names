# Rules for work on this repository

Standing decisions of the library's author. Read before proposing designs.

## `names`
- `names` never pushes a substitution through a constructor itself
  (that is the user's `cbn`), and no tactic built on it should either.
- Ltac2 only; no `cbn`, `lazy`, `hnf` or `cbv` on the goal; no
  unification in the atom table; no setoid rewriting; no plugins; no
  hooks (`Ltac2 mutable`/`Ltac2 Set`).
- `names` must stay fast and fully proved: no regressions on the
  `names` benchmarks (`tests/bench/names`); measure with `Optimize Heap`
  before each timing, alternating base and new runs, or callgrind.

## Proofs and design
- Axiom-free: no funext, propext, `Admitted`, `admit` or `Axiom`.
- Casts and transports are a smell: minimise what users write.
- Ordinary Rocq definitions, no special notations except `r ∷ Δ ⇒ Δ'`
  and the existing context forms. No functors. The order of sorts is
  immaterial. `same_form` stays in tests only.
- Examples must not define their own tactics.
- Tactics solve only what has a unique solution; they do not pick a
  canonical one among several.
- Major design changes go past the author first.

## Process
- Remaining work is recorded in `docs/todo.md`, done items removed.
