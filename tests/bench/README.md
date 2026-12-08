# Timing the extracted substitution

`run.sh [depth] [width] [church]` extracts the λ example's substitution
(`LambdaBench.v`) and times, in OCaml:

- opening every binder of `λ^depth. body` with a name and closing it again;
- instantiating the outermost binder of that term, under the rest;
- composing `width` singleton substitutions `⟦ x := u ⟧`, and `width`
  renamings in a chain, and applying them to a term of `width` names;
- the same substitutions applied one by one;
- normalising `mult c c` on Church numerals with a locally nameless
  normal-order normaliser (binders opened with fresh names, redexes
  instantiated).

## Figures

`run.sh d w c` for four sizes (seconds; the four columns are
`100 50 10`, `200 100 15`, `400 200 20`, `800 400 30`):

| workload | | | | |
|---|---|---|---|---|
| open/close `d` binders | 0.012 | 0.037 | 0.119 | 0.540 |
| instantiate under `d` binders | 0.000 | 0.000 | 0.000 | 0.000 |
| compose `w` singletons | 0.075 | 0.360 | 1.79 | 8.95 |
| apply the `w`-entry substitution | 0.000 | 0.000 | 0.000 | 0.001 |
| compose `w` renamings in a chain | 0.185 | 0.751 | 3.91 | 17.5 |
| apply the chain | 0.000 | 0.000 | 0.001 | 0.001 |
| `w` substitutions one by one | 0.000 | 0.002 | 0.006 | 0.027 |
| normalise `mult c c` (named / de Bruijn) | 0.000 / 0.000 | 0.001 / 0.000 | 0.001 / 0.001 | 0.003 / 0.003 |

Opening and closing every binder is quadratic in `d`, as it must be
(each opening walks the rest of the term). Applying substitutions and
normalising cost next to nothing.

Composition is the slow part. Each step of building the `w` singletons,
`⟦ xᵢ := u ⟧ ⨾ a`, visits the new entry's payload and so finishes the
composite over all of `a`'s `i` entries (the known cost in
`docs/design.md`, "Costs"): the step takes time linear in `i`, about
0.1 ms per entry at `i = 350`, hence `w²` overall. A step of the chain,
`a ⨾ ⟦ xᵢ as xᵢ₊₁ ⟧`, retargets all `i` entries (each sends its variable
to `xᵢ`), so it is linear in `i` too, at about 0.2 ms per entry. In both, most
of the time goes on count-map merges (`Trie.mmerge`) in the lazy lifts
of entries read back (`aget`, `klift`) and in `eunshift`. A label's
trie key was also rebuilt from its string at every use (a quarter of
the singletons' time); the extracted `string_key` now keeps the last keys
in a small cache, which took 400 singletons from 10.8 s to 8.95 s.

# Timing `names`

`names/run.sh FAMILY N...` times `names` (tactic, then `Qed`) on
generated goals; `docs/names.md` describes the families and has the
current figures.

# Timing the instance search

`search/run.sh S FAM R n...` times elaborating statements whose
substitutions' instances are derived by type class search from the
syntax's laws, against the same statements with every instance named
(`Instance … := _.`). The syntax (`search/gen.py`) has `S` sorts in a
chain, sort `i`'s family having the scopes of sorts `0..i` (System F is
`S = 2`). Each of `R` definitions applies `n` substitutions to a
variable: `OWN` the last sort's own (`Subst`), `ON` sort 0's in the last
sort's family (`SubstOn`, which also finds sort 0's `Subst`), `MIX` the
two alternating. It prints the median milliseconds per substitution.

## Figures

`run.sh S FAM 5 160`, milliseconds per substitution (median of three
runs), the instances named, and found by search before and after the
derivation was made leaner:

| | named | searched, before | searched |
|---|---|---|---|
| `S=1 OWN` | 0.11 | 1.14 | 0.73 |
| `S=2 OWN` | 0.19 | 1.23 | 0.99 |
| `S=2 ON` | 0.30 | 2.56 | 1.79 |
| `S=3 OWN` | 0.16 | 1.82 | 1.18 |
| `S=3 ON` | 0.44 | 2.88 | 2.21 |
| `S=3 MIX` | 0.31 | 2.67 | 1.62 |
| `S=4 OWN` | 0.16 | 2.61 | 1.44 |
| `S=4 ON` | 0.49 | 3.74 | 2.60 |

The cost is per substitution, the same at `n = 10, 40, 160`: each
occurrence runs its own search, and type class resolution keeps nothing
from one search to the next (nor can Ltac2, which has no state between
commands). It grows with the number of sorts. The kernel's check of
the definitions is negligible: the time is elaboration.

A search is a hint running Ltac2 (`derive_subst`, `derive_subst_on` in
`Core/SingleNames.v`). Running a hint costs little: one that returns a
fixed term takes 0.14 ms a search, a named instance 0.12. What costs is
the work in it, which the Ltac2 interpreter makes dear: a few
microseconds for each call, a list or array built, a term node made,
and more in a statement's elaboration than alone. So the derivation
does as little in Ltac2 as it can: it finds the syntax (a search for
`Syn`, the one declared last tried first), the sort by the family's
head, and leaves the rest (the scopes, the shared ones, the user's
variable constructor, the checks of the family's arguments) to one
reduction, which runs natively. In a statement (`S = 3`, `OWN`), the
search for `Syn` is still about 0.45 ms of the 1.2 and the reduction
0.5.
