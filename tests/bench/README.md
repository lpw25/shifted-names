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
`a ⨾ ⟦ xᵢ as a; xᵢ₊₁ as a \ xᵢ₊₁ as a ⟧`, retargets all `i` entries (each sends its variable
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

Where the time of a file goes:

- `rocq compile -time` gives each sentence's time, and
  `rocq compile -profile out.json` the time by component (pretyping,
  kernel, `close_proof`).
- `Ltac2 Set Names.names_timing := true.` at the top of a file (after
  `From Ltac2 Require Ltac2. From ShiftedNames.Core Require Names.`)
  makes each `names` print the time of its phases (`norm`, its `read`,
  `groups`, `flush`, and `apply`, `post`, `refold`).
- `Set Ltac Profiling.` and `Show Ltac Profile.` time Ltac1 tactics
  such as `lawful`.
- `perf` works when called directly, as
  `/usr/lib/linux-tools-*/perf record --call-graph dwarf -- rocq compile …`
  (the `perf` wrapper refuses a kernel it does not know); OCaml frames
  name the Rocq function, though not the Ltac2 one.

In the examples, most of the time is the user's tactics (`cbn`, `apply`,
`exact` elaborated in Ltac2) and the kernel at `Qed`.  The largest
single cost was `lawful`'s `f_equal`, which runs `congruence` on what it
leaves: a congruence step of its own (`kl_congr_step`) took Regions'
`lawful` and `Qed` from 1.55 s to 0.55 s.  In `names`, the quotations
it elaborates and the types it asks for cost little; the most is
reading a stack of substitutions of several sorts (`sort_at`, the `up`
case of `empty_form`, some 40 ms a call in Regions).

# Timing the instances

`instances/run.sh S FAM R n...` times declaring a syntax's instances
from its laws (`Instance … := lawful_subst laws.`, `lawful_subst_on`),
then elaborating statements that use them. The syntax
(`instances/gen.py`) has `S` sorts in a chain, sort `i`'s family having
the scopes of sorts `0..i` (System F is `S = 2`). Each of `R`
definitions applies `n` substitutions to a variable: `OWN` the last
sort's own (`Subst`), `ON` sort 0's in the last sort's family
(`SubstOn`), `MIX` the two alternating. It prints the median
milliseconds per instance declared, then per substitution.

## Figures

`run.sh S FAM 5 40` (the timer counts whole milliseconds, so the
declarations' figures are coarse):

| | ms per instance declared | ms per substitution |
|---|---|---|
| `S=1 OWN` | 2 | 0.20 |
| `S=2 OWN` | 3 | 0.23 |
| `S=2 ON` | 3 | 0.28 |
| `S=3 OWN` | 6 | 0.25 |
| `S=3 ON` | 6 | 0.63 |
| `S=3 MIX` | 6 | 0.25 |
| `S=4 OWN` | 14 | 0.25 |
| `S=4 ON` | 14 | 0.75 |

An instance is derived once, when it is declared: a hint (`Hint Extern`
on `SubstFrom`, `SubstOnFrom`, `SubstOnFamFrom` in `Core/SingleNames.v`)
runs the Ltac2 derivation with the laws known, reading the syntax, the
sort and the scopes off the laws' and the instance's types. A statement
then finds the declared instance by an ordinary type class search, as
it would one written by hand.
