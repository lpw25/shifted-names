# Sorts of variable: the one-sort core (design)

The library's design for syntaxes with any number of sorts of variable
(types and terms in System F, regions, values and computations, …). A
substitution acts on **one** sort, its *active* sort; every other sort is
passive (left alone) or shifted (its variables moved out, for weakening in
the same pass). The files, in order:

- `Core/Single.v`: scopes, families, substitutions (`sub`), and what a
  user's function uses (`at_var`, `up`, `on`, `as_fam`);
- `Core/SingleLaws.v`: the laws of a user's function (`kl_laws`), proved by
  `kleisli_laws`, and their corollaries;
- `Core/SingleSubst.v`, `SingleSubstLaws.v`, `SingleComp.v`,
  `SingleWeak.v`, `SingleCommute.v`, `SingleEmpty.v`: substitution by an
  adjustment (`asub`, `gsub`) and its laws;
- `Core/SingleNamesLaws.v`: the laws `names` takes (`SubstLaw`,
  `FamLaw`);
- `Core/SingleNames.v`: `names` on it (the hooks), and the classes `Syn`
  and `FamKl` it finds the laws by.

The examples are `Lambda.v`, `STLC.v`, `SystemF.v`, `Regions.v` (three
sorts: regions, types over regions, terms over both) and `CBPV.v`
(mutually inductive families); `Tests/SingleTests.v` and
`Tests/SingleSubstTests.v` build substitutions by hand and state the laws
directly.

## What the user writes

Their own curried families with plain constructors, the families' sorts,
and one Kleisli function per family. System F:

```coq
Definition ty_s : fam 2 := mkfam [0] ty.        (* types: sort 0 *)
Definition tm_s : fam 2 := mkfam [0; 1] tm.     (* terms: sorts 0 and 1 *)
Definition sysF := [ty_s; tm_s].                (* sort i's own family *)

Fixpoint kl_tm [g K L] (f : sub sysF tm_s g K L) (t : tm @ K) : tm @ L :=
  match t with
  | tmvar v => at_var 1 f tmvar v
  | lam A u => lam (on f kl_ty A) (kl_tm (up 1 f) u)
  | app t u => app (kl_tm f t) (kl_tm f u)
  | tlam u => tlam (kl_tm (up 0 f) u)
  | tapp t A => tapp (kl_tm f t) (on f kl_ty A)
  end.
```

- `at_var i f c v`: the variable case, `i` the variable's sort among the
  family's, `c` its constructor;
- `up i f`: under a binder of the family's `i`th sort;
- `on f kl A`: a subterm of a family inside, by its function along `f`
  narrowed to its sorts; when all of those are passive, `A` itself, so a
  term substitution does not visit the types in a term;
- `as_fam F f`: `f` at another family with the same sorts, for mutually
  inductive families (CBPV's values and computations call each other's
  function with it).

Then the functions and constructors as tuples, the laws by one tactic
each (with the laws of the families inside in the context), and the
syntax's instance:

```coq
Definition ksF : klts sysF sysF := pair kl_ty (pair kl_tm tt).
Definition csF : ctors sysF 0 := … (fun K v => tyvar v) … (fun K v => tmvar v) ….

Lemma ty_laws : kl_laws sysF ksF csF ty_s kl_ty.
Proof. kleisli_laws. Qed.
Lemma tm_laws : kl_laws sysF ksF csF tm_s kl_tm.
Proof. pose proof ty_laws. kleisli_laws. Qed.

#[export] Instance sysF_syn : Syn sysF ksF csF.
Proof. pose proof ty_laws; pose proof tm_laws; kleisli_syntax. Qed.
```

A family that is no sort's own (CBPV's computations) declares its laws as
a `FamKl` instance. Mutually recursive functions prove their laws together
by the combined induction scheme (`CBPV.v`, `vc_id` and `vc_sq`, one line
each).

Substitutions are notations over `gsub` (below), one per sort and
family:

```coq
Notation "t {{ a }}" := (kl_tm (gsub sysF 0 stt (pair 0 tt) csF kl_ty (a : adj ty _ _) tm_s (pair 0 (pair _ tt))) t : tm _ _).
Notation "t [[ a ]]" := (kl_tm (gsub sysF 1 stt (pair _ (pair 0 tt)) csF kl_tm (a : adj (tm _) _ _) tm_s (pair 0 (pair 0 tt))) t : tm _ _).
```

The order of the sorts is immaterial: nothing assumes a sort's variables
come before or after another's.

## Scopes, families and substitutions

The scopes of `n` sorts are a vector `vec n` (nested pairs); a family is
its *mask* (which sorts it has) and its type, curried over its own sorts
(`F @ K`, `K : vec (cnt mask n)`). `mkfam [0; 1] tm` computes the mask
from the indices.

A substitution `sub sig F g K L` takes `F` at `K` to `F` at `L`, active on
sort `g`. It is a record:

- `sS`: a mode for each sort, `Act` (only `g`), `Pas` or `Shf`;
- `sB`, `sM`: the bases, the scopes of all the sorts where it starts;
- `sp`: its part, what `g`'s variables become (terms of `g`'s family, at
  every descent);
- `sx`: the descent from the bases to `K` and `L`, one step per sort of
  `F` (`act`/`pas`/`shf` of an `ext`, the binders crossed);
- `sok`: that only `g` is active.

`up` extends one sort's step; `at_var` reads the variable's sort's step:
active, the part; passive, the variable; shifted, the variable moved out
by `M - B` past the binders crossed (`shc`). `on` narrows the descent to a
family's sorts (`nar`) and cuts when they are all passive.

## Laws

A function's laws (`kl_laws sig ks cs F k`) are two, stated over *raw*
substitutions (`raw g`: the record without the descent, `rsub r x` with
it):

- `kl_id`: along a substitution passive on all `F`'s sorts, the function
  is the identity;
- `kl_sq`: the square. Two pairs of substitutions agreeing on every
  variable of `F`'s sorts (`sq_rel`: the variable's image under one pair
  is its image under the other) agree on every term.

`kleisli_laws` proves both by induction on the term: each case is the
induction hypothesis, a variable (`sq_rel` itself, or the passive case),
a family inside (`on_id`, `on_sq`, from that family's laws), or the same
on both sides. `kleisli_vars` proves that each function on its variable
constructor is the variable case, by computation.

From the square: two substitutions agreeing on variables agree on terms
(`kl_eq`), and one then another is a third when it is on variables
(`kl_comp`). Every law below is one of these, at variables.

## Substitution by an adjustment

`asub sig gi Ht Bo cs kl a F` is substitution of sort `gi` by the
adjustment `a`, on any family `F`: its part is the adjustment's morphism
(`amorph`, the generic `gtop` of `GApply.v`), its other sorts passive.
Its payloads are terms of `gi`'s family at scopes `Bo` (`pterm`): each
payload is substituted by its own adjustment there, the other sorts
shifted out to where it is used (`nsub`, all at once).

`gsub sig gi Ht Bi cs kl a G KG` is the same, written for the user: `Bi`
the payloads' scopes of `gi`'s family's sorts, `KG` the scopes of `G`'s
other sorts (`rgen` the descent between them). The user's notations are
`gsub`, and so is everything `names` shows.

The laws (`theories/Core/Single*.v`):

- identity: `asub_id` (`a` the identity);
- under a binder of `gi`: the lifted adjustment (`asub_lift`);
- under a binder of another sort: the payloads weakened past it, one pass
  of their family's function with every sort shifted (`wkp`;
  `asub_other`);
- composition: `asub_comp`;
- commuting: a substitution `b` of sort `gj` after one of `gi`, when
  `gj`'s payloads have no `gi`, is `b` first, then `a` with `b` on its
  payloads (`asub_commute`; `bmap`, which is `b`'s own substitution when
  `a`'s payloads are at `b`'s scope, `bmap_asub`);
- along any descent: the substitution at the root, `a` lifted past the
  sort's binders crossed and its payloads weakened past the others'
  (`asub_liftn`, `asub_empty`); weakening past one binder of sort `j` is
  `j`'s substitution by `⟦ \ · as _ ⟧` (`wkp_shift1`), past several, those
  one after another (`wkp_comp`).

`SingleNamesLaws.v` gives the laws `names` takes: `subst_law` (`SubstLaw`:
variables, related adjustments, identity, composition) for `gi`'s own
family at `Bo`, and `gfam_law` (`FamLaw`) for any other family by `gsub`.
The relations `names` uses are justified by showing that each step keeps
the term a well-scoped result gives (`rv_le`), with a payload at depth `d`
its substitution then a shift (`lroot`).

## `names`

`SingleNames.v` sets `names`'s hooks; `names` itself (`Names.v`) is
unchanged. Before `names` normalises:

1. **Emptying.** What `cbn` leaves under binders, the user's function
   along `up`s of a `gsub` (or the record `on` computes to, or the
   adjustment's morphism at a variable), is written as the substitution
   at the root, with `asub_liftn` or `asub_empty`, the weakening shown as
   per-sort substitutions by a shift: under a type binder, a term
   substitution's payloads are `(fun k u => u {{ ⟦ \ · as _ ⟧ }}) <$> a`.
   The binders crossed are read from the scopes, which `cbn` leaves
   written out. At the root it is by conversion.
2. **Commuting.** A substitution of `gj` outside one of `gi`, when `gj`'s
   payloads have no `gi` and `gi`'s payloads are at `b`'s scope, goes
   inside, `a`'s payloads mapped by `b` (`asub_commute`, `bmap_asub`):
   `t [[a]] {{b}} = t {{b}} [[ (fun k u => u {{ b }}) <$> a ]]`.
3. **Nodes.** Each `gsub` application is a node by conversion: of
   `subst_law` when the function is the substituted sort's own, of
   `gfam_law` otherwise. The laws are found by instance search (`Syn`,
   once per syntax in a pass; `FamKl` for a family no sort's own).
4. After `names`, the nodes are written back as `gsub` applications, with
   the user's functions and families.

The hooks find substitutions with the matcher (`Pattern.matches_subterm`,
`Std.change` with a pattern), not with Ltac2 traversals: a goal is mostly
labels, and an Ltac2 traversal costs microseconds a node. `pmap h a` is
read by the reification hook (from the old `PMap.v`): `a` reified on its
own, its terms mapped.

What `names` does not do on this core: commute a substitution whose
payloads are not at the other's scope, or one whose sort the other's
payloads do not have (both left as they are).

## Costs

**`names`** (tactic + `Qed`, `tests/bench/names`), against the multi-sort
layer this replaces (`docs/names.md`): SN 100 1.1 + 0.4 s (0.64 + 0.18),
MO 20 1.0 + 0.1 s (0.77 + 0.07), MV 20 1.7 + 0.6 s (0.98 + 0.39), VT 300
0.75 + 0.5 s, PN 20 0.36 + 0.45 s. The hooks are 0.3 s of SN 100; the
rest is the normaliser and the kernel working on the nodes, which it
converts to their laws through the descents (`gsub` against the law's
`asub`). The examples compile in 1.6–4.6 s each.

**Extracted code** (`tests/bench/run.sh`), against the same:

| | multi-sort layer | one-sort core |
|---|---|---|
| open/close 400 binders | 0.15 s | 0.25 s |
| compose 200 singletons | 2.6 s | 2.5 s |
| compose 200 renamings | 4.3 s | 4.1 s |
| 200 substitutions one by one | 0.011 s | 0.018 s |
| normalise mult 30 30 | 0.004 s | 0.009 s |
| normalise mult 30 30 (de Bruijn) | 0.002 s | 0.007 s |

A traversal carries the scope vectors a user's function takes and
updates them at each binder; a family stores its mask (`mkfam` computes
it once) and a step's scopes are erased (`Extraction.v`), but the
vectors are not. Composition, which is the adjustments' own, is the same.
