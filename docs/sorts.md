# Sorts of variable: the one-sort core (design)

The library's design for syntaxes with any number of sorts of variable
(types and terms in System F, regions, values and computations, …). A
substitution acts on **one** sort, its *active* sort; every other sort is
passive (left alone) or shifted (its variables moved out, for weakening in
the same pass). The files, in order:

- `Core/Single.v`: scopes, families, substitutions (`sub`), and what a
  user's function uses (`at_var`, `up`, `on`);
- `Core/SingleLaws.v`: the laws of a user's function (`kl_laws`), proved by
  `kleisli_laws`, and their corollaries;
- `Core/SingleSubst.v`, `SingleSubstLaws.v`, `SingleComp.v`,
  `SingleWeak.v`, `SingleCommute.v`, `SingleEmpty.v`: substitution by an
  adjustment (`asub`, `gsub`) and its laws;
- `Core/SingleNamesLaws.v`: the laws `names` takes (`SubstLaw`,
  `FamLaw`);
- `Core/SingleNames.v`: `names` (its passes for the core around `Names.v`'s
  steps), the syntax's laws `Lawful`, and the substitution instances
  built from them (`lawful_subst`, `lawful_subst_on`).

The examples are `Lambda.v`, `STLC.v`, `SystemF.v` (with its typing in
`SystemFTyping.v`), `Regions.v` (three
sorts: regions, types over regions, terms over both) and `CBPV.v`
(mutually inductive families); `Tests/SingleTests.v` and
`Tests/SingleSubstTests.v` build substitutions by hand and state the laws
directly.

## What the user writes

Ordinary Rocq: their own curried families with plain constructors, the
syntax (its families with their sorts' numbers, sort `i`'s own family
`i`th), and one Kleisli function per family. System F:

```coq
Definition sysF : syntax 2 := [Fam [0] ty; Fam [0; 1] tm].
  (* types: sort 0's scope; terms: sort 0's then sort 1's *)

Fixpoint kl_tm [g K L] (f : sub sysF 1 g K L) (t : tm @ K) : tm @ L :=
  match t with
  | tmvar v => at_var 1 f tmvar v
  | lam A u => lam (on f kl_ty A) (kl_tm (up 1 f) u)
  | app t u => app (kl_tm f t) (kl_tm f u)
  | tlam u => tlam (kl_tm (up 0 f) u)
  | tapp t A => tapp (kl_tm f t) (on f kl_ty A)
  end.
```

- `sub sysF i`: the substitutions of the syntax's `i`th family's terms
  (`subf sysF F` for a family `F` not in the list);
- `at_var i f c v`: the variable case, `i` the variable's sort among the
  family's, `c` its constructor. The sort's number among all the sorts
  is computed as the function is elaborated, so the function holds a
  numeral (computed from `f` at each variable, it cost `cbn` the size of
  the substitution there: MV 20's `cbn` was 0.5 s);
- `up i f`: under a binder of the family's `i`th sort;
- `on f kl A`: a subterm of a family inside, by its function along `f`
  narrowed to its sorts; when all of those are passive, `A` itself, so a
  term substitution does not visit the types in a term;
- nothing for a family with the same sorts: mutually inductive
  families (CBPV's values and computations) pass `f` to each other's
  function as it is, since substitutions are keyed on the sorts (below).

Then the syntax's laws, a lemma: of its functions and its variables'
constructors, each an ordinary tuple in the sorts' order (one sort: the
function and the constructor alone):

```coq
Lemma sysF_laws : Lawful sysF (kl_ty, kl_tm) (@tyvar, @tmvar).
Proof. lawful. Qed.
```

`lawful` proves each family's laws in turn (`kleisli_laws`, by
induction on the term), each in the context of the later families'
proofs, then the syntax's. Mutually recursive functions prove their
laws together by the combined induction scheme (`CBPV.v`, `vc_id` and
`vc_sq`, one line each) and give them to `lawful` in the context.

Each substitution's instance is then that lemma given to a function:

```coq
#[export] Instance ty_subst : Subst ty _ := lawful_subst sysF_laws.
#[export] Instance tm_subst K : Subst (tm K) _ := lawful_subst sysF_laws.
#[export] Instance tm_tysubst N : SubstOn ty (fun K => tm K N) := lawful_subst_on sysF_laws.
```

`lawful_subst H` is a sort's substitution on its own family at the
other sorts' scopes (`ty`, `tm N`); `lawful_subst_on H`, a sort's
substitution on a family of the syntax with that sort's scope varying
(`fun N => tm N K`); `lawful_subst_on_fam H HG`, the same on a family
no sort's own (CBPV's computations), given its function's laws `HG`
(`Lemma comp_laws : kl_laws cbS kl_val (@vvar) comp_s kl_comp`). Which
sort, and at which scopes, is read off the instance's type when it is
declared (`Core/SingleNames.v`, *Instances from the syntax's laws*: a
hint for the class of the function's last, implicit, argument), and the
instance is the library's substitution of that sort (`lawful_subst_`,
`lawful_subst_on_`) with the user's variable constructor (`@tmvar N`).
That reading runs once, at the declaration; a use of the instance is a
use of a constant, its type the user's as declared.

The notations are short: `A [a]` is `subst a A`, `t {{ a }}` is
`subst_on a t`, and `a <&> {{ b }}` maps `b` over `a`'s payloads (`a`,
then `b` on its payloads, in sequence as `⨾` and postfix substitution
read). Parsing gives the family `T` of `subst_on` when its varying
index is not its last, with the other indices outside the binder
(`(fun K N => tm N K) _`): an index written inside it (`fun N => tm N _`)
could be taken for the varying one's variable when the two are equal.

```coq
Notation "A [ a ]" := (@subst ty _ _ _ _ a A).
Notation "t [[ a ]]" := (@subst (tm _) _ _ _ _ a t).
Notation "t {{ a }}" := (@subst_on ty _ _ ((fun K N => tm N K) _) _ _ _ a t).
Notation "a <&> {{ b }}" := (@pmap (tm _) (tm _) (fun k u => @subst_on ty _ _ (fun N => tm N k) _ _ _ b u) _ _ a).
```

Printing-only versions read the same forms, and what `cbn` leaves (the
user's function along `asub` and `gsub`) prints the same way:
`(tlam b) [[a]] = tlam (b [[ a <&> {{ ⟦ \ · as _ ⟧ }} ]])`. The user's
functions state their result at the scopes' first component
(`ty (first L)`), so a substitution needs no cast on its result.

The order of the sorts is immaterial: nothing assumes a sort's variables
come before or after another's.

## Scopes, families and substitutions

The scopes of `n` sorts are a vector `vec n` (nested pairs); a family is
its *mask* (which sorts it has) and its type, curried over its own sorts
(`F @ K`, `K : vec (cnt mask n)`). The user writes a family as
`Fam [0; 1] tm`, its sorts' indices and its type; the mask is computed
from the indices (`f_mask`), and the type, declared over as many scopes
as indices (`arity (length idx)`, so that `Fam` needs no `n` to
elaborate), is read at the mask's (`f_fam`).

A substitution `sub sig F g K L` takes `F` at `K` to `F` at `L`, active on
sort `g`. It is the record `subm sig (f_mask F) g K L`, keyed on `F`'s
mask, not `F`: nothing in it depends on more of `F` than its sorts, and
families with the same sorts (mutually inductive ones) then have the
same substitutions, with no conversion between them in the user's
functions or in what `cbn` leaves. The library's operations on
substitutions (`up`, `narrow`, `on`, `rsub`) take the mask, which is
inferred from `f`'s type where the family would not be.

A family is passed by reference (`fref n`): `Own i`, sort `i`'s, or
`Ext F`, a family no sort's own (`rfam sig r` the family). `sub sig i`
is `subm sig (f_mask (rfam sig (Own i)))`, `subf sig F` the same at
`Ext F`, and the operations that name a family (`narrow`, `on`,
`asub`, `gsub`) take a reference. A term then carries `Own 1` where it
would carry the family: `cbn` reduces `fnth sysF 1` to the literal
`Fam [0; 1] tm` wherever it is an argument, and the kernel types each
copy again (the template-polymorphic list of indices and the arity: about
40 µs a copy, against 2 µs for a constant), while a constructor
application stays as it is. The mask (`f_mask (rfam sysF (Own 1))`) is
still computed by `cbn`; only the arguments keep the reference. `on`
reads the reference off its function's type, which is why `subf sig F`
is by reference too: from `f_mask F` alone it could not.

The record:

- `sS`: a mode for each sort, `Act` (only `g`), `Pas` or `Shf`;
- `sB`, `sM`: the bases, the scopes of all the sorts where it starts;
- `sp`: its part, what `g`'s variables become (terms of `g`'s family, at
  every descent);
- `sx`: the descent from the bases to `K` and `L`, one step per sort of
  `F` (`act`/`pas`/`shf` of an `ext`, the binders crossed);
- `sok`: that only `g` is active.

`up` extends one sort's step, its scopes `upv i K` (sort `i`'s one more):
a constant, so that `K` is written once in its type (written out,
`upd i (S (get i K)) K` has `K` twice, and `k` nested `up`s had `cbn`
carry `2^k` copies: 23 s at 15 binders, 0.85 s with `upv`); `at_var`
reads the variable's sort's step:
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
adjustment `a`, on any family `F` (a reference): its part is the adjustment's morphism
(`amorph`, the generic `gtop` of `GApply.v`), its other sorts passive.
Its payloads are terms of `gi`'s family at scopes `Bo` (`pterm`): each
payload is substituted by its own adjustment there, the other sorts
shifted out to where it is used (`nsub`, all at once).

`gsub sig gi Ht Bi cs kl a G KG` is the same on a family `G` (a
reference) other than `gi`'s own: `Bi` the payloads' scopes of `gi`'s family's sorts, `KG` the
scopes of `G`'s other sorts (`rgen` the descent between them). The laws
are stated over `lsub` (the sort's function along `asub`, from the laws'
tuple) and `gfsub` (a family's along `gsub`); a notation's form is
theirs by unfolding them, and `names` reads it as a node with `asub` on
the sort's own family (with `gsub` there, the kernel had to compute both
descents to compare them, and with substitutions nested in payloads that
compounded: NS 8, 23 s of `Qed`).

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
  `a`'s payloads are at `b`'s scope, `bmap_asub`, and `b` lifted when they
  are past it, `bmap_liftn`); when neither's payloads have the other's
  sort, the two swap, neither changing the other's payloads
  (`asub_swap`);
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

`names` is defined in `SingleNames.v`: its own passes for the core around
`Names.v`'s steps, which use the core's laws directly (a node is written
back as the body of `lsub` or `gfsub`, with the user's functions and
family for the laws' tuple's and the syntax's, `user_funs`: the form
the notations print). When the goal holds none of the core's
substitutions (`asub`, `gsub`, `var_at`, `amorph`, `up`, `narrow`), these
passes are skipped: a few probes with the matcher, each ending at its
first match.

The normaliser reads the core's substitutions itself, in its own
traversal of the goal, through `SingleNames.read_sub` (a `Names.reader`):
at a subterm whose head is one of the core's, after a test of the head
and then of closedness, the reader gives the node and, for what `cbn`
leaves, the emptying lemma's proof, which the normaliser composes with
its own. Nothing is written in the goal before normalising: emptying,
commuting, the nodes and the at-a-family fix below are this reading.
On a syntax of one sort, it reads one substitution at a subterm, and
the normaliser reads the term under it next. On a syntax of several,
it reads the whole stack of substitutions at a subterm, each at the
root (1), sorted by the commuting laws (2: the stack's term sorted
first, then the outer substitution pushed in as far as it goes), with
one proof for the top (`f_equal` for what changed under a level,
`eq_trans` between steps, each stack they mention bound once by a `let`:
written out, the steps would repeat the stacks, which contain one
another); the normaliser is given the stack as it reads it, level by
level (`v_next`), so nothing is read twice.

The syntax's functions and constructors are tuples written in the
laws' statement (`Lawful sysF (kl_ty, kl_tm) (@tyvar, @tmvar)`), and the
proof has many copies of them: the kernel would type each again (its
entries' types, then the tuple's against `klts sig sig`), about a
millisecond a copy. For the pass they are bound once in the goal's
context at those types (`hoist_tuples`), the goal's copies and those
read off the instances (`inst_args`) written as the names, and the
names written back after.

1. **Emptying.** What `cbn` leaves under binders, the user's function
   along `up`s of a substitution (or along `narrow f`, which `on` leaves
   on a family inside), is
   written as the substitution at the root, with `asub_liftn` or
   `asub_empty`, the weakening shown as a map a sort, by its
   substitution by a shift: under a region binder and a type binder, a
   term substitution's payloads are
   `a <&> ⦃⦃ ⟦ \ · as _ ⟧ ⦄⦄ <&> {{ ⟦ \ · as _ ⟧ }}`. The binders crossed
   are read from the scopes, which `cbn` leaves written out.
2. **Commuting.** A substitution of `gj` outside one of `gi`, when `gj`'s
   payloads have no `gi`, goes inside, `a`'s payloads mapped by `b`
   (lifted when they are past `b`'s scope): `t [[a]] {{b}} =
   t {{b}} [[ a <&> {{ b }} ]]`. When neither's payloads have the other's
   sort, the lower sort goes inside, both unchanged. These are all the
   commutations the laws give: when each sort's payloads have the other's
   (dependent types), neither order has a law, and the two stay as
   written; two substitutions of one sort fuse.
3. **Nodes.** Each substitution application is a node by conversion: of
   `subst_law` on the sort's own family, of `gfam_law` on another. A
   variable, or `narrow f` with nothing crossed, is a
   node by conversion too, with no rewrite. A variable of a passive sort
   under its constructor, `(tmvar v) {{a}}`, is the variable itself at
   the new scope (the constructor read off the syntax's tuple), also by
   conversion. A function over a substitution built at another family
   with the same sorts (`kl_comp` over `cbn`'s `up 0 (asub … val_s)`,
   from a value's function) has the substitution rewritten, by
   conversion and before the emptying, at the function's family (its
   own in the syntax's tuple, else read off the function's type), which
   the node's laws are found by. The reader looks for that only when the
   first substitution's syntax has two families with the same sorts (a
   sort's function calls a family's no sort's own, or two sorts' own
   families alike), once per call.
   The laws are read off a sort's `Subst` instance, once per syntax
   in a pass;
   a family's no sort's own off its `SubstOn` instance.
   A node's terms are typed at the user's family (`tm`, `tm N`), not
   at the law's `pterm`, so that the kernel does not unfold `pterm` at
   each term of its adjustment.
4. After `names`, the nodes are written back as the user's
   substitutions: `subst a t` along the sort's `Subst` instance,
   `subst_on a t` along the family's `SubstOn` instance (the same
   syntax, functions and scopes, found by a search); a node with no
   instance as the user's function along `asub` or `gsub`. The law's variables (`tv`) are
   written with the user's constructor.

`names` reads `subst a t` and `subst_on a t` as the user's function
along `asub` or `gsub` that the instance unfolds to (once per instance
in a call), and the context library (`Context.v`, `Tele.v`) finds the
variables and the laws from `T`. `cbn` unfolds both to the same
function (`gfsub` is unfolded as soon as it is applied, even when the
function is stuck on its term).

The reader adds no traversal: the normaliser traverses the goal anyway
(skipping labels, which are most of a goal), and the reader costs it a
test of the head at each application, closedness only after. Before
the reader, each of these steps was a pass over the goal with the
matcher (`Std.change` with a pattern), each rewriting the goal for the
next. Written back by `names` in the notations'
form, nodes need no conversion after it; the law's variables are shown
with the user's constructor. `pmap h a` is read by
`reify_pmap` (from the old `PMap.v`): `a` reified on its own, its
terms mapped; maps over maps are fused for the reading, and each atom is
shown with the maps as written, `x <&> h₁ <&> h₂`, proved equal to the
fused map by `pmap_pmap`.

**What `cbn` leaves.** Only the substitution and the term (or variable)
are explicit, so what `cbn` leaves reads `kl (asub a) t` and
`kl_tm (gsub a) t` at subterms it cannot go into, `kl (up 0 (asub a)) b`
under binders, `kl_ty (narrow (gsub a)) A` for a family inside (what
`on` leaves), and `var_at (asub a) v` at a variable. A user's printing
notations over these show them in the syntax's own symbols, the same
ones as the substitutions as written: `Lambda.v` has `t [a]`, `⇑ a` for
`up 0 (asub a)`, and `v .[a]`, so `cbn` turns `(tlam b) [a]` into
`tlam (b [⇑a])`; `SystemF.v` and `Regions.v` add `↓ s` for `narrow s`
and `{{ a }}` for `gsub a` under binders (`t' [[⇑⇑{{a}}]]`); `CBPV.v`
adds each function along the other family's builder (`kl_comp` along
`asub`, `kl_val` along `gsub`), so a substitution passed between the
families prints the same at any depth (`vthunk (clam (cret (vthunk
(cret w [⇑a])))))`).

`cbn` stops at a variable's substitution, the
user's `at_var` (`var_at f v`): computing which sorts `f` acts
on goes through the descent's types, which cost `cbn` milliseconds a
variable. `names` writes it as the user's function on the variable,
`kl f (c K v)`, by conversion, which unfolds the user's function first
(`Strategy 100 [var_at]`): unfolded first, `var_at` costs the
conversion what it costs `cbn`. `cbn` also leaves an adjustment's
morphism (`amorph`, and its root descent `top_step`) and the adjustments'
builders alone (`simpl never`, set by `SingleNames.v`).

## Costs

**`names`** (tactic + `Qed`, `tests/bench/names`) against 485ac17, the
tactic before the work on several sorts: SN 100 0.64 + 0.19 s (3.6 +
0.93), MV 20 0.89 + 0.33 s after `cbn` (4.2 + 0.61), NS 60 1.39 + 0.27
s (1.67 + 1.46), PN 60 2.2 + 2.1 s (2.3 + 1.7); `docs/names.md` has all
the families and what is still slower. VR 300's core passes are 0.05 s of 0.27 s. The examples compile in
1.6–4.6 s each.

**Extracted code** (`tests/bench/run.sh`; the sizes as `run.sh depth
width church`), against 485ac17 (one sort of variable, before the sorts
work), on one machine:

| | 485ac17 | one-sort core |
|---|---|---|
| open/close 100 / 200 / 400 / 800 / 1600 binders | 0.011 / 0.034 / 0.11 / 0.46 / 1.9 s | 0.012 / 0.039 / 0.15 / 0.65 / 2.4 s |
| normalise mult 20 / 30 / 40 / 60 | 0.001 / 0.002 / 0.004 / 0.018 s | 0.001 / 0.003 / 0.008 / 0.028 s |
| compose 100 / 200 / 400 singletons | 0.42 / 2.3 / 11.2 s | 0.49 / 2.4 / 12.7 s |
| compose 100 / 200 / 400 renamings | 0.81 / 4.0 / 17.7 s | 0.84 / 4.3 / 18.4 s |
| 100 / 200 / 400 substitutions one by one | 0.002 / 0.011 / 0.041 s | 0.002 / 0.008 / 0.039 s |

Both grow the same way (open/close is quadratic: each binder opened over
the rest of the body). Composition is the adjustments' own. A traversal
carries more than at 485ac17: the user's function takes its scopes as a
vector, updated at each binder, and reads a variable's sort's step from
the substitution's vector of steps. A step's scopes, and those of a depth
read at a variable, are erased (`Extraction.v`), and so are the vectors'
lengths (counts of a family's sorts, `cnt mask n`): the realizers of
`get`, `upd`, `under`, `dsel` and `dsc_depth` tell a vector's end (`tt`)
from a pair by its representation, so the counts are not computed. With
`nat` matches testing for zero by physical equality rather than through
`zarith`'s sign (a C call), this took open/close 250 from 587 to 397
million instructions and normalise mult 20 from 21 to 12 million. Of what
is left, the labels' trie keys (`string_key`) are 19%.
