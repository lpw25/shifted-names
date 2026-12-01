# Several sorts of variable (design)

The library's design for syntaxes with any number of sorts of variable
(types and terms in System F, regions, values and computations, …):
`theories/Core/Sorts.v` (zippers, descents, the classes and their laws),
`Subst.v` (substitution over descents), `PMap.v` (under another sort's
binder), `Pair.v` (the commuting law of a pair of sorts), `Weak.v` (the
weakening's facts it gives) and `SubstNames.v` (`names` on all of it). The
examples are `Lambda.v`, `STLC.v`, `SystemF.v`, `CBPV.v` and `Regions.v`
(System F with regions: three sorts, a carrier keeping a sort other than
its focus); `Tests/SortsTests.v`, `Tests/PairTests.v` and
`Tests/SortOrderTests.v` (System F and regions with their sorts in other
orders) have shapes they do not.

## What the user writes

Their own curried families, with plain constructors, one Kleisli function
per family and sort, and the laws (each by induction on the term). Sorts are counted
from the left (System F: types 0, terms 1). For terms, substituting term
variables:

```coq
Fixpoint kl_tm {B M} (f : morph 1 0 tm B M) {K L} (x : descent 1 0 B M K L)
    (t : tm @ K) : tm @ out K L :=
  match t with
  | tmvar v => f K L x v
  | lam A u => lam A (kl_tm f (under 1 x) u)     (* annotation untouched *)
  | app t u => app (kl_tm f x t) (kl_tm f x u)
  | tlam u => tlam (kl_tm f (under 0 x) u)
  | tapp t A => tapp (kl_tm f x t) A
  end.
```

and for terms substituting type variables, where the types inside are a
family over fewer sorts:

```coq
Fixpoint kl_tmty {B M : scopes 0 1} (f : morph 0 0 ty _ _) {K L} (x : descent 0 1 B M K L)
    (t : tm @ K) : tm @ out K L :=
  match t with
  | tmvar v => tmvar v
  | lam A u => lam (kl_ty f x‹+ -› A) (kl_tmty f (under 1 x) u)
  | app t u => app (kl_tmty f x t) (kl_tmty f x u)
  | tlam u => tlam (kl_tmty f (under 0 x) u)
  | tapp t A => tapp (kl_tmty f x t) (kl_ty f x‹+ -› A)
  end.
```

`x‹+ -›` is the witness for the types inside: of the terms' sorts in order,
keep the first and skip the second. `f`'s bases are left for Coq to infer
from that use (they print as `B‹+-›`, `M‹+-›`).

The helpers, all of which compute away since the sorts are concrete:

* `F @ K`: the family `F` at the zipper of scopes `K`;
* `out K L`: the zipper `K` with `L`'s focus (the output of a
  substitution);
* `under t x`: the witness under a binder of sort `t`, whichever sort is
  focused;
* `x‹+ - …›`: the witness for a family inside another, saying which of the
  sorts, in order, it has, whichever sort is focused (split at the focus,
  the left part nearest first, by computation);
* `here`: the witness at the root (`kl_tm f here t`).

## A substitution is focused on its sort

A family over `n` sorts is seen through a vector of scopes (`uncurry`).
Substituting sort `i`, the scopes are a *zipper* (`scopes a b`): the `a` sorts
to the left of `i` (nearest first), `i`'s scope (the focus), and the `b`
sorts to the right; the family is at the zipper plugged back (`plug`,
putting the left part back onto the right one sort at a time).

The witness (`descent a b B M K L`) is a step, from the scopes `B` (all
sorts) and the focus's output scope `M` (a number) to `K` and `L`: the
focus's `ext` (input and output scopes), and for each other sort the `ext`
of its one scope (the other sorts are not substituted, so they have no
other side). In the extracted code it is a number for each sort, the
binders of that sort gone under. `under t x` is one more binder of sort
`t`. A Kleisli function
goes from `K` to `out K L`, `K` with the focus's output scope: the other
sorts are the same on both sides, so nothing containing only them is
visited.

The order of binders of different sorts is not kept: weakening a payload
in `apply` is along the whole step at once, and the weakening's laws say
that along two steps it is along one then the other (`wks_app`, below).

The focus is at a fixed place in each step, read by a projection, so
nothing is cut out of a vector or put back, and there are no casts:

* composing witnesses (rebase) is composing each sort's `ext`; splitting
  through a middle scope (assoc) is on the focus alone;
* a family inside another is focused on the same sort, over thinnings of
  each side; its witness is the step restricted;
* moving the focus one sort along leaves the plugged vector the same by
  computation (`plug_right1`, `reflexivity` for any number of sorts).

## Morphisms, Kleisli functions, laws

```coq
morph a b F B M := forall K L, descent a b B M K L -> var (focus K) -> F @ out K L
sort_kl a b F := … (f : morph a b F B M) … (x : descent a b B M K L), F @ K -> F @ out K L
fam_kl a b F tl tr T := … (f : morph a b F (zrestr tl tr B) M) … (x : descent aT bT B M K L),
  T @ K -> T @ out K L
```

`F` is the user's own family (`ty`, `tm`), and the user's Kleisli function
itself (`@kl_ty`) is the `sort_kl`.

Laws, per family and sort: `var`, `ext`, `rebase`, `unit`, `assoc`. The user
proves each as a separate lemma about their own function, stated with the
scopes as numbers (`⟪ l | k | r ⟫`: the sorts left of the focus, nearest
first, the focus, the sorts right of it), and by plain induction:

```coq
Lemma kl_ty_assoc {B M} Mi (g : morph 0 0 ty (refocus B Mi) M) (f : morph 0 0 ty B Mi) :
  forall n (A : ty n) l (x : descent 0 0 B M ⟪[] | n | []⟫ l),
  kl_ty (comp_m 0 0 ty (@kl_ty) Mi g f) x A = kl_ty g (fright Mi x) (kl_ty f (fleft Mi x) A).
Proof. intros n A; induction A; intros; cbn; f_equal; easy. Qed.
```

The term comes before the output scope and the witness, which vary under
a binder, so `induction` generalises them. Unit is over
`descent B (focus B) K (focus K)`; rebase is
`kp (rebase_m x1 f) x t = kp f (fapp x1 x) t`. The lemmas are then packed
into the law record, by conversion alone:

```coq
Definition ty_laws : sort_laws 0 0 ty (fun K v => tyvar v) (@kl_ty) :=
  {| s_var _ _ _ _ _ _ _ := eq_refl; s_ext := @kl_ty_ext; s_rebase := @kl_ty_rebase;
     s_unit := kl_ty_unit; s_assoc := @kl_ty_assoc |}.
```

The record states each law over the scopes one sort at a time (`sall`),
which at concrete sorts computes to the lemma's `forall n …`; vectors
appear only there. `var` is a primitive record, so the unit law's variable
case holds by computation.

A family's laws also use its carrier's where it calls the carrier's
Kleisli function, from the carrier's record: ext and unit directly
(`kp_ext ty_laws`, `kp_unit ty_laws`), rebase and assoc through the
restriction (`rebase_restrict ty_laws`, `assoc_restrict ty_laws`;
restricting a step commutes with composing and splitting it). Each such case is one `simple apply` of one of them:

```coq
Lemma kl_tmty_rebase {B : scopes 0 1} {M} (f : morph_in ty_in_tm B M ty) {K1 L1} (x1 : descent 0 1 B M K1 L1) :
  forall n k (t : tm n k) n' (x : descent 0 1 K1 L1 ⟪[] | n | [k]⟫ n'),
  kl_tmty (rebase_m 0 0 (restrict ty_in_tm x1) f) x t = kl_tmty f (fapp x1 x) t.
Proof. intros n k t; induction t; intros; cbn; f_equal; first [easy | simple apply (rebase_restrict ty_laws)]. Qed.
```

### All at once

`kleisli_induction` (and `kleisli_induction using ty_laws` for a family)
proves a whole law record, each law exactly as by hand:

```coq
Definition tm_laws : sort_laws 1 0 tm (fun K v => tmvar v) (@kl_tm).
Proof. kleisli_induction. Defined.

Definition tmty_laws : fam_laws 0 1 ty_in_tm ty (fun K v => tyvar v) (@kl_ty) tm (@kl_tmty).
Proof. kleisli_induction using ty_laws. Defined.
```

For each field it puts the record's statement into the hand-written
lemma's form (`cbn [sall vall]` unfolds the scopes to numbers, `cbn in t`
computes the term's type to `tm n k`), then does `induction t; intros; cbn;
f_equal` and closes each case by `easy` or one `simple apply` of one of the
carrier's four laws, tried in a fixed order. There is no search beyond
that, so a case either is one of those or the tactic fails on it, and the
user writes that law by hand instead.

It suffices when the Kleisli function is structural: its variable case is
the morphism at the witness; every other case is a constructor whose
arguments are each a recursive call at the witness or `under t` of it,
the carrier's Kleisli function at `x‹…›`, or the argument unchanged. After
`f_equal` each argument is then a goal of one of these kinds:
- both sides the same: `easy`;
- a recursive call: the induction hypothesis, its output scope and witness
  quantified, so `easy` instantiates them by matching (under a binder,
  `under t x`, whose scope is a plain zipper by computation);
- a call of the carrier: the carrier's law of the same name.
The variable case of each law is computation (unit's because `var` is a
primitive record).

Two `Arguments` declarations make `cbn` leave a family's goals over
`restrict_lr` and `zrestr`, the form the carrier's laws are stated in
(`restrict` and `zsub` unfold), so that `simple apply` matches them
syntactically.

### Mutually inductive families (`Examples/CBPV.v`)

Call-by-push-value: values and computations are mutually inductive, with
one sort of variable (value variables). Values are that sort's family;
computations are an ordinary family (`fam_laws`) over the mask keeping
every sort, with values as their carrier. Restricting by a mask that keeps
every sort is the witness itself by computation (the thinning is `tid`,
which `restrict_lr` passes through), so `kl_comp` hands its own `x` to
`kl_val`, and the carrier's own laws apply as they are.

Nothing in the library is about mutual recursion. The two Kleisli
functions are mutually recursive, so the user proves each law of both at
once, by their mutual induction scheme (`Scheme … with …`, `Combined
Scheme`), one line each:

```coq
Lemma kl_vc_rebase {B M} (f : morph 0 0 val B M) {K1 L1} (x1 : descent 0 0 B M K1 L1) :
  forall n, (forall (v : val n) l (x : descent 0 0 K1 L1 ⟪[] | n | []⟫ ⟪[] | l | []⟫),
     kl_val (rebase_m 0 0 x1 f) x v = kl_val f (fapp x1 x) v)
  /\ (forall (c : comp n) l (x : descent 0 0 K1 L1 ⟪[] | n | []⟫ ⟪[] | l | []⟫),
     kl_comp (rebase_m 0 0 x1 f) x c = kl_comp f (fapp x1 x) c).
Proof. apply val_comp_mut; intros; cbn; f_equal; easy. Qed.
```

and each record takes its half (`s_rebase B M f K1 L1 x1 n := proj1
(kl_vc_rebase f x1 n)`, and `proj2` for the computations').

All at once, on the two records together:

```coq
Goal sort_laws 0 0 val (fun K v => vvar v) (@kl_val)
     /\ fam_laws 0 0 all_sorts val (fun K v => vvar v) (@kl_val) comp (@kl_comp).
Proof. kleisli_induction with val_comp_mut. Qed.
```

The tactic takes any number of law records joined by `/\`, and splits
them first. Without `with`, each record is proved by its own induction
(`using Lc` adding the carrier's laws, for families); with `with S`, all of
them together by `S`. A goal that is not law records, or a case none of
the expected kinds, fails saying so: for instance proving the values'
laws alone stops at `kl_comp f x c = kl_comp g x c` and says a call of
another family's Kleisli function needs its laws. Three mutually
inductive families (values, computations, stacks) are checked the same
way, in `CBPV.v`.

With `with S`, the tactic builds every record from four joint laws, each
the conjunction of every record's in the goal's shape (split at each
conjunction by `sall_proj1`, `sall_proj2`), and proves each joint law by
one `apply` of the scheme, whose cases have every family's induction
hypotheses, closed as for one family.

## Moving a substitution of one sort past one of another (`Core/Pair.v`)

Two sorts of a family are two foci at once. The first sort (`x`) is the
focus of a zipper; the second (`y`) is inserted at position `q` of its
right part (side `SR`) or of its left part (side `SL`), its scope held
apart (`two a b`: `x`'s zipper and `y`'s scope; `zi d q Z` is the
family's zipper). Nothing depends on which side: every definition takes
the side `d`, and matches on it only where the vector is built. A step of
the witness (`step2 d q B M K L`) has, for each of the two, its input and
output scopes, and for every other sort its scope. Each substitution sees
the witness with the other at its input or at its output scope (`viL`,
`viR` from `x`; `vjL`, `vjR` from `y`). Moving `y`'s entry one sort
toward `x`, or seen from `y` when it is next, is computation on the vector
(`zmv`, `zj0`, `jto0` on the right; `zunmv`, `zjL0`, `jtoL0` on the left),
so `y`'s Kleisli function on the family is the user's, transported by
recursion on `q` (`tr_kl`) and found by search one sort at a time
(`JKl`).

`x`'s function on the family is taken without `y` (`IKl`): its carrier does
not have `y`, so its morphisms are at the zipper without it, whatever
`y`'s scope. It is the user's family function (`FamKleisli`), by
conversion, and its laws the family's (`IKlLaws`): both found by search.

The law (`Commute d q T tv`, its proof `commute_proof`): `x`'s substitution
`g` keeps `y`'s variables, and moves past `y`'s (`f`, becoming `f'`) on any
term whenever it does so at each variable:

```coq
c_move : … (forall K L X v, kx g (viR d q X) (f (vjL d q X) v) = f' (vjR d q X) v) ->
         forall K L X t, kx g (viR d q X) (ky f (vjL d q X) t) = ky f' (vjR d q X) (kx g (viL d q X) t)
```

When `y`'s function on the family is a family function (the family is
neither sort's own: regions past types, on terms), the law is `CommuteF`;
its hypothesis is the law on `y`'s carrier, at the views restricted to it
(`FHyp`, written at the user's sorts by search, where the restrictions
compute), so the proof (`commuteF_proof`) uses it at the carrier's
positions. For the regions example (regions 0, types 1, terms 2; the
family's own sort, the second, is to the right of the first: `SR`):

```coq
#[export] Instance ty_rg_commute : Commute (a := 0) (b := 0) SR 0 ty (fun K v => tyvar v).
Proof. commute_proof. Qed.
#[export] Instance tm_ty_commute : Commute (a := 1) (b := 0) SR 0 tm (fun K v => tmvar v).
Proof. commute_proof. Qed.
#[export] Instance tm_rg_commute : Commute (a := 0) (b := 1) SR 1 tm (fun K v => tmvar v).
Proof. commute_proof. Qed.
#[export] Instance tm_rg_ty_commute : CommuteF (a := 0) (b := 1) (d := SR) (q := 0) (T := tm) tmty_kl.
Proof. commuteF_proof. Qed.
```

With the sorts the other way (terms 0, types 1, regions 2) the same laws
are at `SL`, the positions read from the other side; with terms between
types and regions, one of each (`Tests/SortOrderTests.v`).

These instances hold the only proofs of how two Kleisli functions
interact; what needs them (a weakening, `names`) takes them as instance
parameters, found by search.

## Substitution over descents (`Core/Subst.v`, `Core/PMap.v`)

`apply Bo a` is the morphism of an adjustment `a` of the focused sort,
its payloads terms at `Bo`'s other scopes (`F @ refocus Bo k`), along any
descent. It is the library's `ggapply` (characterised once in `Subst.v`,
now over separate index types for a descent's start and target) with: the
depth is that of the sort's own `ext` in the descent (`main`); a variable
result is built at the output scopes; a payload result is weakened along
the other sorts' binders crossed, step by step in the descent's order
(`wk`, a fold of the weakening along one step).

The weakening is the other sorts' substitutions of the shift, so it is
built from their Kleisli functions on the family, and nothing else:
`OtherKl a b F`, found by search, holds for each other sort its family
function on `F` seen with `F`'s sort set aside (`IKl`, the user's
`FamKleisli` by conversion) and its carrier's classes; `wks_of` walks the
sorts to the left, nearest first, then those to the right, each shifting
by its part of the step (`ok_shift`, at the two-hole zipper whose first
sort it is: `frmL`, `frmR`). With no other sorts it is the identity.

What the laws use of it is a statement, `wk_facts F tv kp (wks_of o)`:
along no binders it is nothing; along two steps it is along one then the
other (for System F's terms, two shifts are one); it keeps the focused
sort's variables; and it moves past the focused sort's substitution at the
root. The lemmas that need it take it as an argument (`WF`); `names` finds
it for the family's shape (`wk_facts_build`, `Core/Weak.v`, below), and a
proof that uses a lemma directly passes `wk_found`, which does the same
once the lemma's other arguments have fixed the family:

```coq
Example subst_fuse {N M K} (a : sub M K) (b : sub N M) (t : tm N) : t [b] [a] = t [b ⨾ a].
Proof. exact (subst_compose wk_found tmB a b t). Qed.
```

`Subst.v`'s laws are proved directly over descents, with no one-sorted
layer. The device is the *natural* morphism: one whose result along a
descent is the result along the sort's own binders, weakened along the
others (`wkm h`). `apply` is one (`gapply0_natural`); for natural
morphisms a substitution along a descent of a weakened term is the
weakening of one at the root (`kl_wk`, from `wks_kleisli`). Proved:

* the identity adjustment is the unit (`apply_identity`, `subst_identity`);
* under a binder of the sort, the lifted adjustment (`kl_apply_lift`);
* under another sort's binder, the adjustment with its payloads weakened
  (`kl_apply_other`, by `pmap`);
* composition (`apply_compose`, `subst_compose`);
* related results substitute alike (`subst_rel`, `subst_res`), and a
  substitution into a variable evaluates (`subst_tvar_eval`): together
  `names`' `SubstLaw` (`subst_law Bo`);
* a family's substitution and its `FamLaw` (`fam_law Bt`).

## The weakening's facts, from the pairs' commuting laws (`Core/Weak.v`)

The facts are proved once per shape (how many other sorts on each side),
generic in the families, masks and carriers, taking the pairs' laws as
instance parameters; a proof for any number of other sorts would compare
two different inserted entries in one vector, which does not compute for
abstract positions. The shapes are those with up to two other sorts, in
any arrangement:

* none: nothing to weaken (`w00_facts`);
* one, to the left (`w10_facts`) or to the right (`w01_facts`): each fact
  is the case of a shift of the pair's law (`Commute`): the shift keeps the
  family's variables (`c_var`), and moves past the family's substitution at
  the root (`c_move` at the empty witness; its hypothesis at each variable,
  along the views of any witness, is that a payload's shifts commute);
* two, both to the left (`w20_facts`), both to the right (`w02_facts`), or
  one on each side (`w11_facts`): the weakening is one sort's shift, then
  the other's. Each fact is the case of a shift of each sort's law on the
  family, and the two shifts' interchange: the second sort's substitution
  moves past the first's lifted shift (`swap20_stmt`, `swap02_stmt`,
  `swap11_stmt`). The interchange is a lemma, from the second sort's law
  past the first on the family (`CommuteF`, the first next to it or, for
  one on each side, beyond the family: `q = 1`) and the first sort's
  carrier's own law of the pair (`Commute`), or by computation when the
  carrier does not have the second sort (`swap20_k`, `swap20_d`, and the
  same for the other two shapes). Each sort's function is the user's family
  function, seen at each place it is used: at the shape's masks the views
  agree by computation, whatever the families.

`wk_facts_build` tries the shapes' lemmas in turn; the instances they need
are found by search. Along one binder of another sort, the weakening is
that sort's substitution by `⟦ \ · as _ ⟧` (`xsh_wkext`, with the shape's
equation: `wks_display`), which is how `names` shows it.

## Sorts in any order

Nothing in the library depends on the order of the sorts: the frames take
the side, the weakening walks both sides, and each shape's facts are
proved for either side. `Tests/SortOrderTests.v` runs `SystemF.v`'s and
`Regions.v`'s examples with the sorts reversed, and System F with regions
with terms between types and regions. For System F with terms as sort 0
and types as sort 1:

```coq
#[local] Instance tm_ty_commute : Commute (a := 0) (b := 0) SL 0 tm (fun K v => tmvar v).
Proof. commute_proof. Qed.
#[local] Instance tm_sy : SortSyntax 0 1 tm := {| svar K v := tmvar v; slaws := tm_laws |}.
```

## `names` on the sorts (`Core/SubstNames.v`)

What `cbn` leaves of a substitution `sub0 Bo N M a t` is the sort's Kleisli
function along `apply Bo a`, pushed through the term's constructors: under
each binder the descent is one `under` longer, and at a variable it is
`apply Bo a` itself on the descent. `SubstNames.v` sets `names`' hooks:

1. the user's Kleisli function, as `cbn` unfolds it, is written as the
   class's `skleisli` (by conversion);
2. the descents are emptied, the root binder first, each round in one
   rewrite: under one of the sort's own binders the adjustment is lifted
   (`kl_apply_lift`, `apply_lift_rebase`); under another sort's binder its
   payloads are weakened along it (`kl_apply_other`, `apply_other`, by
   `pmap` of the weakening, shown as that sort's substitution by
   `⟦ \ · as _ ⟧`); a family's function is rebased along
   its carrier's (`fk_rebase_apply`), the carrier's `apply` lifted under the
   family's focus and left alone under a sort the carrier does not have
   (`apply_shere`);
3. what is left at the root is a node of the substitution law, by
   conversion: `sub0`, the Kleisli function at `here`, `apply` at `here` on
   a variable (whose term is `svar_at Bo N v`), and their family forms
   (`fsub0`, `fkleisli`, nodes of `fam_law`, with the carrier's own law);
4. a substitution of another sort outside a term substitution is pushed
   inside it: `t [[a]] {{b}} = t {{b}} [[(fun k u => u {{b}}) <$> a]]`
   (`comm10_sub0`, `comm01_sub0`: the family's one other sort to its left
   or right, from the pair's law with a substitution where the weakening
   takes a shift). The term family's other sorts' functions name the law
   (when the outer substitution's is theirs); the payload map is written
   with the user's family and the other sort's Kleisli function, so it
   prints with the user's notations. One rewrite per round, a round per
   nesting;
5. after `names`, the sort's variables are written with the user's
   constructor.

`names` compares laws syntactically, so the bases in the laws the hook
builds are written one way (`⟪l | k | r⟫` with `vec n` types), whatever
`cbn` or the user wrote (`refocus`, `zup`, `zsub`, `zrestr` of written-out
bases are computed), and their other sorts' functions are the ones search
finds at the sort counts written out, not the goal's (which `cbn` may have
changed). A variable written with the user's constructor is read
as the sort's (`Names.var_ctor_hook`). The hooks are set `#[global]`, so
requiring a syntax installs them.

A syntax's notation parses as the substitution and prints as what `names`
leaves (two notations in different scopes, as in the examples): parsed, the
result is given the user's type (`: tm _`), so that the context notations
for adjustments find their instances. In a `format`, a single space is not
printed: `"t  {{ a }}"` prints `t {{a}}`.

## Extracted code

A descent is a step, so in the extracted code a number for each sort:
going under a binder adds one to its sort's, composing adds them, and the
focus's is read by a projection: opening and closing every binder of
λ⁴⁰⁰ (`tests/bench/run.sh`) takes 0.12 s (100 binders: 0.016 s; 200:
0.033 s). (When descents were paths of steps,
`apply` walked the path at every variable: opening and closing every
binder of λ⁴⁰⁰ took 2.1 s, against 0.14 s with the one-sorted witness.)

## Still to do

1. `names`' commuting (item 4 above) covers the families with one other
   sort; with two, it needs each sort's substitution along a descent of a
   payload weakened by both.
2. The weakening's facts for more than two other sorts.
3. `names`' remaining slowdowns (NS's and PN's `Qed`, PC; `docs/names.md`).
