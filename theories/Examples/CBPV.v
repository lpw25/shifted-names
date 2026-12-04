(** * Call-by-push-value: mutually inductive families with one sort

    Values and computations are mutually inductive, with one sort of
    variable (value variables).  Values are that sort's family;
    computations a family over the same sort.  The two Kleisli functions
    are mutually recursive, each passing its substitution to the other at
    the other family ([as_fam]), so their laws are proved together, by
    the combined induction scheme.  Substitution is [v [a]] on values and
    [c {{ a }}] on computations. *)

From Stdlib Require Import Arith List StrictProp Lia.
From ShiftedNames.Core Require Import Label Var Adjustment Scoped Indexed Syntax Names GPMap
  Single SingleLaws SingleSubst SingleNamesLaws SingleNames.
Import ListNotations.

(** ** The syntax *)

Inductive val (N : nat) : Type :=
| vvar (v : var N)
| vunit
| vpair (a b : val N)
| vthunk (c : comp N)
with comp (N : nat) : Type :=
| cret (v : val N)
| cbind (c : comp N) (k : comp (S N))
| clam (c : comp (S N))
| capp (c : comp N) (v : val N)
| cforce (v : val N)
| csplit (v : val N) (c : comp (S (S N))).

Arguments vvar {N} v.
Arguments vunit {N}.
Arguments vpair {N} a b.
Arguments vthunk {N} c.
Arguments cret {N} v.
Arguments cbind {N} c k.
Arguments clam {N} c.
Arguments capp {N} c v.
Arguments cforce {N} v.
Arguments csplit {N} v c.

Scheme val_mut := Induction for val Sort Prop with comp_mut := Induction for comp Sort Prop.
Combined Scheme val_comp_mut from val_mut, comp_mut.

(** One sort, values; computations a family over it. *)
Definition val_s : fam 1 := mkfam [0] val.
Definition comp_s : fam 1 := mkfam [0] comp.
Definition cbS := [val_s].

(** ** The user's two Kleisli functions, mutually recursive *)

Fixpoint kl_val [g K L] (f : sub cbS val_s g K L) (v : val @ K) : val (first L) :=
  match v with
  | vvar v => at_var 0 f vvar v
  | vunit => vunit
  | vpair a b => vpair (kl_val f a) (kl_val f b)
  | vthunk c => vthunk (kl_comp (as_fam comp_s f) c)
  end
with kl_comp [g K L] (f : sub cbS comp_s g K L) (c : comp @ K) : comp (first L) :=
  match c with
  | cret v => cret (kl_val (as_fam val_s f) v)
  | cbind c k => cbind (kl_comp f c) (kl_comp (up 0 f) k)
  | clam c => clam (kl_comp (up 0 f) c)
  | capp c v => capp (kl_comp f c) (kl_val (as_fam val_s f) v)
  | cforce v => cforce (kl_val (as_fam val_s f) v)
  | csplit v c => csplit (kl_val (as_fam val_s f) v) (kl_comp (up 0 (up 0 f)) c)
  end.

Definition ksC : klts cbS cbS := pair kl_val tt.
Definition csC : ctors cbS 0 := @pair (ctor val_s 0) unit (fun K v => vvar v) tt.

(** ** Their laws, together *)

Lemma vc_id N :
  (forall (v : val N) g (r : raw cbS g) (x : kdesc (f_mask val_s) (rS r) (rB r) (rM r) (pair N tt) (pair N tt)),
     allpas (n := 1) (f_mask val_s) (rS r) -> @kl_val g _ _ (rsub r x) v = v)
  /\ (forall (c : comp N) g (r : raw cbS g) (x : kdesc (f_mask comp_s) (rS r) (rB r) (rM r) (pair N tt) (pair N tt)),
     allpas (n := 1) (f_mask comp_s) (rS r) -> @kl_comp g _ _ (rsub r x) c = c).
Proof. revert N; apply val_comp_mut; intros; cbn; kl_congr; kl_close. Qed.

Lemma vc_sq {i j i' j'} (rf : raw cbS i) (rg : raw cbS j) (rf' : raw cbS i') (rg' : raw cbS j')
    (Hr : sq_rel cbS ksC csC (f_mask val_s) rf rg rf' rg') N :
  (forall (v : val N) Lm Lm' L (xf : kdesc (f_mask val_s) (rS rf) (rB rf) (rM rf) (pair N tt) Lm)
     (xg : kdesc (f_mask val_s) (rS rg) (rB rg) (rM rg) Lm L) (xf' : kdesc (f_mask val_s) (rS rf') (rB rf') (rM rf') (pair N tt) Lm')
     (xg' : kdesc (f_mask val_s) (rS rg') (rB rg') (rM rg') Lm' L),
     @kl_val j _ _ (rsub rg xg) (@kl_val i _ _ (rsub rf xf) v) = @kl_val j' _ _ (rsub rg' xg') (@kl_val i' _ _ (rsub rf' xf') v))
  /\ (forall (c : comp N) Lm Lm' L (xf : kdesc (f_mask comp_s) (rS rf) (rB rf) (rM rf) (pair N tt) Lm)
     (xg : kdesc (f_mask comp_s) (rS rg) (rB rg) (rM rg) Lm L) (xf' : kdesc (f_mask comp_s) (rS rf') (rB rf') (rM rf') (pair N tt) Lm')
     (xg' : kdesc (f_mask comp_s) (rS rg') (rB rg') (rM rg') Lm' L),
     @kl_comp j _ _ (rsub rg xg) (@kl_comp i _ _ (rsub rf xf) c) = @kl_comp j' _ _ (rsub rg' xg') (@kl_comp i' _ _ (rsub rf' xf') c)).
Proof. revert N; apply val_comp_mut; intros; cbn; kl_congr; kl_close. Qed.

Lemma val_laws : kl_laws cbS ksC csC val_s kl_val.
Proof.
  constructor.
  - intros g r K x Hp t; kl_scopes K; exact (proj1 (vc_id _) t g r x Hp).
  - intros i j i' j' rf rg rf' rg' Hr K Lm Lm' L xf xg xf' xg' t; kl_scopes K.
    exact (proj1 (vc_sq rf rg rf' rg' Hr _) t Lm Lm' L xf xg xf' xg').
Qed.

Lemma comp_laws : kl_laws cbS ksC csC comp_s kl_comp.
Proof.
  constructor.
  - intros g r K x Hp t; kl_scopes K; exact (proj2 (vc_id _) t g r x Hp).
  - intros i j i' j' rf rg rf' rg' Hr K Lm Lm' L xf xg xf' xg' t; kl_scopes K.
    exact (proj2 (vc_sq rf rg rf' rg' Hr _) t Lm Lm' L xf xg xf' xg').
Qed.

#[export] Instance cbpv_syn : Syn cbS ksC csC.
Proof. pose proof val_laws; kleisli_syntax. Qed.

(** Computations: a family no sort's own, its laws found by instance. *)
#[export] Instance comp_kl : FamKl cbS ksC csC comp_s kl_comp := comp_laws.

(** ** Substitutions *)

Notation vsub N M := (adj val N M).

Declare Scope cbpv_scope.
(** Each substitution is the user's function along the library's
    substitution: the form [cbn] and [names] leave, so one notation
    prints it everywhere.  Parsing spells out what printing leaves
    implicit. *)
Notation "v [ a ]" := (kl_val (@asub _ cbS 0 stt (pair 0 tt) csC kl_val _ _ (a : vsub _ _) val_s) v)
  (at level 1, left associativity, only parsing) : cbpv_scope.
Notation "c {{ a }}" := (kl_comp (@gsub _ cbS 0 stt (pair 0 tt) csC kl_val _ _ (a : vsub _ _) comp_s (pair 0 tt)) c)
  (at level 1, left associativity, only parsing) : cbpv_scope.
Open Scope cbpv_scope.
(** Under binders [cbn] leaves the substitution lifted, [up 0 s],
    printed [⇑ s]. *)
Notation "v [ s ]" := (kl_val s v) (at level 1, left associativity, format "v  [ s ]", only printing).
Notation "c {{ s }}" := (kl_comp s c) (at level 1, left associativity, format "c  {{ s }}", only printing).
Notation "⇑ s" := (up 0 s) (at level 9, s at level 9, format "⇑ s", only printing).
Notation "⇑ a" := (up 0 (asub a)) (at level 9, a at level 9, format "⇑ a", only printing).
Notation "⇑ a" := (up 0 (asub (a : _))) (at level 9, a at level 9, format "⇑ a", only printing).
Notation "⇑ a" := (up 0 (gsub a)) (at level 9, a at level 9, format "⇑ a", only printing).
Notation "⇑ a" := (up 0 (gsub (a : _))) (at level 9, a at level 9, format "⇑ a", only printing).
Notation "v [ a ]" := (kl_val (asub a) v) (at level 1, left associativity, format "v  [ a ]", only printing).
Notation "v [ a ]" := (kl_val (asub (a : _)) v) (at level 1, left associativity, format "v  [ a ]", only printing).
Notation "c {{ a }}" := (kl_comp (gsub a) c) (at level 1, left associativity, format "c  {{ a }}", only printing).
Notation "c {{ a }}" := (kl_comp (gsub (a : _)) c) (at level 1, left associativity, format "c  {{ a }}", only printing).
(** What [cbn] leaves at a variable: the substitution there. *)
Notation "x .[ s ]" := (var_at s x) (at level 1, left associativity, format "x .[ s ]", only printing).
Notation "x .[ a ]" := (var_at (asub a) x) (at level 1, left associativity, format "x .[ a ]", only printing).
Notation "x .[ a ]" := (var_at (asub (a : _)) x) (at level 1, left associativity, format "x .[ a ]", only printing).

(** A substitution passed to the other family, [as_fam F s] ([cbn]
    leaves it there), prints as [s]. *)
Notation "v [ s ]" := (kl_val (as_fam _ s) v) (at level 1, left associativity, format "v  [ s ]", only printing).
Notation "v [ a ]" := (kl_val (as_fam _ (asub a)) v) (at level 1, left associativity, format "v  [ a ]", only printing).
Notation "v [ a ]" := (kl_val (as_fam _ (asub (a : _))) v) (at level 1, left associativity, format "v  [ a ]", only printing).
Notation "v [ a ]" := (kl_val (as_fam _ (gsub a)) v) (at level 1, left associativity, format "v  [ a ]", only printing).
Notation "v [ a ]" := (kl_val (as_fam _ (gsub (a : _))) v) (at level 1, left associativity, format "v  [ a ]", only printing).
Notation "c {{ s }}" := (kl_comp (as_fam _ s) c) (at level 1, left associativity, format "c  {{ s }}", only printing).
Notation "c {{ a }}" := (kl_comp (as_fam _ (asub a)) c) (at level 1, left associativity, format "c  {{ a }}", only printing).
Notation "c {{ a }}" := (kl_comp (as_fam _ (asub (a : _))) c) (at level 1, left associativity, format "c  {{ a }}", only printing).
Notation "c {{ a }}" := (kl_comp (as_fam _ (gsub a)) c) (at level 1, left associativity, format "c  {{ a }}", only printing).
Notation "c {{ a }}" := (kl_comp (as_fam _ (gsub (a : _))) c) (at level 1, left associativity, format "c  {{ a }}", only printing).
Notation "⇑ s" := (up 0 (as_fam _ s)) (at level 9, s at level 9, format "⇑ s", only printing).
Notation "⇑ a" := (up 0 (as_fam _ (asub a))) (at level 9, a at level 9, format "⇑ a", only printing).
Notation "⇑ a" := (up 0 (as_fam _ (asub (a : _)))) (at level 9, a at level 9, format "⇑ a", only printing).
Notation "⇑ a" := (up 0 (as_fam _ (gsub a))) (at level 9, a at level 9, format "⇑ a", only printing).
Notation "⇑ a" := (up 0 (as_fam _ (gsub (a : _)))) (at level 9, a at level 9, format "⇑ a", only printing).
Notation "x .[ s ]" := (var_at (as_fam _ s) x) (at level 1, left associativity, format "x .[ s ]", only printing).
Notation "x .[ a ]" := (var_at (as_fam _ (asub a)) x) (at level 1, left associativity, format "x .[ a ]", only printing).
Notation "x .[ a ]" := (var_at (as_fam _ (asub (a : _))) x) (at level 1, left associativity, format "x .[ a ]", only printing).
Notation "x .[ a ]" := (var_at (as_fam _ (gsub a)) x) (at level 1, left associativity, format "x .[ a ]", only printing).
Notation "x .[ a ]" := (var_at (as_fam _ (gsub (a : _))) x) (at level 1, left associativity, format "x .[ a ]", only printing).

(** ** [names] *)

Example sub_clam {N M} (a : vsub N M) (c : comp (S N)) :
  (clam c) {{ a }} = clam (c {{ lift a }}).
Proof. cbn; names; reflexivity. Qed.

Example sub_cbind {N M} (a : vsub N M) (c : comp N) (k : comp (S N)) :
  (cbind c k) {{ a }} = cbind (c {{ a }}) (k {{ lift a }}).
Proof. cbn; names; reflexivity. Qed.

Example sub_csplit {N M} (a : vsub N M) (v : val N) (c : comp (S (S N))) :
  (csplit v c) {{ a }} = csplit (v [a]) (c {{ lift (lift a) }}).
Proof. cbn; names; reflexivity. Qed.

Example sub_vthunk {N M} (a : vsub N M) (c : comp N) :
  (vthunk c) [a] = vthunk (c {{ a }}).
Proof. cbn; names; reflexivity. Qed.

(** A computation under a binder in a value: [cbn] leaves the value's
    substitution lifted, as a substitution of computations. *)
Example sub_vthunk_clam {N M} (a : vsub N M) (c : comp (S N)) :
  (vthunk (clam c)) [a] = vthunk (clam (c {{ lift a }})).
Proof. cbn; names; reflexivity. Qed.

(** A value in a computation in a value: [cbn] leaves the substitution
    passed from family to family ([as_fam]), which [names] reads. *)
Example sub_vthunk_cret {N M} (a : vsub N M) (w : val (S N)) :
  (vthunk (clam (cret (vthunk (cret w))))) [a] = vthunk (clam (cret (vthunk (cret (w [lift a]))))).
Proof. cbn; names; reflexivity. Qed.

Example csub_fuse {N M P} (a : vsub M P) (b : vsub N M) (c : comp N) :
  c {{ b }} {{ a }} = c {{ b ⨾ a }}.
Proof. names; reflexivity. Qed.

Theorem copen_close {N} x (c : comp N) : c {{ ⟦ x \ · ⟧ }} {{ ⟦ · \ x ⟧ }} = c.
Proof. names; reflexivity. Qed.

Theorem cinst_subst_lift {N M} (v : val M) (a : vsub N M) (c : comp (S N)) :
  c {{ lift a }} {{ ⟦ · := v ⟧ }} = c {{ ⟦ · := v | a ⟧ }}.
Proof. names; reflexivity. Qed.

(** Payloads are values, substituted as values. *)
Example csub_mat x y (v w : val 0) (s : vsub 0 0) (c : comp 0) :
  c {{ ⟦ x := v ⟧ }} {{ ⟦ y := w ⟧ }} {{ s }} = c {{ ⟦ x := (v [⟦ y := w ⟧ ⨾ s]); y := (w [s]) | s ⟧ }}.
Proof. names; reflexivity. Qed.

(** A value variable substituted, inside a computation. *)
Example sub_cret_var x (v : val 0) :
  (cret (vvar (fvar x 0))) {{ ⟦ x := v ⟧ }} = cret v.
Proof. cbn; names; reflexivity. Qed.
