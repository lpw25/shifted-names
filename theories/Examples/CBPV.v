(** * Call-by-push-value: mutually inductive families with one sort

    Values and computations are mutually inductive, with one sort of
    variable (value variables).  Values are that sort's family;
    computations a family over the same sort.  The two Kleisli functions
    are mutually recursive, each passing its substitution to the other:
    the two families have the same sorts, so they have the same
    substitutions.  Their laws are proved together, by the combined
    induction scheme.  Substitution is [subst a v] on values and
    [subst_on a c] on computations. *)

From Stdlib Require Import Arith List StrictProp Lia.
From ShiftedNames.Core Require Import Label Var Adjustment Scoped Indexed Syntax Names GPMap
  Single SingleLaws SingleSubst SingleNamesLaws SingleNames NamesTac.
From ShiftedNames.Tests Require Import SameForm.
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

(** One sort, values; computations a family over it, no sort's own. *)
Definition val_s : fam 1 := Fam [0] val.
Definition cb_sig : syntax 1 := [val_s].
Definition comp_s : fam 1 := Fam [0] comp.

(** ** The user's two Kleisli functions, mutually recursive *)

Fixpoint kl_val [g K L] (f : sub cb_sig 0 g K L) (v : val @ K) : val (first L) :=
  match v with
  | vvar v => at_var 0 f vvar v
  | vunit => vunit
  | vpair a b => vpair (kl_val f a) (kl_val f b)
  | vthunk c => vthunk (kl_comp f c)
  end
with kl_comp [g K L] (f : subf cb_sig comp_s g K L) (c : comp @ K) : comp (first L) :=
  match c with
  | cret v => cret (kl_val f v)
  | cbind c k => cbind (kl_comp f c) (kl_comp (up 0 f) k)
  | clam c => clam (kl_comp (up 0 f) c)
  | capp c v => capp (kl_comp f c) (kl_val f v)
  | cforce v => cforce (kl_val f v)
  | csplit v c => csplit (kl_val f v) (kl_comp (up 0 (up 0 f)) c)
  end.


(** ** Their laws, together *)

Lemma vc_id N :
  (forall (v : val N) g (r : raw cb_sig g) (x : kdesc (f_mask (fnth cb_sig 0)) (rS r) (rB r) (rM r) (pair N tt) (pair N tt)),
     allpas (n := 1) (f_mask (fnth cb_sig 0)) (rS r) -> @kl_val g _ _ (rsub r x) v = v)
  /\ (forall (c : comp N) g (r : raw cb_sig g) (x : kdesc (f_mask comp_s) (rS r) (rB r) (rM r) (pair N tt) (pair N tt)),
     allpas (n := 1) (f_mask comp_s) (rS r) -> @kl_comp g _ _ (rsub r x) c = c).
Proof. revert N; apply val_comp_mut; intros; cbn; kl_congr; kl_close. Qed.

Lemma vc_sq {i j i' j'} (rf : raw cb_sig i) (rg : raw cb_sig j) (rf' : raw cb_sig i') (rg' : raw cb_sig j')
    (Hr : sq_rel cb_sig kl_val (@vvar) (f_mask (fnth cb_sig 0)) rf rg rf' rg') N :
  (forall (v : val N) Lm Lm' L (xf : kdesc (f_mask (fnth cb_sig 0)) (rS rf) (rB rf) (rM rf) (pair N tt) Lm)
     (xg : kdesc (f_mask (fnth cb_sig 0)) (rS rg) (rB rg) (rM rg) Lm L) (xf' : kdesc (f_mask (fnth cb_sig 0)) (rS rf') (rB rf') (rM rf') (pair N tt) Lm')
     (xg' : kdesc (f_mask (fnth cb_sig 0)) (rS rg') (rB rg') (rM rg') Lm' L),
     @kl_val j _ _ (rsub rg xg) (@kl_val i _ _ (rsub rf xf) v) = @kl_val j' _ _ (rsub rg' xg') (@kl_val i' _ _ (rsub rf' xf') v))
  /\ (forall (c : comp N) Lm Lm' L (xf : kdesc (f_mask comp_s) (rS rf) (rB rf) (rM rf) (pair N tt) Lm)
     (xg : kdesc (f_mask comp_s) (rS rg) (rB rg) (rM rg) Lm L) (xf' : kdesc (f_mask comp_s) (rS rf') (rB rf') (rM rf') (pair N tt) Lm')
     (xg' : kdesc (f_mask comp_s) (rS rg') (rB rg') (rM rg') Lm' L),
     @kl_comp j _ _ (rsub rg xg) (@kl_comp i _ _ (rsub rf xf) c) = @kl_comp j' _ _ (rsub rg' xg') (@kl_comp i' _ _ (rsub rf' xf') c)).
Proof. revert N; apply val_comp_mut; intros; cbn; kl_congr; kl_close. Qed.

Lemma val_laws : kl_laws cb_sig kl_val (@vvar) (fnth cb_sig 0) kl_val.
Proof.
  constructor.
  - intros g r K x Hp t; kl_scopes K; exact (proj1 (vc_id _) t g r x Hp).
  - intros i j i' j' rf rg rf' rg' Hr K Lm Lm' L xf xg xf' xg' t; kl_scopes K.
    exact (proj1 (vc_sq rf rg rf' rg' Hr _) t Lm Lm' L xf xg xf' xg').
Qed.

(** Computations are no sort's own family: their function's laws, for
    the substitution of values in them. *)
Lemma comp_laws : kl_laws cb_sig kl_val (@vvar) comp_s kl_comp.
Proof.
  constructor.
  - intros g r K x Hp t; kl_scopes K; exact (proj2 (vc_id _) t g r x Hp).
  - intros i j i' j' rf rg rf' rg' Hr K Lm Lm' L xf xg xf' xg' t; kl_scopes K.
    exact (proj2 (vc_sq rf rg rf' rg' Hr _) t Lm Lm' L xf xg xf' xg').
Qed.

Definition cbS := Syn cb_sig kl_val (@vvar).

Lemma cbpv_laws : Lawful cbS.
Proof. pose proof val_laws; pose proof comp_laws; lawful. Qed.

(** ** Substitutions *)

Abbreviation vsub N M := (adj val N M).

(** The substitutions, from the syntax's laws: values' own, written
    [subst a v] ([Subst val _]), and values substituted in computations,
    written [subst_on a c] ([SubstOn val comp]; computations no sort's
    own family, their function's laws given).  Each is the form [names]
    leaves; [cbn] unfolds them to the functions, which [names] writes
    back. *)

#[export] Instance val_subst : Subst val _ := lawful_subst cbpv_laws.
#[export] Instance comp_subst : SubstOn val comp := lawful_subst_on_fam cbpv_laws comp_laws.


(** A substitution passed to the other family keeps its own family's
    builder: [kl_comp] along [asub], [kl_val] along [gsub]. *)

(** ** [names] *)

Example sub_clam {N M} (a : vsub N M) (c : comp (S N)) :
  subst_on a (clam c) = clam (subst_on (lift a) c).
Proof. cbn; names; same_form. Qed.

Example sub_cbind {N M} (a : vsub N M) (c : comp N) (k : comp (S N)) :
  subst_on a (cbind c k) = cbind (subst_on a c) (subst_on (lift a) k).
Proof. cbn; names; same_form. Qed.

Example sub_csplit {N M} (a : vsub N M) (v : val N) (c : comp (S (S N))) :
  subst_on a (csplit v c) = csplit (subst a v) (subst_on (lift (lift a)) c).
Proof. cbn; names; same_form. Qed.

Example sub_vthunk {N M} (a : vsub N M) (c : comp N) :
  subst a (vthunk c) = vthunk (subst_on a c).
Proof. cbn; names; same_form. Qed.

(** A computation under a binder in a value: [cbn] leaves the value's
    substitution lifted, as a substitution of computations. *)
Example sub_vthunk_clam {N M} (a : vsub N M) (c : comp (S N)) :
  subst a (vthunk (clam c)) = vthunk (clam (subst_on (lift a) c)).
Proof. cbn; names; same_form. Qed.

(** A value in a computation in a value: [cbn] leaves the substitution
    passed from family to family as it was built. *)
Example sub_vthunk_cret {N M} (a : vsub N M) (w : val (S N)) :
  subst a (vthunk (clam (cret (vthunk (cret w))))) = vthunk (clam (cret (vthunk (cret (subst (lift a) w))))).
Proof. cbn; names; same_form. Qed.

Example csub_fuse {N M P} (a : vsub M P) (b : vsub N M) (c : comp N) :
  subst_on a (subst_on b c) = subst_on (b ⨾ a) c.
Proof. names; same_form. Qed.

Theorem copen_close {N} x (c : comp N) : subst_on ⟦ · \ x ⟧ (subst_on ⟦ x \ · ⟧ c) = c.
Proof. names; same_form. Qed.

Theorem cinst_subst_lift {N M} (v : val M) (a : vsub N M) (c : comp (S N)) :
  subst_on ⟦ · := v ⟧ (subst_on (lift a) c) = subst_on ⟦ · := v | a ⟧ c.
Proof. names; same_form. Qed.

(** Payloads are values, substituted as values. *)
Example csub_mat x y (v w : val 0) (s : vsub 0 0) (c : comp 0) :
  subst_on s (subst_on ⟦ y := w ⟧ (subst_on ⟦ x := v ⟧ c)) = subst_on ⟦ x := (subst (⟦ y := w ⟧ ⨾ s) v); y := (subst s w) | s ⟧ c.
Proof. names; same_form. Qed.

(** A value variable substituted, inside a computation. *)
Example sub_cret_var x (v : val 0) :
  subst_on ⟦ x := v ⟧ (cret (vvar (fvar x 0))) = cret v.
Proof. cbn; names; same_form. Qed.
