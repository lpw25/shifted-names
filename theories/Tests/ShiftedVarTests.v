(** * Variables computed from one

    A sort's variable at a function on variables, [tvar (vshift_free x v)],
    [tvar (vshift_bound v)] or [tvar (rn_var r v)], with [v] not written
    out, is read as the substitution it is: [subst ⟦ \ x as _ ⟧ (tvar v)],
    [subst ⟦ \ · as _ ⟧ (tvar v)], [rename r (tvar v)]
    ([SingleNames.var_laws]).  The two sides are not convertible: each
    reading is a lemma ([Context.tv_shift_free], [tv_shift_bound],
    [Renaming.tv_rn_var]). *)
From Stdlib Require Import String.
From ShiftedNames.Core Require Import Label Var Adjustment Indexed Syntax Names Single SingleSubst SingleNames Renaming.
From ShiftedNames.Examples Require Lambda SystemF.
From ShiftedNames.Tests Require Import SameForm.
Open Scope string_scope.

Module L.
Import Lambda.

(** The equations themselves. *)
Goal forall N x (v : var N), tvar (vshift_free x v) = subst ⟦ \ x as _ ⟧ (tvar v).
Proof. intros. names; same_form. Qed.

Goal forall N (v : var N), tvar (vshift_bound v) = subst ⟦ \ · as _ ⟧ (tvar v).
Proof. intros. names; same_form. Qed.

Goal forall N M (r : renaming N M) (v : var N), rename r (tvar v) = tvar (rn_var r v).
Proof. intros. names; same_form. Qed.

(** What [names] leaves: the substitution, also with no other
    substitution in the goal. *)
Goal forall N x (v : var N) (P : tm N -> Prop), P (subst ⟦ \ x as _ ⟧ (tvar v)) -> P (tvar (vshift_free x v)).
Proof.
  intros N x v P H. names.
  lazymatch goal with |- P (subst _ (tvar v)) => idtac end.
  exact H.
Qed.

(** Under a substitution: a chain. *)
Goal forall N M x (v : var N) (σ : sub N M), subst σ (tvar (vshift_free x v)) = subst (⟦ \ x as _ ⟧ ⨾ σ) (tvar v).
Proof. intros. names; same_form. Qed.

(** Evaluated when the substitution decides it. *)
Goal forall N x (v : var N) (u : tm N), subst ⟦ x := u ⟧ (tvar (vshift_free x v)) = tvar v.
Proof. intros. names; same_form. Qed.

Goal forall N (v : var N) (u : tm N), subst ⟦ · := u ⟧ (tvar (vshift_bound v)) = tvar v.
Proof. intros. names; same_form. Qed.

Goal forall N x y (v : var N), rename ⟦ x as (fvar y 0) ⟧ (tvar (vshift_free x v)) = tvar v.
Proof. intros. names; same_form. Qed.

Goal forall N x y (v : var N), subst ⟦ x \ y ⟧ (tvar (vshift_free x v)) = tvar (vshift_free y v).
Proof. intros. names; same_form. Qed.

(** Several functions: several substitutions. *)
Goal forall N x y (v : var N),
  tvar (vshift_free x (vshift_free y v)) = subst ⟦ \ x as _ ⟧ (subst ⟦ \ y as _ ⟧ (tvar v)).
Proof. intros. names; same_form. Qed.

Goal forall N M P (r : renaming N M) (s : renaming M P) (v : var N), tvar (rn_var s (rn_var r v)) = rename (r ⨾ s) (tvar v).
Proof. intros. names; same_form. Qed.

Goal forall N x (v : var N), tvar (rn_var ⟦ \ x as _ ⟧ v) = tvar (vshift_free x v).
Proof. intros. names; same_form. Qed.

(** Inside a term, under a binder. *)
Goal forall N (v : var N) (u : tm N),
  subst ⟦ · := u ⟧ (tlam (tapp (tvar (vshift_bound (vshift_bound v))) (tvar bvar0))) = tlam (tapp (subst ⟦ \ · as _ ⟧ (tvar v)) (tvar bvar0)).
Proof. intros. cbn; names; same_form. Qed.

(** In a hypothesis, and one applied. *)
Goal forall (σ : sub 0 0) x (v : var 0) (P : tm 0 -> Prop),
  P (subst σ (tvar (vshift_free x v))) -> P (subst σ (subst ⟦ \ x as _ ⟧ (tvar v))).
Proof. intros σ x v P H. names in H. names. exact H. Qed.

Goal forall (σ : sub 0 0) x (P : tm 0 -> Prop),
  (forall v, P (subst σ (subst ⟦ \ x as _ ⟧ (tvar v)))) -> forall v, P (subst σ (tvar (vshift_free x v))).
Proof. intros σ x P H v. names in H. names. apply H. Qed.

(** A function on variables that is not the sort's variable constructor
    is left as it is. *)
Goal forall N x (v : var N) (f : forall K, var K -> tm K), f N (vshift_free x v) = f N (vshift_free x v).
Proof.
  intros. names.
  lazymatch goal with |- f N (vshift_free x v) = f N (vshift_free x v) => reflexivity end.
Qed.
End L.

Module F.
Import SystemF.

(** Two sorts: a term variable and a type variable. *)
Goal forall N K x (v : var K), (tmvar (vshift_free x v) : tm N K) = subst ⟦ \ x as _ ⟧ (tmvar v).
Proof. intros. names; same_form. Qed.

Goal forall N x (v : var N), tyvar (vshift_free x v) = subst ⟦ \ x as _ ⟧ (tyvar v).
Proof. intros. names; same_form. Qed.

Goal forall N K x (v : var K) (w : var N),
  (tapp (tmvar (vshift_bound v)) (tyvar (vshift_free x w)) : tm N (S K)) =
  tapp (subst ⟦ \ · as _ ⟧ (tmvar v)) (subst ⟦ \ x as _ ⟧ (tyvar w)).
Proof. intros. names; same_form. Qed.
(** With no other substitution in the goal, and a type substitution on
    a term reaching one. *)
Goal forall N K x (v : var K) (P : tm N K -> Prop), P (subst ⟦ \ x as _ ⟧ (tmvar v)) -> P (tmvar (vshift_free x v)).
Proof. intros N K x v P H. names. exact H. Qed.

Goal forall N K x (v : var N) (t : tm N K) (A : ty N),
  tsubst ⟦ x := A ⟧ (tapp t (tyvar (vshift_free x v))) = tapp (tsubst ⟦ x := A ⟧ t) (tyvar v).
Proof. intros. cbn; names; same_form. Qed.
End F.
