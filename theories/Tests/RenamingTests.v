(** * Renamings

    [names] reads renamings as the adjustments they stand for: equations
    between renamings, renamings applied to terms ([rename]), and to
    another sort's terms ([rename_on]). *)
From Stdlib Require Import String.
From ShiftedNames.Core Require Import Label Var Adjustment Indexed Syntax Names Single SingleSubst SingleNames Renaming.
From ShiftedNames.Examples Require Lambda SystemF.
Open Scope string_scope.

Module L.
Import Lambda.

(** Equations between renamings. *)
Goal forall N x, rn_compose (rn_open x) (rn_close x) = @rn_id N.
Proof. intros. names; reflexivity. Qed.

Goal forall N x, rn_compose (rn_close x) (rn_open x) = @rn_id (S N).
Proof. intros. names; reflexivity. Qed.

Goal forall N x y, rn_compose (rn_rename y x) (rn_rename x y) = @rn_id N.
Proof. intros. names; reflexivity. Qed.

Goal forall N M (r : renaming N M) (s : renaming M N), rn_lift (rn_compose s r) = rn_compose (rn_lift s) (rn_lift r).
Proof. intros. names; reflexivity. Qed.

(** Renaming terms. *)
Goal forall (t : tm 0) x y, rename (rn_rename x y) (rename (rn_weaken x) t) = rename (rn_weaken y) t.
Proof. intros. names; reflexivity. Qed.

Goal forall N M (r : renaming N M) (t : tm (S N)) (u : tm N),
  rename r (subst ⟦ · := u ⟧ t) = subst ⟦ · := (rename r u) ⟧ (rename (rn_lift r) t).
Proof. intros. names; reflexivity. Qed.

Goal forall N M (r : renaming N M) x (t : tm N) (u : tm N),
  rename r (subst ⟦ x := u ⟧ t) = subst ⟦ x := (rename r u) ⟧ (rename (rn_lift_free x r) t).
Proof. intros. names; reflexivity. Qed.

(** A variable goes where the renaming sends it. *)
Goal forall N M (r : renaming N M) (v : var N), rename r (tvar v) = tvar (rn_var r v).
Proof. intros. apply rename_var. Qed.

(** In a hypothesis. *)
Goal forall (t t' : tm 0) x, rename (rn_compose (rn_weaken x) rn_id) t = t' -> subst ⟦ \ x as _ ⟧ t = t'.
Proof. intros t t' x H. names in H. exact H. Qed.

End L.

Module F.
Import SystemF.

(** Types renamed in terms. *)
Goal forall N M P K (r : renaming M P) (s : renaming N M) (t : tm N K),
  rename_on (T := fun N => tm N K) r (rename_on (T := fun N => tm N K) s t)
  = rename_on (T := fun N => tm N K) (rn_compose r s) t.
Proof. intros. names; reflexivity. Qed.

Goal forall N K x (t : tm N K) (A : ty N),
  rename_on (T := fun N => tm N K) (rn_open x) (rename_on (T := fun N => tm N K) (rn_close x) (tsubst ⟦ x := A ⟧ t))
  = tsubst ⟦ x := A ⟧ t.
Proof. intros. names; reflexivity. Qed.
End F.

(** Renamings between contexts: [r ∷ Γ ⇒ Δ]. *)
Module C.
From ShiftedNames.Core Require Import VMap Context.

Goal forall {V} (Γ : ctx V) y B, rn_weaken y ∷ Γ ⇒ (Γ & y ~ B)%ctx.
Proof. intros. names. Qed.

(** Contraction is a renaming. *)
Goal forall {V} (Γ : ctx V) x y (A : V), rn_contract y (fvar x 0) ∷ (Γ & x ~ A & y ~ A)%ctx ⇒ (Γ & x ~ A)%ctx.
Proof. intros. names. Qed.

(** The inverse of weakening. *)
Goal forall {V} (Γ : ctx V) y (B : V), rn_contract y (fvar y 0) ∷ (Γ & y ~ B & y ~ B)%ctx ⇒ (Γ & y ~ B)%ctx.
Proof. intros. names. Qed.

(** Under a binder, and past an empty binding (also by [names_equiv]). *)
Goal forall {V} (Γ Δ : ctx V) (r : renaming 0 0) x (A : V), r ∷ Γ ⇒ Δ -> rn_lift_free x r ∷ (Γ & x ~ A)%ctx ⇒ (Δ & x ~ A)%ctx.
Proof. intros. names. assumption. Qed.

Goal forall {V} (Γ : ctx V) y, rn_weaken y ∷ Γ ⇒ (Γ & y)%ctx.
Proof. intros. names_equiv. Qed.

Goal forall {V} (Γ Δ : ctx V) (r : renaming 0 0) v A, r ∷ Γ ⇒ Δ -> has Γ v A -> has Δ (rn_var r v) A.
Proof. intros V Γ Δ r v A H. apply crel_renaming_iff, H. Qed.
End C.

(** Contraction. *)
Goal forall N x, rn_compose (rn_contract x (fvar x 0)) (rn_weaken x) = @rn_id N.
Proof. intros. names; reflexivity. Qed.
