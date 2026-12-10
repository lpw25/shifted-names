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

(** Renamed contexts. *)
Module C.
From ShiftedNames.Core Require Import VMap Context.
Import Lambda.

Goal forall {V} (Γ : ctx V) (r : renaming 0 0) v A, has Γ v A -> has (crename r Γ) (rn_var r v) A.
Proof. intros V Γ r v A H. names. exact H. Qed.

Goal forall {V} (Γ : ctx V) (r : renaming 0 0) x A, vat (crename r (Γ & x ~ A)%ctx) (rn_var r (fvar x 0)) = Some A.
Proof. intros. names. reflexivity. Qed.

Goal forall {V} (Γ : ctx V) (r : renaming 0 0), crel (T := tm) ren (to_adj r) Γ (crename r Γ).
Proof. intros. apply crel_crename. Qed.
End C.
