(** * Renamings

    A renaming is an adjustment with no terms, and [names] reads it as
    one: equations between renamings, renamings applied to terms
    ([rename]), and to another sort's terms ([rename_on]).  What it leaves
    over renaming atoms it shows with [rename]. *)
From Stdlib Require Import String.
From ShiftedNames.Core Require Import Label Var Adjustment Indexed Syntax Names Single SingleSubst NamesTac Renaming.
From ShiftedNames.Examples Require Lambda SystemF Regions.
From ShiftedNames.Tests Require Import SameForm.
Open Scope string_scope.

Module L.
Import Lambda.

(** Equations between renamings. *)
Goal forall N x, (⟦ x \ · ⟧ ⨾ ⟦ · \ x ⟧ : renaming N N) = identity.
Proof. intros. names; reflexivity. Qed.

Goal forall N x, (⟦ · \ x ⟧ ⨾ ⟦ x \ · ⟧ : renaming (S N) (S N)) = identity.
Proof. intros. names; reflexivity. Qed.

Goal forall N x y, (⟦ x \ y ⟧ ⨾ ⟦ y \ x ⟧ : renaming N N) = identity.
Proof. intros. names; reflexivity. Qed.

Goal forall N M (r : renaming N M) (s : renaming M N), (⟦ · | r ⨾ s ⟧ : renaming (S N) (S N)) = ⟦ · | r ⟧ ⨾ ⟦ · | s ⟧.
Proof. intros. names; reflexivity. Qed.

(** Renaming terms. *)
Goal forall (t : tm 0) x y, rename ⟦ x \ y ⟧ (rename ⟦ \ x as _ ⟧ t) = rename ⟦ \ y as _ ⟧ t.
Proof. intros. names; reflexivity. Qed.

Goal forall N M (r : renaming N M) (t : tm (S N)) (u : tm N),
  rename r (subst ⟦ · := u ⟧ t) = subst ⟦ · := (rename r u) ⟧ (rename ⟦ · | r ⟧ t).
Proof. intros. names; reflexivity. Qed.

Goal forall N M (r : renaming N M) x (t : tm N) (u : tm N),
  rename r (subst ⟦ x := u ⟧ t) = subst ⟦ x := (rename r u) ⟧ (rename ⟦ x | r ⟧ t).
Proof. intros. names; reflexivity. Qed.

(** [to_adj] of renamings written with forms, in an equation between
    adjustments: read as the forms mapped. *)
Goal forall N M (r : renaming N M), (to_adj ⟦ · | r ⟧ : adj tm (S N) (S M)) = ⟦ · | to_adj r ⟧.
Proof. intros. names; reflexivity. Qed.

Goal forall N x, (to_adj (⟦ x \ · ⟧ ⨾ ⟦ · \ x ⟧ : renaming N N) : adj tm N N) = identity.
Proof. intros. names; reflexivity. Qed.

Goal forall N M (r : renaming N M) x, (to_adj (⟦ · | r ⟧ ⨾ ⟦ · \ x ⟧) : adj tm (S N) M) = ⟦ · | to_adj r ⟧ ⨾ ⟦ · \ x ⟧.
Proof. intros. names; reflexivity. Qed.

(** A renaming is a substitution: [rename r t] is [subst (to_adj r) t]. *)
Goal forall N M (r : renaming N M) (t : tm N), rename r t = subst (to_adj r) t.
Proof. intros. reflexivity. Qed.

(** What [names] leaves over renaming atoms, it shows as a renaming. *)
Goal forall (r : renaming 0 0) x (b : tm 1) (P : tm 1 -> Prop),
  P (rename ⟦ x \ · ⟧ (subst ⟦ · \ x ⟧ (rename ⟦ · | r ⟧ b))) -> P (rename (⟦ · | r ⟧ ⨾ ⟦ · \ x ⟧ ⨾ ⟦ x \ · ⟧) b).
Proof.
  intros r x b P H. names in H.
  lazymatch type of H with P (rename _ b) => idtac end.
  names. exact H.
Qed.

Goal forall (r : renaming 0 0) (b : tm 1) (P : tm 1 -> Prop),
  (forall s : renaming 0 0, P (rename ⟦ · | s ⟧ b)) -> P (rename ⟦ · | r ⟧ (rename ⟦ · | r ⟧ b)).
Proof. intros r b P H. names. apply H. Qed.

(** A variable goes where the renaming sends it. *)
Goal forall N M (r : renaming N M) (v : var N), rename r (tvar v) = tvar (rn_var r v).
Proof. intros. apply rename_var. Qed.

(** In a hypothesis. *)
Goal forall (t t' : tm 0) x, rename (identity ⨾ ⟦ \ x as _ ⟧) t = t' -> subst ⟦ \ x as _ ⟧ t = t'.
Proof. intros t t' x H. names in H. exact H. Qed.

End L.

Module F.
Import SystemF.

(** Types renamed in terms: [tsubst] by [to_adj r], or [rename_on r]. *)
Goal forall N M P K (r : renaming M P) (s : renaming N M) (t : tm N K),
  tsubst (to_adj r) (tsubst (to_adj s) t) = tsubst (to_adj (s ⨾ r)) t.
Proof. intros. names; reflexivity. Qed.

Goal forall N K x (t : tm N K) (A : ty N),
  tsubst (to_adj ⟦ · \ x ⟧) (tsubst (to_adj ⟦ x \ · ⟧) (tsubst ⟦ x := A ⟧ t)) = tsubst ⟦ x := A ⟧ t.
Proof. intros. names; reflexivity. Qed.

(** A stack of renamings of both sorts, normal after one pass: the
    identity outside the types' renaming goes, and so does the types'
    renaming under it, in the same pass. *)
Goal forall (t : tm 0 0), @subst (tm 0) _ _ _ _ (to_adj ⟦⟧) (tsubst (to_adj ⟦⟧) t) = t.
Proof. intros. names; same_form. Qed.

Goal forall (t : tm 0 0) x, @subst (tm 0) _ _ _ _ (to_adj (⟦ x \ · ⟧ ⨾ ⟦ · \ x ⟧)) (tsubst (to_adj (⟦ x \ · ⟧ ⨾ ⟦ · \ x ⟧)) t) = t.
Proof. intros. names; same_form. Qed.

Goal forall (t : tm 0 0) (a : sub 0 0 0) x, @subst (tm 0) _ _ _ _ (a ⨾ ⟦ x \ · ⟧ ⨾ ⟦ · \ x ⟧) (tsubst (⟦ x \ · ⟧ ⨾ ⟦ · \ x ⟧) t) = subst a t.
Proof. intros. names; same_form. Qed.

(** The terms' renaming pushed into the types' (its payloads mapped by
    it): the map of a renaming, which has no payloads, is the renaming. *)
Goal forall (r s : renaming 0 0) v, tsubst (to_adj r) (@subst (tm 0) _ _ _ _ (to_adj s) (tmvar v)) = @subst (tm 0) _ _ _ _ (to_adj s) (tmvar v).
Proof. intros. names; same_form. Qed.

(** And weakened past a type binder ([pmap_tsubst ⟦ \ · as _ ⟧], what
    [cbn] leaves of a renaming under [tlam]): the renaming. *)
Goal forall (s : renaming 0 0) (b : tm 1 0), rename s (tlam b) = tlam (rename s b).
Proof. intros. cbn. names; same_form. Qed.

Goal forall (s : renaming 0 0) (t : tm 1 1), subst ⟦ · | pmap_tsubst ⟦ \ · as _ ⟧ (to_adj s) ⟧ t = rename ⟦ · | s ⟧ t.
Proof. intros. names; same_form. Qed.

(** On its own. *)
Goal forall (s : renaming 0 0), (pmap_tsubst ⟦ \ · as _ ⟧ (to_adj s) : adj (tm 1) 0 0) = to_adj s.
Proof. intros. names; same_form. Qed.
End F.

(** Three sorts: renamings of regions and types at a term variable, left
    by a renaming of terms over them, go in one pass. *)
Module R.
Import Regions.

Goal forall (r1 r2 r3 : renaming 0 0) v,
  @subst (tm 0 0) _ _ _ _ (to_adj r1) (tsubst (to_adj r2) (rsubst_tm (to_adj r3) (tmvar v))) = rename r1 (tmvar v).
Proof. intros. names; same_form. Qed.

Goal forall (r1 r2 r3 : renaming 0 0) v,
  @subst (tm 0 0) _ _ _ _ (to_adj r1) (rsubst_tm (to_adj r3) (tsubst (to_adj r2) (tmvar v))) = rename r1 (tmvar v).
Proof. intros. names; same_form. Qed.

Goal forall (r2 r3 : renaming 0 0) v,
  tsubst (to_adj r2) (rsubst_tm (to_adj r3) (tmvar v)) = @tmvar 0 0 0 v.
Proof. intros. names; same_form. Qed.
End R.

(** Renamings between contexts: [r ∷ Γ ⇒ Δ]. *)
Module C.
From ShiftedNames.Core Require Import VMap Context.

Goal forall {V} (Γ : ctx V) y B, (⟦ \ y as _ ⟧ : renaming 0 0) ∷ Γ ⇒ (Γ & y ~ B)%ctx.
Proof. intros. names. Qed.

(** Contraction is a renaming. *)
Goal forall {V} (Γ : ctx V) x y (A : V), (⟦ y as a; x as a \ x as a ⟧ : renaming 0 0) ∷ (Γ & x ~ A & y ~ A)%ctx ⇒ (Γ & x ~ A)%ctx.
Proof. intros. names. Qed.

(** The inverse of weakening. *)
Goal forall {V} (Γ : ctx V) y (B : V), (⟦ y as a; y as a \ y as a ⟧ : renaming 0 0) ∷ (Γ & y ~ B & y ~ B)%ctx ⇒ (Γ & y ~ B)%ctx.
Proof. intros. names. Qed.

(** Under a binder, and past an empty binding (also by [names_equiv]). *)
Goal forall {V} (Γ Δ : ctx V) (r : renaming 0 0) x (A : V), r ∷ Γ ⇒ Δ -> ⟦ x | r ⟧ ∷ (Γ & x ~ A)%ctx ⇒ (Δ & x ~ A)%ctx.
Proof. intros. names. assumption. Qed.

Goal forall {V} (Γ : ctx V) y, (⟦ \ y as _ ⟧ : renaming 0 0) ∷ Γ ⇒ (Γ & y)%ctx.
Proof. intros. names_equiv. Qed.

Goal forall {V} (Γ Δ : ctx V) (r : renaming 0 0) v A, r ∷ Γ ⇒ Δ -> has Γ v A -> has Δ (rn_var r v) A.
Proof. intros V Γ Δ r v A H. apply crel_renaming_iff, H. Qed.
End C.

(** Contraction. *)
Goal forall N x, (⟦ \ x as _ ⟧ ⨾ ⟦ x as a; x as a \ x as a ⟧ : renaming N N) = identity.
Proof. intros. names; reflexivity. Qed.
