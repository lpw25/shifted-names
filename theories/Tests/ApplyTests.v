(** * [names apply]

    A statement applied up to [names], with the substitution an induction
    hypothesis under an opened binder needs found from the goal. *)
From Stdlib Require Import String.
From ShiftedNames.Core Require Import Label Var Adjustment Indexed Syntax Names Context Single SingleSubst SingleNames NamesTac.
From ShiftedNames.Examples Require Import Lambda.
Open Scope string_scope.

(** One binder opened: the substitution is [⟦ x | σ ⟧]. *)
Goal forall (P : tm 0 -> Prop) (b : tm 1) x (σ : sub 0 0),
  (forall τ, P (subst τ (subst ⟦ · \ x ⟧ b))) -> P (subst ⟦ · \ x ⟧ (subst (lift σ) b)).
Proof. intros P b x σ H. names apply H. Qed.

(** Two binders opened at once. *)
Goal forall (P : tm 0 -> Prop) (b : tm 2) x y (σ : sub 0 0),
  (forall τ, P (subst τ (subst ⟦ ·; · \ x; y ⟧ b))) -> P (subst ⟦ ·; · \ x; y ⟧ (subst (lift (lift σ)) b)).
Proof. intros P b x y σ H. names apply H. Qed.

(** A premise on the substitution found is left, in normal form; a bare
    argument ([Δ]) is the goal's. *)
Goal forall (R : sub 0 0 -> ctx unit -> Prop) (Q : ctx unit -> tm 0 -> Prop) (b : tm 1) x (σ : sub 0 0) Δ,
  R ⟦ x | σ ⟧ (Δ & x ~ tt)%ctx ->
  (forall τ Δ', R τ Δ' -> Q Δ' (subst τ (subst ⟦ · \ x ⟧ b))) -> Q (Δ & x ~ tt)%ctx (subst ⟦ · \ x ⟧ (subst (lift σ) b)).
Proof. intros R Q b x σ Δ HR H. names apply H. exact HR. Qed.

(** The name the hypothesis opens with is given when it is an argument. *)
Goal forall (P : tm 0 -> Prop) (b : tm 1) x (σ : sub 0 0),
  (forall y τ, P (subst τ (subst ⟦ · \ y ⟧ b))) -> P (subst ⟦ · \ x ⟧ (subst (lift σ) b)).
Proof. intros P b x σ H. Fail names apply H. names apply (H x). Qed.
