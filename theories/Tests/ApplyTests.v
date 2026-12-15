(** * [names apply]

    A statement applied up to [names], with the substitution an induction
    hypothesis under an opened binder needs found from the goal. *)
From Stdlib Require Import String.
From ShiftedNames.Core Require Import Label Var Adjustment Indexed Syntax Names Context Single SingleSubst NamesTac.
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

(** The name the hypothesis opens with, when it is an argument not
    given, is the one the goal's substitution sends the bound variable
    to, as [names] shows it ([⟦ · | G \ x | G[σ] ⟧]). *)
Goal forall (P : tm 0 -> Prop) (b : tm 1) x (σ : sub 0 0),
  (forall y τ, P (subst τ (subst ⟦ · \ y ⟧ b))) -> P (subst ⟦ · \ x ⟧ (subst (lift σ) b)).
Proof. intros P b x σ H. names apply H. Qed.

Goal forall (P : tm 0 -> Prop) (b : tm 2) x y (σ : sub 0 0),
  (forall a c τ, P (subst τ (subst ⟦ ·; · \ a; c ⟧ b))) -> P (subst ⟦ ·; · \ x; y ⟧ (subst (lift (lift σ)) b)).
Proof. intros P b x y σ H. names apply H. Qed.

(** No label to read when the goal's substitution sends the bound
    variable to a term: the name is given. *)
Goal forall (P : tm 0 -> Prop) (b : tm 1) u (σ : sub 0 0),
  (forall y τ, P (subst τ (subst ⟦ · \ y ⟧ b))) -> P (subst ⟦ · := u | σ ⟧ b).
Proof. intros P b u σ H. Fail names apply H. names apply (H "z"). Qed.

(** A term under a singleton, [?t] in [subst ⟦ · := v ⟧ ?t], against
    [subst g t₀]: [t₀] under [⟦ · | ⟦ \ · as _ ⟧ ⨾ g ⟧], the bound
    variable abstracted where [g] sends it. *)
Goal forall (P : tm 0 -> Prop) (b : tm 1) u (σ : sub 0 0),
  (forall t v, P (subst ⟦ · := v ⟧ t)) -> P (subst σ (subst ⟦ · := u ⟧ b)).
Proof. intros P b u σ H. names apply (H _ (subst σ u)). Qed.

(** The statement reduced when it does not apply as it is: its
    substitution pushed through the constructor. *)
Goal forall (P : tm 0 -> Prop) (b : tm 1) (σ : sub 0 0),
  (forall τ, P (subst τ (tlam b))) -> P (tlam (subst ⟦ · | σ ⟧ b)).
Proof. intros P b σ H. names apply (H σ). Qed.
