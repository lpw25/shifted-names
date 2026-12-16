(** * [names_eq]

    An equation whose sides have holes: the holes with one solution
    filled in, as [names apply] fills in its statement's, then the
    equation proved by [names]. *)
From Stdlib Require Import String.
From ShiftedNames.Core Require Import Label Var Adjustment Indexed VMap Syntax Names Context Single SingleSubst Usage NamesTac.
From ShiftedNames.Examples Require Import Lambda.
Open Scope string_scope.

(** An adjustment hole after a known one: [⟦ · \ x ⟧ ⨾ ?σ = ⟦ · \ x ⟧ ⨾
    τ]: the pre-inverse of the opening, then the right side. *)
Goal forall x (τ : sub 0 0), exists σ : sub 0 0, ⟦ · \ x ⟧ ⨾ σ = ⟦ · \ x ⟧ ⨾ τ.
Proof. intros x τ. eexists. names_eq. Qed.

(** Between known ones, an opening and a closing. *)
Goal forall x (τ : sub 0 0), exists σ : sub 0 0, ⟦ · \ x ⟧ ⨾ σ ⨾ ⟦ x \ · ⟧ = lift τ.
Proof. intros x τ. eexists. names_eq. Qed.

(** The hole on the right. *)
Goal forall x (τ : sub 0 0), exists σ : sub 0 0, lift τ = ⟦ · \ x ⟧ ⨾ σ ⨾ ⟦ x \ · ⟧.
Proof. intros x τ. eexists. names_eq. Qed.

(** In a term: the substitution of the statement's side found, the
    rest by [names]. *)
Goal forall (b : tm 1) x (σ : sub 0 0),
  exists τ, subst τ (subst ⟦ · \ x ⟧ b) = subst ⟦ · \ x ⟧ (subst (lift σ) b).
Proof. intros b x σ. eexists. names_eq. Qed.

(** Under a constructor: the walk goes down to the part with the hole. *)
Goal forall (b : tm 1) (u : tm 0) x (σ : sub 0 0),
  exists τ, tapp (subst τ (subst ⟦ · \ x ⟧ b)) (subst σ u) = tapp (subst ⟦ · \ x ⟧ (subst (lift σ) b)) (subst σ u).
Proof. intros b u x σ. eexists. names_eq. Qed.

(** A term hole under a known adjustment. *)
Goal forall (t : tm 0) x, exists u, subst ⟦ \ x as _ ⟧ u = subst ⟦ \ x as _ ⟧ t.
Proof. intros t x. eexists. names_eq. Qed.

(** No hole: [names], then the sides equal. *)
Goal forall (b : tm 1) x (σ : sub 0 0),
  subst ⟦ x | σ ⟧ (subst ⟦ · \ x ⟧ b) = subst ⟦ · \ x ⟧ (subst (lift σ) b).
Proof. intros b x σ. names_eq. Qed.

(** A label hole is an atom for [names]: here the normal forms differ
    unless it is [x], its one solution. *)
Goal forall (b : tm 1) x (σ : sub 0 0),
  exists y, subst ⟦ y | σ ⟧ (subst ⟦ · \ y ⟧ b) = subst ⟦ · \ x ⟧ (subst (lift σ) b).
Proof. intros b x σ. eexists. names_eq. Qed.

(** Any label closes then opens: it is left, a goal of the user's. *)
Goal forall (t : tm 0), exists y, subst ⟦ · \ y ⟧ (subst ⟦ y \ · ⟧ t) = t.
Proof. intros t. eexists. names_eq. Unshelve. exact "z". Qed.

(** No solution: fails. *)
Goal forall (u : tm 0), exists τ : sub 0 0, subst τ u = tapp u u.
Proof. intros u. eexists. Fail names_eq. Abort.
