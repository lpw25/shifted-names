(** * [names apply]

    A statement applied up to [names]: its arguments not given found
    from the goal where they have one solution, and the parts where the
    statement and the goal differ each an equation [names] proves. *)
From Stdlib Require Import String.
From ShiftedNames.Core Require Import Label Var Adjustment Indexed VMap Syntax Names Context Single SingleSubst Usage NamesTac.
From ShiftedNames.Examples Require Import Lambda.
Open Scope string_scope.

(** One binder opened: the substitution is [⟦ x \ · ⟧ ⨾ g], [names]
    then shows it as [⟦ x | σ ⟧]. *)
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

(** The opening's name has many solutions (any name opens): when
    nothing fixes it, it is left, a goal of the user's. *)
Goal forall (P : tm 0 -> Prop) (b : tm 1) x (σ : sub 0 0),
  (forall y τ, P (subst τ (subst ⟦ · \ y ⟧ b))) -> P (subst ⟦ · \ x ⟧ (subst (lift σ) b)).
Proof. intros P b x σ H. names apply H. match goal with |- label => exact "z" end. Qed.

(** Given, as before. *)
Goal forall (P : tm 0 -> Prop) (b : tm 1) x (σ : sub 0 0),
  (forall y τ, P (subst τ (subst ⟦ · \ y ⟧ b))) -> P (subst ⟦ · \ x ⟧ (subst (lift σ) b)).
Proof. intros P b x σ H. names apply (H x). Qed.

(** Fixed by a premise: the label left in its context, and found by
    the user's [exact HQ] (or [eassumption]), by unification.  [names]
    on the premise decides nothing about the label, an atom distinct
    from no other: the entries keep their order. *)
Goal forall (Q : ctx unit -> Prop) (P : tm 0 -> Prop) (b : tm 1) x z (σ : sub 0 0) Δ,
  Q (Δ & x ~ tt & z ~ tt)%ctx ->
  (forall y τ, Q (Δ & y ~ tt & z ~ tt)%ctx -> P (subst τ (subst ⟦ · \ y ⟧ b))) ->
  P (subst ⟦ · \ x ⟧ (subst (lift σ) b)).
Proof. intros Q P b x z σ Δ HQ H. names apply H. exact HQ. Qed.

(** Likewise a look-up past the label's entry: not made. *)
Goal forall (P : tm 0 -> Prop) (b : tm 1) x (σ : sub 0 0) (Δ : ctx unit),
  (Δ & x ~ tt ∋ (fvar x 0 : var 0) ~ tt)%ctx ->
  (forall y τ, (Δ & y ~ tt ∋ (fvar x 0 : var 0) ~ tt)%ctx -> P (subst τ (subst ⟦ · \ y ⟧ b))) ->
  P (subst ⟦ · \ x ⟧ (subst (lift σ) b)).
Proof.
  intros P b x σ Δ Hx H. names apply H.
  match goal with |- (Δ & ?y ~ tt ∋ fvar x 0 ~ tt)%ctx => is_evar y end.
  exact Hx.
Qed.

(** Fixed by the conclusion, where no substitution hole takes the
    opening: as [apply] unifies. *)
Goal forall (P : tm 0 -> Prop) (b : tm 1) x,
  (forall y, P (subst ⟦ · \ y ⟧ b)) -> P (subst ⟦ · \ x ⟧ b).
Proof. intros P b x H. names apply H. Qed.

(** The goal as the user's [cbn] leaves a substitution under a binder,
    [kl (up 0 (asub σ)) b]: read as [subst ⟦ · | σ ⟧ b] for the hole. *)
Goal forall (P : tm 0 -> Prop) (b : tm 1) (σ : sub 0 0),
  (forall τ, P (tlam (subst τ b))) -> P (subst σ (tlam b)).
Proof. intros P b σ H. cbn. names apply H. Qed.

(** The goal's substitution sends the bound variable to a term. *)
Goal forall (P : tm 0 -> Prop) (b : tm 1) u (σ : sub 0 0),
  (forall y τ, P (subst τ (subst ⟦ · \ y ⟧ b))) -> P (subst ⟦ · := u | σ ⟧ b).
Proof. intros P b u σ H. names apply (H "z"). Qed.

(** Before the hole, an entry: its pre-inverse is a weakening. *)
Goal forall (P : tm 0 -> Prop) (b : tm 0) x u (σ : sub 0 0),
  (forall τ, P (subst τ (subst ⟦ x := u ⟧ b))) -> P (subst σ (subst ⟦ x := u ⟧ b)).
Proof. intros P b x u σ H. names apply H. Qed.

(** After the hole, a weakening: its post-inverse is a contraction. *)
Goal forall (P : tm 0 -> Prop) (b : tm 0) x (σ : sub 0 0),
  (forall τ, P (subst ⟦ \ x as _ ⟧ (subst τ b))) -> P (subst (σ ⨾ ⟦ \ x as _ ⟧) b).
Proof. intros P b x σ H. names apply H. Qed.

(** No substitution in the goal: the identity. *)
Goal forall (P : tm 0 -> Prop) (b : tm 0),
  (forall τ, P (subst τ b)) -> P b.
Proof. intros P b H. names apply H. Qed.

(** Before the hole, a weakening: the solutions are [⟦ x := r | σ ⟧]
    for any [r], left as a hole of the user's. *)
Goal forall (P : tm 0 -> Prop) (b : tm 0) x (σ : sub 0 0) (r : tm 0),
  (forall τ, P (subst τ (subst ⟦ \ x as _ ⟧ b))) -> P (subst σ b).
Proof. intros P b x σ r H. names apply H. exact r. Qed.

(** A term under a weakening: under its post-inverse. *)
Goal forall (P : tm 0 -> Prop) (b : tm 0) x,
  (forall t, P (subst ⟦ \ x as _ ⟧ t)) -> P (subst ⟦ \ x as _ ⟧ b).
Proof. intros P b x H. names apply H. Qed.

(** A term under a singleton has many solutions (which occurrences of
    [u] it abstracts): given. *)
Goal forall (P : tm 0 -> Prop) (b : tm 1) u (σ : sub 0 0),
  (forall t v, P (subst ⟦ · := v ⟧ t)) -> P (subst σ (subst ⟦ · := u ⟧ b)).
Proof.
  intros P b u σ H. Fail names apply (H _ (subst σ u)).
  names apply (H (subst (lift σ) b) (subst σ u)).
Qed.

(** A usage vector [ucons ?u x ?q]: [utail x w], [uhead x w]. *)
Goal forall (Q : use -> Prop) x w,
  (forall u q, Q (ucons u x q)) -> Q w.
Proof. intros Q x w H. names apply H. Qed.

(** The statement and the goal differ in a part only: that part an
    equation [names] proves, the rest as [apply]. *)
Goal forall (R : ctx unit -> tm 0 -> Prop) (b : tm 0) x y Γ,
  R Γ (subst ⟦ y \ x ⟧ (subst ⟦ x \ y ⟧ b)) -> R Γ b.
Proof. intros R b x y Γ H. names apply H. Qed.

(** The statement's head unfolded to the goal's, not the goal's. *)
Definition R' (Γ : ctx unit) (t : tm 0) (n : nat) : Prop := Γ = Γ /\ t = t.
Goal forall (b : tm 1) x Γ,
  (forall τ, R' Γ (subst τ (subst ⟦ · \ x ⟧ b)) 0) -> Γ = Γ /\ subst ⟦ · \ x ⟧ b = subst ⟦ · \ x ⟧ b.
Proof. intros b x Γ H. names apply H. Qed.

(** A substitution through a constructor is the user's [cbn]: not done
    for the statement either. *)
Goal forall (P : tm 0 -> Prop) (b : tm 1) (σ : sub 0 0),
  (forall τ, P (subst τ (tlam b))) -> P (tlam (subst ⟦ · | σ ⟧ b)).
Proof.
  intros P b σ H. Fail names apply (H σ).
  specialize (H σ); cbn in H; names apply H.
Qed.
