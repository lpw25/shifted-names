(** * Nodes under binders that use the bound variable

    Under the function argument of an operation with a congruence for
    pointwise equal functions ([map], [flat_map], [filter], and those a
    development adds to [SingleNames.binder_congr]), and under the
    quantifiers of a hypothesis ([names in H]). *)
From Stdlib Require Import String List.
From ShiftedNames.Core Require Import Label Var Adjustment Indexed Syntax Names Single SingleSubst SingleNames Renaming.
From ShiftedNames.Examples Require Lambda.
Open Scope string_scope.
Import Lambda.

(** ** Under a [map] *)

Goal forall x (t : tm 0) (l : list (var 0)),
  map (fun z => subst ⟦ x := (tvar z) ⟧ (subst ⟦ \ x as _ ⟧ t)) l = map (fun _ => t) l.
Proof. intros. names. reflexivity. Qed.

Goal forall x (t : tm 1) (l : list (tm 0)),
  map (fun u => subst ⟦ · := u ⟧ (subst ⟦ x \ · ⟧ (subst ⟦ · \ x ⟧ t))) l = map (fun u => subst ⟦ · := u ⟧ t) l.
Proof. intros. names. reflexivity. Qed.

(** In a hypothesis, and with the binder's variable a term. *)
Goal forall x (t : tm 0) (l : list (var 0)) (P : list (tm 0) -> Prop),
  P (map (fun z => subst ⟦ x := (tvar z) ⟧ (subst ⟦ \ x as _ ⟧ t)) l) -> P (map (fun _ => t) l).
Proof. intros x t l P H. names in H. exact H. Qed.

(** Nested binders. *)
Goal forall x (t : tm 0) (l m : list (var 0)),
  map (fun z => map (fun w => subst ⟦ x := (tvar z) ⟧ (subst ⟦ \ x as _ ⟧ (subst ⟦ x := (tvar w) ⟧ (subst ⟦ \ x as _ ⟧ t)))) m) l =
  map (fun _ => map (fun _ => t) m) l.
Proof. intros. names. reflexivity. Qed.

Goal forall x (t : tm 0) (l : list (var 0)),
  flat_map (fun z => subst ⟦ x := (tvar z) ⟧ (subst ⟦ \ x as _ ⟧ t) :: nil) l = flat_map (fun _ => t :: nil) l.
Proof. intros. names. reflexivity. Qed.

(** The binder's variable stays where it is needed. *)
Goal forall x y (t : tm 0) (l : list (var 0)),
  map (fun z => subst ⟦ y := (tvar z) ⟧ (subst ⟦ x \ y ⟧ t)) l = map (fun z => subst ⟦ x := (tvar z) ⟧ t) l.
Proof. intros. names. reflexivity. Qed.

(** ** Under the quantifiers of a hypothesis *)

Goal forall (r : renaming 0 0) (b : tm 1) (P : tm 1 -> Prop),
  (forall s : renaming 0 0, P (rename ⟦ · | s ⟧ (rename ⟦ · | identity ⟧ b))) -> P (rename ⟦ · | r ⟧ b).
Proof.
  intros r b P H. names in H.
  (* [H : forall s, P (rename ⟦ · | s ⟧ b)] *)
  exact (H r).
Qed.

(** Variables the nodes do not use are opened too, up to the first
    premise; the premise and what follows are normalised together. *)
Goal forall (b : tm 1) x (P : tm 0 -> Prop),
  (forall (N : nat) (y : label) (u : tm 0), P (subst ⟦ · := u ⟧ (subst ⟦ · | ⟦ y \ x ⟧ ⟧ (subst ⟦ · | ⟦ x \ y ⟧ ⟧ b)))) ->
  forall u, P (subst ⟦ · := u ⟧ b).
Proof. intros b x P H. names in H. intros u; apply (H 0 "a"). Qed.

Goal forall (b : tm 1) (t : tm 0) (P Q : tm 0 -> Prop),
  (forall y (u : tm 0), Q (subst ⟦ · \ y ⟧ (subst ⟦ y \ · ⟧ t)) -> P (subst ⟦ · := u ⟧ (subst ⟦ · | ⟦⟧ ⟧ b))) ->
  forall u, Q t -> P (subst ⟦ · := u ⟧ b).
Proof.
  intros b t P Q H. names in H.
  (* [H : label -> forall u, Q t -> P (subst ⟦ · := u ⟧ b)] *)
  intros u; apply (H "a").
Qed.

(** With a [map] inside. *)
Goal forall x (t : tm 0) (P : list (tm 0) -> Prop),
  (forall l : list (var 0), P (map (fun z => subst ⟦ x := (tvar z) ⟧ (subst ⟦ \ x as _ ⟧ t)) l)) ->
  P (map (fun _ : var 0 => t) nil).
Proof. intros x t P H. names in H. exact (H nil). Qed.
