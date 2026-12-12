(** * Variables with an index that is not a numeral

    [x ^ j], [j] not a numeral, is read with [x] as a label of its own
    that has the facts of [x]: it passes the steps on labels known
    distinct from [x], and stops at a step on [x] (where [j] would be
    needed); bound variables with such an index are not read. *)
From Stdlib Require Import String.
From ShiftedNames.Core Require Import Label Var Adjustment Indexed Syntax Names Single SingleSubst SingleNames.
From ShiftedNames.Examples Require Lambda.
From ShiftedNames.Tests Require Import SameForm.
Open Scope string_scope.
Import Lambda.

(** A free variable passes an entry of the bound label. *)
Goal forall N (q : tm 0) (e : sub N 0) x j,
  subst ⟦ · := q | e ⟧ (tvar (fvar x j)) = subst e (tvar (fvar x j)).
Proof. intros. names; same_form. Qed.

(** It passes entries at labels known distinct, and stops at its own. *)
Goal forall (q p : tm 0) x y j, label_lt x y ->
  subst ⟦ y := q | ⟦ x := p ⟧ ⟧ (tvar (fvar x j)) = subst ⟦ x := p ⟧ (tvar (fvar x j)).
Proof. intros. names; same_form. Qed.

Goal forall (q : tm 0) x y j, label_lt y x -> subst ⟦ y := q ⟧ (tvar (fvar x j)) = tvar (fvar x j).
Proof. intros. names; same_form. Qed.

Goal forall x j, subst ⟦ \ · as _ ⟧ (tvar (fvar x j) : tm 0) = tvar (fvar x j).
Proof. intros. names; same_form. Qed.

(** Not past a step on an unordered label, or on its own. *)
Goal forall (q : tm 0) x y j, subst ⟦ y := q ⟧ (tvar (fvar x j)) = tvar (fvar x j).
Proof. intros. Fail (names; same_form). Abort.

Goal forall x j, subst ⟦ \ x as _ ⟧ (tvar (fvar x j)) = (tvar (fvar x (S j)) : tm 0).
Proof. intros. Fail (names; same_form). Abort.

(** And through [apply_var] left in a goal ([names_apply]). *)
Goal forall (q : tm 0) x y j, label_lt y x -> apply_var (⟦ y := q ⟧ : sub 0 0) (fvar x j) = Rename (fvar x j).
Proof. intros. names. lazymatch goal with |- Rename (fvar x j) = Rename (fvar x j) => reflexivity end. Qed.
