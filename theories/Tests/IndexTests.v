(** * Variables with a symbolic index

    In [fvar x i], [i] is [S] applied some number of times to [O] or to
    any other [nat] term [j]: [j] is an index atom, opaque, as a label
    atom is.  A variable passes an entry of another label whatever its
    index, and an entry of its own label when the number of [S] is not 0;
    a weakening on its label adds an [S].  Met by [x ^ j] itself, an
    entry on [x] stops the look-up: what [x ^ j] gives depends on whether
    [j] is 0, and [names] leaves it. *)
From Stdlib Require Import String.
From ShiftedNames.Core Require Import Label Var Adjustment Indexed Syntax Names Single SingleSubst SingleNames.
From ShiftedNames.Examples Require Import Lambda.
From ShiftedNames.Tests Require Import SameForm.
Open Scope string_scope.

(** Through entries of other labels. *)
Example bound_entry {N} x j (u : tm N) : subst ⟦ · := u ⟧ (tvar (fvar x j)) = tvar (fvar x j).
Proof. names; same_form. Qed.

Example other_entry {N} x y j (u : tm N) : label_lt x y -> subst ⟦ y := u ⟧ (tvar (fvar x j)) = tvar (fvar x j).
Proof. intros; names; same_form. Qed.

Example other_entry_concrete {N} j (u : tm N) : subst ⟦ "y" := u ⟧ (tvar (fvar "x" j)) = tvar (fvar "x" j).
Proof. names; same_form. Qed.

Example lift_entries {N M} x j (σ : sub N M) :
  subst ⟦ · | σ ⟧ (tvar (fvar x j)) = subst ⟦ \ · as _ ⟧ (subst σ (tvar (fvar x j))).
Proof. names; same_form. Qed.

(** An entry on its own label: past it when the numeral is not 0. *)
Example own_entry {N} x j (u : tm N) : subst ⟦ x := u ⟧ (tvar (fvar x (S j))) = tvar (fvar x j).
Proof. names; same_form. Qed.

Example own_entries {N} x j (u v : tm N) :
  subst (⟦ x := u ⟧ ⨾ ⟦ x := v ⟧) (tvar (fvar x (S (S j)))) = tvar (fvar x j).
Proof. names; same_form. Qed.

(** A weakening on its label adds one. *)
Example open_shift {N} x j : subst (⟦ · \ x ⟧ : sub (S N) N) (tvar (fvar x j)) = tvar (fvar x (S j)).
Proof. names; same_form. Qed.

Example open_close {N} x j : subst (⟦ · \ x ⟧ ⨾ ⟦ x \ · ⟧ : sub (S N) (S N)) (tvar (fvar x j)) = tvar (fvar x j).
Proof. names; same_form. Qed.

(** Any [nat] term that is not [S] of something is an atom, [j + 1]
    included; the same term is the same atom. *)
Example sum_atom {N} x j (u : tm N) : subst ⟦ · := u ⟧ (tvar (fvar x (j + 1))) = tvar (fvar x (j + 1)).
Proof. names; same_form. Qed.

Example two_atoms {N} x j k (u : tm N) :
  tapp (subst ⟦ x := u ⟧ (tvar (fvar x (S j)))) (subst ⟦ x := u ⟧ (tvar (fvar x (S k))))
  = tapp (tvar (fvar x j)) (tvar (fvar x k)).
Proof. names; same_form. Qed.

(** Stopped at an entry of its own label: the look-up is left, with the
    entries before it applied. *)
Example stuck {N} x y j (u v : tm N) :
  label_lt x y -> subst (⟦ y := v ⟧ ⨾ ⟦ x := u ⟧) (tvar (fvar x j)) = subst ⟦ x := u ⟧ (tvar (fvar x j)).
Proof. intros; names; same_form. Qed.

(** Applied to the variable itself. *)
Example apply_open {N} x j : apply_var (⟦ · \ x ⟧ : sub (S N) N) (fvar x j) = Rename (fvar x (S j)).
Proof. names; same_form. Qed.

(** The two sides are equal for every [j] (at [j = 0] both are [x ^ 0]),
    but not when [j] is opaque: [names] does not prove it. *)
Example opaque {N} x j :
  subst ⟦ x := (tvar (fvar x j)) ⟧ (tvar (fvar x j)) = (subst ⟦ x := (tvar (fvar x 0)) ⟧ (tvar (fvar x j)) : tm N).
Proof.
  Fail (names; reflexivity).
  destruct j; names; reflexivity.
Qed.
