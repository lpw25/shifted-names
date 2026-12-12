(** * Variables with a symbolic index

    In [fvar x i], [i] is [S] applied some number of times to [O] or to
    any other [nat] term [j]: [j] is an index atom, opaque, as a label
    atom is.  A variable passes an entry of another label whatever its
    index, and an entry of its own label when the number of [S] is not 0;
    a weakening on its label adds an [S].  Met by [x ^ j] itself, an
    entry on [x] stops the look-up: what [x ^ j] gives depends on whether
    [j] is 0, and [names] leaves it.  The same holds for a bound variable
    [bvar i H], on [·]. *)
From Stdlib Require Import String.
From ShiftedNames.Core Require Import Label Var Adjustment Scoped Indexed Syntax Names Single SingleSubst SingleNames NamesTac.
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

(** ** Bound variables

    In [bvar i H], [i] can have an index atom too.  Steps change a bound
    variable's index and its scope together, so [names] writes the result
    with the proof [H] it read: [Nat.ltb] of the new index and scope
    reduces to that of the old. *)

(** An entry on [·]: past it when the numeral is not 0. *)
Example bound_own_entry {N} j (H : Is_true_s (Nat.ltb (S j) (S N))) (u : tm N) :
  subst ⟦ · := u ⟧ (tvar (bvar (S j) H)) = tvar (bvar j H).
Proof. names; same_form. Qed.

(** A weakening of [·] adds one. *)
Example bound_weaken {N} j (H : Is_true_s (Nat.ltb j N)) :
  subst ⟦ \ · as _ ⟧ (tvar (bvar j H)) = tvar (@bvar (S N) (S j) H).
Proof. names; same_form. Qed.

(** Entries and weakenings of other labels change neither. *)
Example bound_other {N} x j (H : Is_true_s (Nat.ltb j N)) (u : tm N) :
  subst (⟦ x := u ⟧ ⨾ ⟦ \ x as _ ⟧) (tvar (bvar j H)) = tvar (bvar j H).
Proof. names; same_form. Qed.

(** Through a lift. *)
Example bound_lift {N M} j (H : Is_true_s (Nat.ltb (S j) (S N))) (σ : sub N M) :
  subst ⟦ · | σ ⟧ (tvar (bvar (S j) H)) = subst ⟦ \ · as _ ⟧ (subst σ (tvar (bvar j H))).
Proof. names; same_form. Qed.

(** Scopes that are not [S] of something are bases as well. *)
Example bound_sum {N} j (H : Is_true_s (Nat.ltb (S j) (S (N + 1)))) (u : tm (N + 1)) :
  subst ⟦ · := u ⟧ (tvar (bvar (S j) H)) = tvar (bvar j H).
Proof. names; same_form. Qed.

(** The record form, as [mk_var] writes it. *)
Example bound_raw {N} j (H : Is_true_s (wf_var (S N) (mk_rvar None (S j)))) (u : tm N) :
  subst ⟦ · := u ⟧ (tvar (@mk_var (S N) (mk_rvar None (S j)) H)) = tvar (bvar j H).
Proof. names; same_form. Qed.

(** Met by [· ^ j] itself, an entry on [·] stops the look-up. *)
Example bound_stuck {N} j (H : Is_true_s (Nat.ltb j (S N))) (u : tm N) :
  subst ⟦ · := u ⟧ (tvar (bvar j H)) = subst ⟦ · := u ⟧ (tvar (bvar j H)).
Proof. names; same_form. Qed.

(** A scope written through a definition: no proof read has the same
    base as written, but one has up to head reduction of the bases. *)
Definition succ n := S n.

Example bound_unfold {N} j (H : Is_true_s (Nat.ltb (S j) (succ N))) (u : tm N) :
  subst ⟦ · := u ⟧ (tvar (@bvar (succ N) (S j) H)) = tvar (@bvar N j H).
Proof. names; same_form. Qed.
