(** * [names] on usage vectors

    Loading [UsageNorm] makes [names] decide inequations and equations of
    usage vectors, unfold [lrel] at the linear maps the library builds, and
    show vector expressions elsewhere in normal form. *)
From Stdlib Require Import String.
From ShiftedNames.Core Require Import Label Var Indexed VMap Usage Names SingleNames.
From ShiftedNames.Core Require UsageNorm.
Open Scope string_scope.

Section T.
Context {R : Type} {RS : PoSemiring R} {RL : PoSemiringLaws R}.

(** A relation moving under a binder: the binder's entries are peeled. *)
Goal forall (Ψ : lin) u w x r, lrel Ψ u w -> lrel (lunder x x Ψ) (ucons u x r) (ucons w x r).
Proof. intros Ψ u w x r H. names. lazymatch goal with |- lrel Ψ u w => exact H end. Qed.

(** Substituting [p] for [x]. *)
Goal forall u p x r, lrel (lsingle x p) (ucons u x r) (uadd u (uscale r p)).
Proof. intros. names. Qed.

Goal forall (u : use) x r, ule (utail x (ucons u x r)) u.
Proof. intros. names. Qed.

(** Exchange, at label variables ordered by the context. *)
Goal forall (u : use) x y r s, label_lt x y -> ucons (ucons u x r) y s = ucons (ucons u y s) x r.
Proof. intros. names. Qed.

(** And at concrete labels. *)
Goal forall (u : use) r s, ucons (ucons u "b" r) "a" s = ucons (ucons u "a" s) "b" r.
Proof. intros. names. Qed.

Goal forall (u : use) x r, uhead x (ucons u x r) = r.
Proof. intros. names. Qed.

Goal forall (u : use) r s, uadd (uscale r u) (uscale s u) = uscale (radd r s) u.
Proof. intros. names. Qed.

(** One atom shifted along several labels, summed in two orders: its
    coefficients at count 0 follow from its total and the others
    ([UsageNorm.fast_ok]). *)
Goal forall (u : use) r s, uadd (ucons u "a" r) (uadd (ucons u "b" s) (ucons u "c" r))
                         = uadd (ucons u "c" r) (uadd (ucons u "a" r) (ucons u "b" s)).
Proof. intros. names. Qed.

(** Tails of one atom along several labels, summed in two orders: each
    atom with its tails taken as an atom of its own
    ([UsageNorm.tfast_ok]), before the atom is given all its tails. *)
Goal forall (u : use) r, uadd (utail "a" u) (uadd (uscale r (utail "b" u)) (utail "c" u))
                       = uadd (utail "c" u) (uadd (utail "a" u) (uscale r (utail "b" u))).
Proof. intros. names. Qed.

(** One that holds only by relating the atom's tails: that check fails,
    and the canonical forms decide. *)
Goal forall (u : use), uadd (utail "a" u) u = uadd (utail "a" u) (ucons (utail "b" u) "b" (uhead "b" u)).
Proof. intros. names. Qed.

(** Elsewhere, vector arguments are shown in normal form when smaller. *)
Goal forall (P : use -> Prop) (u : use) x r, P u -> P (utail x (ucons u x r)).
Proof. intros P u x r H. names. lazymatch goal with |- P u => exact H end. Qed.

(** Goals that do not hold for all vectors are left alone: this one holds
    by the hypothesis, but not for all [u] and [w]. *)
Goal forall (u w : use) x, ule u w -> ule (utail x u) (utail x w).
Proof.
  intros u w x H. names.
  lazymatch goal with |- ule (utail x u) (utail x w) => idtac end.
Abort.

(** Unordered label variables are not exchanged. *)
Goal forall (u : use) x y r s, ucons (ucons u x r) y s = ucons (ucons u y s) x r.
Proof.
  intros. names.
  lazymatch goal with |- ucons (ucons u x r) y s = ucons (ucons u y s) x r => idtac end.
Abort.

End T.

(** Closed scalars are decided by computing: [Lw ≤ 1 + 0] over [lin3]
    (where [Lw] is the top), and a vector condition that holds only
    because of the scalars. *)
Goal rle (R := lin3) Lw (radd rone rzero).
Proof. names. Qed.

Goal forall (u : use (R := lin3)) x, ule (ucons u x Lw) (ucons u x L1).
Proof. intros. names. Qed.

(** The same, the atom shifted along two labels: the fast check fails and
    the conditions are written out. *)
Goal forall (u : use (R := lin3)), ule (uadd (ucons u "a" Lw) (ucons u "b" L1)) (uadd (ucons u "b" L1) (ucons u "a" L1)).
Proof. intros. names. Qed.

(** A false one is left as it is. *)
Goal forall (u : use (R := lin3)) x, ule (ucons u x L1) (ucons u x L0).
Proof.
  intros. names.
  lazymatch goal with |- ule (ucons u x L1) (ucons u x L0) => idtac end.
Abort.
