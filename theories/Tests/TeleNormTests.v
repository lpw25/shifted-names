(** * [names] on look-ups in telescopes

    [tval] and [thas] through [tcons] at concrete labels and at label
    variables the context orders, shifts, look-ups stuck at an atom or a
    variable, and [names in H]. *)
From Stdlib Require Import String.
From ShiftedNames.Core Require Import Label Var Adjustment Indexed RenamingBase Tele TeleRel Names NamesTac TeleNorm.
Open Scope string_scope.

Section T.
Context {T : nat -> Type} {tv : forall K, var K -> T K} {Sb : Subst T tv}.
Context (P : option (T 0) -> Prop).

Local Abbreviation tele := (tele (T := T)).

(** The value, weakened past each entry outside it. *)
Goal forall (G : tele) A B, thas (tcons (tcons G "x" A) "y" B) (fvar "x" 0) (subst ⟦ \ "y" as _ ⟧ (subst ⟦ \ "x" as _ ⟧ A)).
Proof. intros. names. Qed.

Goal forall (G : tele) A B x y, label_lt x y -> P (tval (tcons (tcons G x A) y B) x 0).
Proof.
  intros. names.
  lazymatch goal with |- P (Some (subst _ (subst _ A))) => idtac end.
Abort.

(** Unordered label variables: nothing to do. *)
Goal forall (G : tele) A B x y, P (tval (tcons (tcons G x A) y B) x 0).
Proof. intros. names. lazymatch goal with |- P (tval (tcons (tcons G x A) y B) x 0) => idtac end. Abort.

(** Stuck at the base. *)
Goal forall (G : tele) A B, thas (tcons (tcons G "x" A) "y" B) (fvar "x" 1) A.
Proof.
  intros. names.
  lazymatch goal with |- option_map (subst _) (option_map (subst _) (tval G "x" 0)) = Some A => idtac end.
Abort.

(** A weakened variable skips the entry on its label. *)
Goal forall (G : tele) A B (v : var 0) C, thas (tcons (tcons G "x" A) "y" B) (rn_var ⟦ \ "y" as _ ⟧ v) C.
Proof.
  intros. names.
  lazymatch goal with |- option_map (subst _) (tvat (tcons G "x" A) v) = Some C => idtac end.
Abort.

(** Nothing there. *)
Goal forall A B C, ~ thas (tcons (tcons tempty "x" A) "y" B) (fvar "z" 0) C.
Proof. intros A B C H. names in H. Qed.

Goal forall (G : tele) A B C, thas (tcons (tcons G "x" A) "y" B) (fvar "y" 0) C -> C = subst ⟦ \ "y" as _ ⟧ B.
Proof. intros G A B C H. names in H. symmetry; exact H. Qed.

(** Empty bindings: no value, and the rest shifted past them. *)
Goal forall (G : tele) A C, ~ thas (tskip (tcons G "x" A) "x") (fvar "x" 0) C.
Proof. intros G A C H. names in H. Qed.

Goal forall (G : tele) A, thas (tskip (tcons G "x" A) "y") (fvar "x" 0) (subst ⟦ \ "y" as _ ⟧ (subst ⟦ \ "x" as _ ⟧ A)).
Proof. intros. names. Qed.

Goal forall (G : tele) A, P (tval (tskip (tcons G "x" A) "x") "x" 1).
Proof.
  intros. names.
  lazymatch goal with |- P (Some (subst _ (subst _ A))) => idtac end.
Abort.

(** Relation goals past an empty binding, and from one. *)
Goal forall (G : tele) y, trel tis_var ⟦ \ y as _ ⟧ G (tskip G y).
Proof. intros. names_equiv. Qed.

Goal forall (G : tele) x, trel tis_var identity (tskip G x) (tskip G x).
Proof. intros. names_equiv. Qed.

Goal forall (G : tele) y z B, trel tis_var (compose ⟦ \ y as _ ⟧ ⟦ \ z as _ ⟧) G (tcons (tskip G z) y B).
Proof. intros. names. Qed.

End T.
