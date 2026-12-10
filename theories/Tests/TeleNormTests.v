(** * [names] on look-ups in telescopes

    [tval] and [thas] through [tcons] at concrete labels and at label
    variables the context orders, shifts, look-ups stuck at an atom or a
    variable, and [names in H]. *)
From Stdlib Require Import String.
From ShiftedNames.Core Require Import Label Var Adjustment Indexed Tele TeleRel Names SingleNames TeleNorm.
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

(** A shift skips the entry on its label. *)
Goal forall (G : tele) A B (v : var 0) C, thas (tcons (tcons G "x" A) "y" B) (vshift_free "y" v) C.
Proof.
  intros. names.
  lazymatch goal with |- option_map (subst _) (tvat (tcons G "x" A) v) = Some C => idtac end.
Abort.

(** Nothing there. *)
Goal forall A B C, ~ thas (tcons (tcons tempty "x" A) "y" B) (fvar "z" 0) C.
Proof. intros A B C H. names in H. Qed.

Goal forall (G : tele) A B C, thas (tcons (tcons G "x" A) "y" B) (fvar "y" 0) C -> C = subst ⟦ \ "y" as _ ⟧ B.
Proof. intros G A B C H. names in H. symmetry; exact H. Qed.

End T.
