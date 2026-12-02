(** Substitution by an adjustment on the one-sort core, on System F. *)
From Stdlib Require Import List StrictProp String.
From ShiftedNames.Core Require Import Strict Label Var Adjustment Scoped Indexed Syntax.
From ShiftedNames.Core Require Import Single SingleLaws SingleSubst.
From ShiftedNames.Tests Require Import SingleTests.
Import ListNotations.
Open Scope string_scope.

(** Substitution of terms (sort 1) and of types (sort 0); [Bo] the other
    sort's scope. *)
Notation tmsub Bo a F := (asub sysF 1 stt Bo csF kl_tm a F).
Notation tysub Bo a F := (asub sysF 0 stt Bo csF kl_ty a F).

Definition Bo1 : vec 2 := pair 1 (pair 0 tt).
Definition u1 : tm 1 0 := lam (tyvar bvar0) (tmvar (fvar "y" 0)).
Definition a1 : adj (pterm sysF 1 Bo1) 0 0 := ⟦ "x" := u1 ⟧.

(** Under a type binder, the payload's free type variable shifted. *)
Goal kl_tm (tmsub Bo1 a1 tm_s) (tlam (tmvar (fvar "x" 0))) = tlam (lam (tyvar (@bvar 2 1 stt)) (tmvar (fvar "y" 0))).
Proof. reflexivity. Qed.

Definition A2 : ty 0 := tyarr (tyvar (fvar "Z" 0)) (tyvar (fvar "Z" 0)).
Definition Bo2 : vec 2 := pair 0 (pair 3 tt).
Definition a2 : adj (pterm sysF 0 Bo2) 0 0 := ⟦ "X" := A2 ⟧.

Goal kl_tm (tysub Bo2 a2 tm_s) (tlam (lam (tyall (tyarr (tyvar (fvar "X" 0)) (tyvar bvar0))) (tmvar bvar0)))
     = tlam (lam (tyall (tyarr (tyarr (tyvar (fvar "Z" 0)) (tyvar (fvar "Z" 0))) (tyvar bvar0))) (tmvar bvar0)).
Proof. reflexivity. Qed.

(** The traversal goes through the structure by [cbn]. *)
Goal forall (u : tm 1 3),
  kl_tm (tysub Bo2 a2 tm_s) (app (tmvar bvar0) (tlam u)) = app (tmvar bvar0) (tlam (kl_tm (up 0 (tysub Bo2 a2 tm_s)) u)).
Proof. intros; cbn; reflexivity. Qed.

(** A term substitution does not enter a type annotation. *)
Goal forall (A : ty 1), kl_tm (tmsub Bo1 a1 tm_s) (lam A (tmvar bvar0)) = lam A (tmvar bvar0).
Proof. intros; reflexivity. Qed.
