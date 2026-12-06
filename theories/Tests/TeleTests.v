(** Checks of telescopes by computation. *)
From Stdlib Require Import List String.
From ShiftedNames.Core Require Import Indexed VMap Tele.
Import ListNotations.
Open Scope string_scope.

Definition V : nat -> Type := fun _ => nat.

(** [x ~ 1, y ~ 2, x ~ 3], innermost last. *)
Definition G0 : tele (T := V) := tcons (tcons (tcons tempty "x" 1) "y" 2) "x" 3.

#[local] Transparent identity out_free.

(** The first [x] is shifted past itself, [y] and the second [x]. *)
Example get_x1 : tget G0 "x" 1 = Some (Pay (1 : V 0) (out_free "x" (out_free "y" (out_free "x" identity)))).
Proof. vm_compute; reflexivity. Qed.

Example get_y0 : tget G0 "y" 0 = Some (Pay (2 : V 0) (out_free "x" (out_free "y" identity))).
Proof. vm_compute; reflexivity. Qed.

Example get_x0 : tget G0 "x" 0 = Some (Pay (3 : V 0) (out_free "x" identity)).
Proof. vm_compute; reflexivity. Qed.

Example get_x2 : tget G0 "x" 2 = None.
Proof. vm_compute; reflexivity. Qed.

(** Transport along a weakening past [x]: every [x] moves up one. *)
Definition wkx : adj V 0 0 := out_free "x" identity.

Example trans_x2 : tget (ttrans wkx G0) "x" 2 = option_map (pmapc wkx) (tget G0 "x" 1).
Proof. vm_compute; reflexivity. Qed.

Example trans_y0 : tget (ttrans wkx G0) "y" 0 = option_map (pmapc wkx) (tget G0 "y" 0).
Proof. vm_compute; reflexivity. Qed.

Example trans_x0 : tget (ttrans wkx G0) "x" 0 = None.
Proof. vm_compute; reflexivity. Qed.

(** Values as terms, through the syntax's laws. *)
From ShiftedNames.Core Require Import Names SingleNames.
From ShiftedNames.Examples Require Import Lambda.

Example tval_lam (A B : tm 0) :
  tval (tcons (tcons tempty "x" A) "y" B) "x" 0 = Some (A [⟦ \ "x" as _ ⟧] [⟦ \ "y" as _ ⟧]).
Proof. rewrite tval_other, tval_here by discriminate; reflexivity. Qed.
