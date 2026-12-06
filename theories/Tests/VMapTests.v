(** Checks of [vmap] by computation. *)
From Stdlib Require Import List String.
From ShiftedNames.Core Require Import VMap.
Import ListNotations.
Open Scope string_scope.

Definition c0 : vmap (option nat) := vcons (vcons (vcons vempty "x" (Some 1)) "y" (Some 2)) "x" (Some 3).

Example get_x0 : vget c0 "x" 0 = Some 3. Proof. vm_compute; reflexivity. Qed.
Example get_x1 : vget c0 "x" 1 = Some 1. Proof. vm_compute; reflexivity. Qed.
Example get_x2 : vget c0 "x" 2 = None. Proof. vm_compute; reflexivity. Qed.
Example get_y0 : vget c0 "y" 0 = Some 2. Proof. vm_compute; reflexivity. Qed.

(** A hole: weakening by [x] (a default at [x⁰]) keeps the entries. *)
Example hole : vget (vcons c0 "x" None) "x" 0 = None /\ vget (vcons c0 "x" None) "x" 2 = Some 1.
Proof. vm_compute; split; reflexivity. Qed.

(** Weakening the empty map by [x] stores nothing. *)
Example weak_empty : vcons (vempty (D := option nat)) "x" None = vempty.
Proof. apply vmap_ext; intros z i; rewrite vget_vcons; destruct (String.eqb _ _), i; reflexivity. Qed.

(** Order of different labels does not matter, on the nose. *)
Example comm : vcons (vcons vempty "x" (Some 1)) "y" (Some 2) = vcons (vcons vempty "y" (Some 2)) "x" (Some 1) :> vmap (option nat).
Proof. apply vcons_comm; discriminate. Qed.

(** Renaming [y⁰] to [z⁰]; [x]s stay. *)
Definition ren (x : string) (i : nat) : option (string * nat) :=
  if String.eqb x "y" then Some ("z", i) else Some (x, i).

Example rename_z : vget (vrename ren c0) "z" 0 = Some 2 /\ vget (vrename ren c0) "y" 0 = None
                   /\ vget (vrename ren c0) "x" 1 = Some 1.
Proof. vm_compute; repeat split; reflexivity. Qed.
