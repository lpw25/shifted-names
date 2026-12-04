(** The single-active-sort core on System F. *)
From Stdlib Require Import List StrictProp String.
From ShiftedNames.Core Require Import Strict Label Var Adjustment Scoped Indexed Syntax.
From ShiftedNames.Core Require Import Single SingleLaws.
Import ListNotations.
Open Scope string_scope.

Inductive ty (N : nat) : Type := tyvar (v : var N) | tyarr (A B : ty N) | tyall (B : ty (S N)).
Inductive tm (N K : nat) : Type :=
| tmvar (v : var K) | lam (A : ty N) (b : tm N (S K)) | app (t u : tm N K) | tlam (b : tm (S N) K) | tapp (t : tm N K) (A : ty N).
Arguments tyvar {N} v. Arguments tyarr {N} A B. Arguments tyall {N} B.
Arguments tmvar {N K} v. Arguments lam {N K} A b. Arguments app {N K} t u. Arguments tlam {N K} b. Arguments tapp {N K} t A.

Definition ty_s : fam 2 := mkfam [0] ty.
Definition tm_s : fam 2 := mkfam [0; 1] tm.
Definition sysF := [ty_s; tm_s].

Fixpoint kl_ty [g K L] (f : sub sysF ty_s g K L) (A : ty @ K) : ty @ L :=
  match A with
  | tyvar v => at_var 0 f tyvar v
  | tyarr A B => tyarr (kl_ty f A) (kl_ty f B)
  | tyall A => tyall (kl_ty (up 0 f) A)
  end.

Fixpoint kl_tm [g K L] (f : sub sysF tm_s g K L) (t : tm @ K) : tm @ L :=
  match t with
  | tmvar v => at_var 1 f tmvar v
  | lam A u => lam (on f kl_ty A) (kl_tm (up 1 f) u)
  | app t u => app (kl_tm f t) (kl_tm f u)
  | tlam u => tlam (kl_tm (up 0 f) u)
  | tapp t A => tapp (kl_tm f t) (on f kl_ty A)
  end.

(** A hand-built substitution of types: every type variable becomes
    [Z → Z]; terms pass. *)
Definition zz {N} : ty N := tyarr (tyvar (fvar "Z" 0)) (tyvar (fvar "Z" 0)).
Definition Bz : vec 2 := pair 0 (pair 0 tt).
Definition fz : sub sysF tm_s 0 (pair 0 (pair 0 tt)) (pair 0 (pair 0 tt)) :=
  @mksub 2 sysF (f_mask tm_s) 0 _ _ [Act; Pas] Bz Bz (fun K L x v => zz) (pair (act ext_here) (pair (pas ext_here) tt)) stt.

Goal kl_tm fz (tlam (lam (tyvar (fvar "X" 0)) (tapp (tmvar bvar0) (tyvar bvar0))))
     = tlam (lam zz (tapp (tmvar bvar0) zz)).
Proof. reflexivity. Qed.

(** Terms substituted, types shifted by one: the type annotation is
    entered only for the shift. *)
Definition B1 : vec 2 := pair 1 (pair 0 tt).
Definition fs : sub sysF tm_s 1 (pair 1 (pair 0 tt)) (pair 2 (pair 0 tt)) :=
  @mksub 2 sysF (f_mask tm_s) 1 (pair 1 (pair 0 tt)) (pair 2 (pair 0 tt)) [Shf; Act] B1 (pair 2 (pair 0 tt)) (fun K L x v => tmvar (fvar "y" 0))
    (pair (@shf 1 2 1 2 ext_here stt) (pair (act ext_here) tt)) stt.

Goal kl_tm fs (tlam (lam (tyall (tyarr (tyvar bvar0) (tyvar (@bvar 3 2 stt)))) (tmvar (fvar "x" 0))))
     = tlam (lam (tyall (tyarr (tyvar bvar0) (tyvar (@bvar 4 3 stt)))) (tmvar (fvar "y" 0))).
Proof. reflexivity. Qed.

(** Terms substituted, types passive: types are not traversed. *)
Definition fp : sub sysF tm_s 1 (pair 0 (pair 0 tt)) (pair 0 (pair 0 tt)) :=
  @mksub 2 sysF (f_mask tm_s) 1 _ _ [Pas; Act] Bz Bz (fun K L x v => tmvar (fvar "y" 0)) (pair (pas ext_here) (pair (act ext_here) tt)) stt.

Goal forall A : ty 0, kl_tm fp (lam A (tmvar (fvar "x" 0))) = lam A (tmvar (fvar "y" 0)).
Proof. intros; reflexivity. Qed.

(** ** Laws *)
Definition ksF : klts sysF sysF := pair kl_ty (pair kl_tm tt).
Definition csF : ctors sysF 0 := @pair (ctor ty_s 0) _ (fun K v => tyvar v) (@pair (ctor tm_s 1) unit (fun K v => tmvar v) tt).

Lemma ty_laws : kl_laws sysF ksF csF ty_s kl_ty.
Proof. kleisli_laws. Qed.

Lemma tm_laws : kl_laws sysF ksF csF tm_s kl_tm.
Proof. pose proof ty_laws. kleisli_laws. Qed.

Lemma sysF_vars : kl_vars sysF ksF csF.
Proof. kleisli_vars. Qed.
