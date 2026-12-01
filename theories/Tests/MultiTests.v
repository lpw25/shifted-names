(** The full-vector design on System F: the Kleisli functions as the user
    writes them, and a term-only substitution leaving the types alone. *)
From Stdlib Require Import List StrictProp.
From ShiftedNames.Core Require Import Strict Label Var Adjustment Scoped Indexed Syntax.
From ShiftedNames.Core Require Import Multi.
Import ListNotations.

Inductive ty (N : nat) : Type := tyvar (v : var N) | tyarr (A B : ty N) | tyall (B : ty (S N)).
Inductive tm (N K : nat) : Type :=
| tmvar (v : var K) | lam (A : ty N) (b : tm N (S K)) | app (t u : tm N K) | tlam (b : tm (S N) K) | tapp (t : tm N K) (A : ty N).
Arguments tyvar {N} v. Arguments tyarr {N} A B. Arguments tyall {N} B.
Arguments tmvar {N K} v. Arguments lam {N K} A b. Arguments app {N K} t u. Arguments tlam {N K} b. Arguments tapp {N K} t A.

(** Types 0, terms 1: each sort's family, its sorts, its place among them. *)
Definition sysF : list (sinfo 2) := [@Build_sinfo 2 [true; false] 0 ty; @Build_sinfo 2 [true; true] 1 tm].

Fixpoint kl_ty {S0 B M} (f : morph sysF S0 B M) {K L} (x : kdesc [true; false] S0 B M K L) (A : ty @ K) {struct A} : ty @ L :=
  match A with
  | tyvar v => at_var sysF 0 f x (fun K' v => tyvar v) v
  | tyarr A1 A2 => tyarr (kl_ty f x A1) (kl_ty f x A2)
  | tyall A => tyall (kl_ty f (under 0 x) A)
  end.

Fixpoint kl_tm {S0 B M} (f : morph sysF S0 B M) {K L} (x : kdesc [true; true] S0 B M K L) (t : tm @ K) {struct t} : tm @ L :=
  match t with
  | tmvar v => at_var sysF 1 f x (fun K' v => tmvar v) v
  | lam A u => lam (on [true; false] x (kl_ty f) A) (kl_tm f (under 1 x) u)
  | app t u => app (kl_tm f x t) (kl_tm f x u)
  | tlam u => tlam (kl_tm f (under 0 x) u)
  | tapp t A => tapp (kl_tm f x t) (on [true; false] x (kl_ty f) A)
  end.

(** A term-only substitution: the types are not entered. *)
Section TermOnly.
Context (B M : vec 2) (h : forall K L, kdesc [true; true] [false; true] B M K L -> var (get 2 1 K) -> tm @ L).
Definition sabsurd {A : Type} (H : sEmpty) : A := match H with end.
Definition fterm : morph sysF [false; true] B M :=
  pair (fun H => sabsurd H) (pair (fun _ => h) tt).
Goal forall (A : ty (first B)) (u : tm (first B) (S (first (second B)))),
  kl_tm fterm (here _ 2 B M) (lam A u) = lam A (kl_tm fterm (under 1 (here _ 2 B M)) u).
Proof. intros. cbn. reflexivity. Qed.
End TermOnly.
