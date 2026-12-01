(** The full-vector design on System F: the Kleisli functions as the user
    writes them, a term-only substitution leaving the types alone, and the
    laws, by [kleisli_laws]: each case a lemma of [MultiLaws.v] or the
    induction hypothesis. *)
From Stdlib Require Import List StrictProp Lia.
From ShiftedNames.Core Require Import Strict Label Var Adjustment Scoped Indexed Syntax.
From ShiftedNames.Core Require Import Multi MultiLaws.
Import ListNotations.

Inductive ty (N : nat) : Type := tyvar (v : var N) | tyarr (A B : ty N) | tyall (B : ty (S N)).
Inductive tm (N K : nat) : Type :=
| tmvar (v : var K) | lam (A : ty N) (b : tm N (S K)) | app (t u : tm N K) | tlam (b : tm (S N) K) | tapp (t : tm N K) (A : ty N).
Arguments tyvar {N} v. Arguments tyarr {N} A B. Arguments tyall {N} B.
Arguments tmvar {N K} v. Arguments lam {N K} A b. Arguments app {N K} t u. Arguments tlam {N K} b. Arguments tapp {N K} t A.

(** Types are sort 0, terms sort 1: each sort's family, by the sorts it has. *)
Definition ty_s : fam 2 := mkfam [0] ty.
Definition tm_s : fam 2 := mkfam [0; 1] tm.
Definition sysF := [ty_s; tm_s].
Notation sub := (Multi.sub sysF).

Fixpoint kl_ty [K L] (f : sub ty_s K L) (A : ty @ K) : ty @ L :=
  match A with
  | tyvar v => at_var 0 f tyvar v
  | tyarr A B => tyarr (kl_ty f A) (kl_ty f B)
  | tyall A => tyall (kl_ty (up 0 f) A)
  end.

Fixpoint kl_tm [K L] (f : sub tm_s K L) (t : tm @ K) : tm @ L :=
  match t with
  | tmvar v => at_var 1 f tmvar v
  | lam A u => lam (on f kl_ty A) (kl_tm (up 1 f) u)
  | app t u => app (kl_tm f t) (kl_tm f u)
  | tlam u => tlam (kl_tm (up 0 f) u)
  | tapp t A => tapp (kl_tm f t) (on f kl_ty A)
  end.

(** A term-only substitution: the types are not entered. *)
Section TermOnly.
Context (B M : vec 2) (h : forall K L, kdesc [true; true] [false; true] B M K L -> var (get 2 1 K) -> tm @ L).
Definition sabsurd {A : Type} (H : sEmpty) : A := match H with end.
Definition fterm : morph sysF [false; true] B M := pair (fun H => sabsurd H) (pair (fun _ => h) tt).
Definition st : sub tm_s B (merge [false; true] 2 B M) :=
  @mksub 2 sysF tm_s B (merge [false; true] 2 B M) [false; true] B M fterm (here [false; true] 2 B M).
Goal forall (A : ty (first B)) (u : tm (first B) (S (first (second B)))),
  kl_tm st (lam A u) = lam A (kl_tm (up 1 st) u).
Proof. intros. cbn. reflexivity. Qed.
End TermOnly.
(** ** The laws: one tactic each, given the laws of the families inside *)
Definition ksF : klts sysF sysF := pair kl_ty (pair kl_tm tt).
Definition csF : ctors sysF 0 := @pair (ctor ty_s 0) _ (fun K v => tyvar v) (@pair (ctor tm_s 1) unit (fun K v => tmvar v) tt).

Lemma ty_laws : kl_laws sysF ksF csF ty_s kl_ty.
Proof. kleisli_laws. Qed.

Lemma tm_laws : kl_laws sysF ksF csF tm_s kl_tm.
Proof. pose proof ty_laws. kleisli_laws. Qed.
