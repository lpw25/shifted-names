(** * Tests of the sorts library

    Shapes the examples do not cover: masks over three sorts, three
    mutually inductive families proved together, and the commuting law of
    two sorts with a third between them. *)

From Stdlib Require Import Arith List StrictProp.
From ShiftedNames.Core Require Import Label Var Scoped Indexed Sorts Subst Commute.
From ShiftedNames.Examples Require Import SystemF.

(** ** One mask, any focus

    Three sorts, the inner family having the first and third: focused on
    any of them, the left part (nearest first) and the right part are read
    off by computation. *)
Definition keep13 : mask := true :: false :: true :: nil.

Example mask_at_0 : tl_of keep13 0 = tid /\ tr_of keep13 0 2 = tskip tid.
Proof. split; reflexivity. Qed.

Example mask_at_2 : tl_of keep13 2 = tskip tid /\ tr_of keep13 2 0 = tid.
Proof. split; reflexivity. Qed.

Example zsub_at_2 (r k : nat) x : zsub keep13 (pair (pair r (pair k tt)) (pair x tt) : scopes 2 0) = pair (pair k tt) (pair x tt).
Proof. reflexivity. Qed.

(** The one sort kept. *)
Definition keep1 : mask := cons true nil.

(** ** Three families: computations push onto stacks

    Values, computations and stacks, mutually inductive: the three
    records proved together by their combined scheme. *)
Inductive v3 (N : nat) : Type :=
| v3var (v : var N) | v3thunk (c : c3 N)
with c3 (N : nat) : Type :=
| c3ret (v : v3 N) | c3lam (c : c3 (S N)) | c3push (c : c3 N) (k : s3 N)
with s3 (N : nat) : Type :=
| s3nil | s3arg (v : v3 N) (k : s3 N) | s3bind (c : c3 (S N)) (k : s3 N).
Arguments v3var {N} v. Arguments v3thunk {N} c. Arguments c3ret {N} v. Arguments c3lam {N} c.
Arguments c3push {N} c k. Arguments s3nil {N}. Arguments s3arg {N} v k. Arguments s3bind {N} c k.

Scheme v3_mut := Induction for v3 Sort Prop with c3_mut := Induction for c3 Sort Prop with s3_mut := Induction for s3 Sort Prop.
Combined Scheme vcs_mut from v3_mut, c3_mut, s3_mut.

Fixpoint kl_v3 {B M} (f : morph 0 0 v3 B M) {K L} (x : descent 0 0 B M K L) (v : v3 @ K) : v3 @ out K L :=
  match v with v3var v => f K L x v | v3thunk c => v3thunk (kl_c3 f x c) end
with kl_c3 {B M} (f : morph 0 0 v3 B M) {K L} (x : descent 0 0 B M K L) (c : c3 @ K) : c3 @ out K L :=
  match c with
  | c3ret v => c3ret (kl_v3 f x v)
  | c3lam c => c3lam (kl_c3 f (under 0 x) c)
  | c3push c k => c3push (kl_c3 f x c) (kl_s3 f x k)
  end
with kl_s3 {B M} (f : morph 0 0 v3 B M) {K L} (x : descent 0 0 B M K L) (k : s3 @ K) : s3 @ out K L :=
  match k with
  | s3nil => s3nil
  | s3arg v k => s3arg (kl_v3 f x v) (kl_s3 f x k)
  | s3bind c k => s3bind (kl_c3 f (under 0 x) c) (kl_s3 f x k)
  end.

Goal sort_laws 0 0 v3 (fun K v => v3var v) (@kl_v3)
     /\ fam_laws 0 0 keep1 v3 (fun K v => v3var v) (@kl_v3) c3 (@kl_c3)
     /\ fam_laws 0 0 keep1 v3 (fun K v => v3var v) (@kl_v3) s3 (@kl_s3).
Proof. kleisli_induction with vcs_mut. Qed.

(** ** A sort in between: types (0) past terms (2), regions (1) between *)

Inductive tm3 (N R K : nat) : Type :=
| var3 (v : var K)
| lam3 (A : ty N) (b : tm3 N R (S K))
| app3 (t u : tm3 N R K)
| rlam3 (b : tm3 N (S R) K)
| tlam3 (b : tm3 (S N) R K).

Arguments var3 {N R K} v.
Arguments lam3 {N R K} A b.
Arguments app3 {N R K} t u.
Arguments rlam3 {N R K} b.
Arguments tlam3 {N R K} b.

(** The user's two Kleisli functions. *)
Fixpoint kl_tm3 {B M} (f : morph 2 0 tm3 B M) {K L} (x : descent 2 0 B M K L) (t : tm3 @ K) : tm3 @ out K L :=
  match t with
  | var3 v => f K L x v
  | lam3 A u => lam3 A (kl_tm3 f (under 2 x) u)
  | app3 t u => app3 (kl_tm3 f x t) (kl_tm3 f x u)
  | rlam3 u => rlam3 (kl_tm3 f (under 1 x) u)
  | tlam3 u => tlam3 (kl_tm3 f (under 0 x) u)
  end.

Fixpoint kl_tm3ty {B : scopes 0 2} {M} (f : morph 0 0 ty _ M) {K L} (x : descent 0 2 B M K L) (t : tm3 @ K) : tm3 @ out K L :=
  match t with
  | var3 v => var3 v
  | lam3 A u => lam3 (kl_ty f x‹+ - -› A) (kl_tm3ty f (under 2 x) u)
  | app3 t u => app3 (kl_tm3ty f x t) (kl_tm3ty f x u)
  | rlam3 u => rlam3 (kl_tm3ty f (under 1 x) u)
  | tlam3 u => tlam3 (kl_tm3ty f (under 0 x) u)
  end.

Definition tm3_types_terms := register 3 0 2 (uncurry 3 tm3) (@kl_tm3ty) (@kl_tm3) (fun (K : scopes 2 0) (v : var (focus K)) => (var3 v : tm3 @ K)).

Theorem tm3_commute : commute tm3_types_terms.
Proof. commute_proof. Qed.
