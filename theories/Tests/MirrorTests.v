(** System F with its sorts the other way round: terms 0, types 1
    ([tm K N]).  The term substitution's other sort is to its right; its
    weakening is found by search, from the pair's law stated on the
    mirror ([Rev.v]).  The examples are [SystemF.v]'s. *)
From Stdlib Require Import Arith List StrictProp.
From ShiftedNames.Core Require Import Label Var Adjustment Laws Scoped Indexed Syntax Sorts Subst PMap Pair Weak Rev Names SubstNames.

Inductive ty (N : nat) : Type := tyvar (v : var N) | tyarr (A B : ty N) | tyall (B : ty (S N)).
Arguments tyvar {N} v. Arguments tyarr {N} A B. Arguments tyall {N} B.
Inductive tm (K N : nat) : Type :=
| tmvar (v : var K) | lam (A : ty N) (b : tm (S K) N) | app (t u : tm K N) | tlam (b : tm K (S N)) | tapp (t : tm K N) (A : ty N).
Arguments tmvar {K N} v. Arguments lam {K N} A b. Arguments app {K N} t u. Arguments tlam {K N} b. Arguments tapp {K N} t A.

Fixpoint kl_ty {B M} (f : morph 0 0 ty B M) {K L} (x : descent 0 0 B M K L) (A : ty @ K) : ty @ out K L :=
  match A with tyvar v => f K L x v | tyarr A A' => tyarr (kl_ty f x A) (kl_ty f x A') | tyall A => tyall (kl_ty f (under 0 x) A) end.
Fixpoint kl_tm {B M} (f : morph 0 1 tm B M) {K L} (x : descent 0 1 B M K L) (t : tm @ K) : tm @ out K L :=
  match t with
  | tmvar v => f K L x v | lam A u => lam A (kl_tm f (under 0 x) u) | app t u => app (kl_tm f x t) (kl_tm f x u)
  | tlam u => tlam (kl_tm f (under 1 x) u) | tapp t A => tapp (kl_tm f x t) A end.
Definition ty_in_tm : mask := false :: true :: nil.
#[export] Typeclasses Transparent ty_in_tm.
Fixpoint kl_tmty {B : scopes 1 0} {M} (f : morph 0 0 ty _ M) {K L} (x : descent 1 0 B M K L) (t : tm @ K) : tm @ out K L :=
  match t with
  | tmvar v => tmvar v | lam A u => lam (kl_ty f x‹- +› A) (kl_tmty f (under 0 x) u) | app t u => app (kl_tmty f x t) (kl_tmty f x u)
  | tlam u => tlam (kl_tmty f (under 1 x) u) | tapp t A => tapp (kl_tmty f x t) (kl_ty f x‹- +› A) end.

Definition ty_laws : sort_laws 0 0 ty (fun K v => tyvar v) (@kl_ty). Proof. kleisli_induction. Defined.
Definition tm_laws : sort_laws 0 1 tm (fun K v => tmvar v) (@kl_tm). Proof. kleisli_induction. Defined.
Definition tmty_laws : fam_laws 1 0 ty_in_tm ty (fun K v => tyvar v) (@kl_ty) tm (@kl_tmty). Proof. kleisli_induction using ty_laws. Defined.
#[export] Instance ty_kl : SortKleisli 0 0 ty := @kl_ty.
#[export] Instance ty_sy : SortSyntax 0 0 ty := {| svar K v := tyvar v; slaws := ty_laws; sweak := _ |}.
#[export] Instance tm_kl : SortKleisli 0 1 tm := @kl_tm.
#[export] Instance tmty_kl : FamKleisli 1 0 ty_in_tm ty tm := @kl_tmty.
#[export] Instance tmty_sy : FamSyntax 1 0 ty_in_tm ty tm := tmty_laws.


(** The pair's law, types (right of terms) past terms: the law on the
    mirror, where types are left of terms. *)
#[export] Instance tm_ty_commute : Commute (a := 0) (b := 0) 0 (mirror tm) (fun K v => tmvar v).
Proof. commute_proof. Qed.

(** The weakening (other sort to the right) is the mirror's. *)
#[export] Instance tm_sy : SortSyntax 0 1 tm := {| svar K v := tmvar v; slaws := tm_laws; sweak := _ |}.

Notation tsub N M := (adj ty N M).
Notation sub K K' N := (adj (fun k => tm k N) K K').
Notation "A [ a ]" := ((sub0 (na := 0) (nb := 0) (F := ty) ⟪[] | 0 | []⟫ _ _ (a : adj ty _ _) A : ty _))
  (at level 1, left associativity, only parsing).
Notation "t {{ a }}" := ((fsub0 (aT := 1) (bT := 0) (s := ty_in_tm) (F := ty) (T := tm) ⟪[_] | 0 | []⟫ _ _ (a : adj ty _ _) t : tm _ _))
  (at level 1, left associativity, only parsing).
Notation "t [[ a ]]" := ((sub0 (na := 0) (nb := 1) (F := tm) ⟪[] | 0 | [_]⟫ _ _ a t : tm _ _))
  (at level 1, left associativity, only parsing).

Example tsub_tlam {N M K} (a : tsub N M) (b : tm K (S N)) :
  (tlam b) {{ a }} = tlam (b {{ lift a }}).
Proof. cbn; names; reflexivity. Qed.

Example sub_lam {N K K'} (a : sub K K' N) (A : ty N) (b : tm (S K) N) :
  (lam A b) [[a]] = lam A (b [[lift a]]).
Proof. cbn; names; reflexivity. Qed.

Example sub_fuse {N K K' K''} (a : sub K' K'' N) (b : sub K K' N) (t : tm K N) :
  t [[b]] [[a]] = t [[b ⨾ a]].
Proof. names; reflexivity. Qed.

Example sub_tlam {N K K'} (a : sub K K' N) (b : tm K (S N)) :
  (tlam b) [[a]] = tlam (b [[ (fun k (u : tm k N) => u {{ ⟦ \ · as _ ⟧ }}) <$> a ]]).
Proof. cbn; names; reflexivity. Qed.

Example sub_tlam_compose {N K K' K''} (a1 : sub K K' N) (a2 : sub K' K'' N) (b : tm K (S N)) :
  (tlam b) [[a1]] [[a2]] = (tlam b) [[a1 ⨾ a2]].
Proof. cbn; names; reflexivity. Qed.
