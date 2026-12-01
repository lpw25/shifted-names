(** The sorts in other orders: the constructions do not depend on it.

    System F with its sorts the other way round: terms 0, types 1
    ([tm K N]).  The term substitution's other sort is to its right: the
    pair's law is stated at a sort to the right ([SL]), and the
    weakening's facts are found from it.  The examples are [SystemF.v]'s;
    then the same for [Regions.v] reversed, and with terms between types
    and regions. *)
From Stdlib Require Import Arith List StrictProp.
From ShiftedNames.Core Require Import Label Var Adjustment Laws Scoped Indexed Syntax Sorts Subst PMap Pair Weak Names SubstNames.

Module F.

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
#[local] Typeclasses Transparent ty_in_tm.
Fixpoint kl_tmty {B : scopes 1 0} {M} (f : morph 0 0 ty _ M) {K L} (x : descent 1 0 B M K L) (t : tm @ K) : tm @ out K L :=
  match t with
  | tmvar v => tmvar v | lam A u => lam (kl_ty f x‹- +› A) (kl_tmty f (under 0 x) u) | app t u => app (kl_tmty f x t) (kl_tmty f x u)
  | tlam u => tlam (kl_tmty f (under 1 x) u) | tapp t A => tapp (kl_tmty f x t) (kl_ty f x‹- +› A) end.

Definition ty_laws : sort_laws 0 0 ty (fun K v => tyvar v) (@kl_ty). Proof. kleisli_induction. Defined.
Definition tm_laws : sort_laws 0 1 tm (fun K v => tmvar v) (@kl_tm). Proof. kleisli_induction. Defined.
Definition tmty_laws : fam_laws 1 0 ty_in_tm ty (fun K v => tyvar v) (@kl_ty) tm (@kl_tmty). Proof. kleisli_induction using ty_laws. Defined.
#[local] Instance ty_kl : SortKleisli 0 0 ty := @kl_ty.
#[local] Instance ty_sy : SortSyntax 0 0 ty := {| svar K v := tyvar v; slaws := ty_laws |}.
#[local] Instance tm_kl : SortKleisli 0 1 tm := @kl_tm.
#[local] Instance tmty_kl : FamKleisli 1 0 ty_in_tm ty tm := @kl_tmty.
#[local] Instance tmty_sy : FamSyntax 1 0 ty_in_tm ty tm := tmty_laws.


(** The pair's law, types (right of terms) past terms. *)
#[local] Instance tm_ty_commute : Commute (a := 0) (b := 0) SL 0 tm (fun K v => tmvar v).
Proof. commute_proof. Qed.

#[local] Instance tm_sy : SortSyntax 0 1 tm := {| svar K v := tmvar v; slaws := tm_laws |}.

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

(** A type substitution outside a term substitution, pushed inside it by
    the pair's law. *)
Example comm_sub {N M K K'} (b : tsub N M) (a : sub K K' N) (t : tm K N) :
  t [[a]] {{b}} = t {{b}} [[ (fun k (u : tm k N) => u {{ b }}) <$> a ]].
Proof. names; reflexivity. Qed.

End F.


(** System F with regions, its sorts the other way round: terms 0, types
    1, regions 2.  Two other sorts to the right of terms; the types'
    family function in terms has a carrier with two sorts. *)
Module R.

Inductive rg (R : nat) : Type := rvar (v : var R) | rheap.
Inductive ty (N R : nat) : Type :=
| tyvar (v : var N) | tyarr (A B : ty N R) | tyref (r : rg R) (A : ty N R) | tyall (B : ty (S N) R) | tyrall (B : ty N (S R)).
Inductive tm (K N R : nat) : Type :=
| tmvar (v : var K) | lam (A : ty N R) (b : tm (S K) N R) | app (t u : tm K N R) | tlam (b : tm K (S N) R)
| tapp (t : tm K N R) (A : ty N R) | rlam (b : tm K N (S R)) | rapp (t : tm K N R) (r : rg R).
Arguments rvar {R} v. Arguments rheap {R}.
Arguments tyvar {N R} v. Arguments tyarr {N R} A B. Arguments tyref {N R} r A. Arguments tyall {N R} B. Arguments tyrall {N R} B.
Arguments tmvar {K N R} v. Arguments lam {K N R} A b. Arguments app {K N R} t u. Arguments tlam {K N R} b.
Arguments tapp {K N R} t A. Arguments rlam {K N R} b. Arguments rapp {K N R} t r.

Definition kl_rg {B M} (f : morph 0 0 rg B M) {K L} (x : descent 0 0 B M K L) (r : rg @ K) : rg @ out K L :=
  match r with rvar v => f K L x v | rheap => rheap end.
Fixpoint kl_tyrg {B : scopes 1 0} {M} (f : morph 0 0 rg _ M) {K L} (x : descent 1 0 B M K L) (A : ty @ K) : ty @ out K L :=
  match A with
  | tyvar v => tyvar v | tyarr A A' => tyarr (kl_tyrg f x A) (kl_tyrg f x A')
  | tyref r A => tyref (kl_rg f x‹- +› r) (kl_tyrg f x A)
  | tyall A => tyall (kl_tyrg f (under 0 x) A) | tyrall A => tyrall (kl_tyrg f (under 1 x) A) end.
Fixpoint kl_ty {B M} (f : morph 0 1 ty B M) {K L} (x : descent 0 1 B M K L) (A : ty @ K) : ty @ out K L :=
  match A with
  | tyvar v => f K L x v | tyarr A A' => tyarr (kl_ty f x A) (kl_ty f x A') | tyref r A => tyref r (kl_ty f x A)
  | tyall A => tyall (kl_ty f (under 0 x) A) | tyrall A => tyrall (kl_ty f (under 1 x) A) end.
Fixpoint kl_tm {B M} (f : morph 0 2 tm B M) {K L} (x : descent 0 2 B M K L) (t : tm @ K) : tm @ out K L :=
  match t with
  | tmvar v => f K L x v | lam A u => lam A (kl_tm f (under 0 x) u) | app t u => app (kl_tm f x t) (kl_tm f x u)
  | tlam u => tlam (kl_tm f (under 1 x) u) | tapp t A => tapp (kl_tm f x t) A
  | rlam u => rlam (kl_tm f (under 2 x) u) | rapp t r => rapp (kl_tm f x t) r end.
Fixpoint kl_tmty {B : scopes 1 1} {M} (f : morph 0 1 ty _ M) {K L} (x : descent 1 1 B M K L) (t : tm @ K) : tm @ out K L :=
  match t with
  | tmvar v => tmvar v | lam A u => lam (kl_ty f x‹- + +› A) (kl_tmty f (under 0 x) u) | app t u => app (kl_tmty f x t) (kl_tmty f x u)
  | tlam u => tlam (kl_tmty f (under 1 x) u) | tapp t A => tapp (kl_tmty f x t) (kl_ty f x‹- + +› A)
  | rlam u => rlam (kl_tmty f (under 2 x) u) | rapp t r => rapp (kl_tmty f x t) r end.
Fixpoint kl_tmrg {B : scopes 2 0} {M} (f : morph 0 0 rg _ M) {K L} (x : descent 2 0 B M K L) (t : tm @ K) : tm @ out K L :=
  match t with
  | tmvar v => tmvar v | lam A u => lam (kl_tyrg f x‹- + +› A) (kl_tmrg f (under 0 x) u) | app t u => app (kl_tmrg f x t) (kl_tmrg f x u)
  | tlam u => tlam (kl_tmrg f (under 1 x) u) | tapp t A => tapp (kl_tmrg f x t) (kl_tyrg f x‹- + +› A)
  | rlam u => rlam (kl_tmrg f (under 2 x) u) | rapp t r => rapp (kl_tmrg f x t) (kl_rg f x‹- - +› r) end.

Definition rg_laws : sort_laws 0 0 rg (fun K v => rvar v) (@kl_rg). Proof. kleisli_induction. Defined.
Definition rg_in_ty : mask := false :: true :: nil.
Definition ty_in_tm : mask := false :: true :: true :: nil.
Definition rg_in_tm : mask := false :: false :: true :: nil.
#[local] Typeclasses Transparent rg_in_ty ty_in_tm rg_in_tm.
Definition tyrg_laws : fam_laws 1 0 rg_in_ty rg (fun K v => rvar v) (@kl_rg) ty (@kl_tyrg). Proof. kleisli_induction using rg_laws. Defined.
Definition ty_laws : sort_laws 0 1 ty (fun K v => tyvar v) (@kl_ty). Proof. kleisli_induction. Defined.
Definition tm_laws : sort_laws 0 2 tm (fun K v => tmvar v) (@kl_tm). Proof. kleisli_induction. Defined.
Definition tmty_laws : fam_laws 1 1 ty_in_tm ty (fun K v => tyvar v) (@kl_ty) tm (@kl_tmty). Proof. kleisli_induction using ty_laws. Defined.
Definition tmrg_laws : fam_laws 2 0 rg_in_tm rg (fun K v => rvar v) (@kl_rg) tm (@kl_tmrg). Proof. kleisli_induction using rg_laws and tyrg_laws. Defined.

#[local] Instance rg_kl : SortKleisli 0 0 rg := @kl_rg.
#[local] Instance rg_sy : SortSyntax 0 0 rg := {| svar K v := rvar v; slaws := rg_laws |}.
#[local] Instance tyrg_kl : FamKleisli 1 0 rg_in_ty rg ty := @kl_tyrg.
#[local] Instance tyrg_sy : FamSyntax 1 0 rg_in_ty rg ty := tyrg_laws.
#[local] Instance ty_kl : SortKleisli 0 1 ty := @kl_ty.
#[local] Instance ty_rg_commute : Commute (a := 0) (b := 0) SL 0 ty (fun K v => tyvar v).
Proof. commute_proof. Qed.
#[local] Instance ty_sy : SortSyntax 0 1 ty := {| svar K v := tyvar v; slaws := ty_laws |}.
#[local] Instance tmty_kl : FamKleisli 1 1 ty_in_tm ty tm := @kl_tmty.
#[local] Instance tmty_sy : FamSyntax 1 1 ty_in_tm ty tm := tmty_laws.
#[local] Instance tmrg_kl : FamKleisli 2 0 rg_in_tm rg tm := @kl_tmrg.
#[local] Instance tmrg_sy : FamSyntax 2 0 rg_in_tm rg tm := tmrg_laws.
#[local] Instance tm_kl : SortKleisli 0 2 tm := @kl_tm.
#[local] Instance tm_ty_commute : Commute (a := 0) (b := 1) SL 0 tm (fun K v => tmvar v).
Proof. commute_proof. Qed.
#[local] Instance tm_rg_commute : Commute (a := 1) (b := 0) SL 1 tm (fun K v => tmvar v).
Proof. commute_proof. Qed.
#[local] Instance tm_rg_ty_commute : CommuteF (a := 1) (b := 0) (d := SL) (q := 0) (T := tm) tmty_kl.
Proof. commuteF_proof. Qed.
#[local] Instance tm_sy : SortSyntax 0 2 tm := {| svar K v := tmvar v; slaws := tm_laws |}.

Notation rsub R R' := (adj rg R R').
Notation tsub N M R := (adj (fun n => ty n R) N M).
Notation sub K K' N R := (adj (fun k => tm k N R) K K').
Notation "A [ a ]" := ((sub0 (na := 0) (nb := 1) (F := ty) ⟪[] | 0 | [_]⟫ _ _ a A : ty _ _))
  (at level 1, left associativity, only parsing).
Notation "A ⦃ r ⦄" := ((fsub0 (aT := 1) (bT := 0) (s := rg_in_ty) (F := rg) (T := ty) ⟪[_] | 0 | []⟫ _ _ (r : adj rg _ _) A : ty _ _))
  (at level 1, left associativity, only parsing).
Notation "t [[ a ]]" := ((sub0 (na := 0) (nb := 2) (F := tm) ⟪[] | 0 | [_; _]⟫ _ _ a t : tm _ _ _))
  (at level 1, left associativity, only parsing).
Notation "t {{ a }}" := ((fsub0 (aT := 1) (bT := 1) (s := ty_in_tm) (F := ty) (T := tm) ⟪[_] | 0 | [_]⟫ _ _ a t : tm _ _ _))
  (at level 1, left associativity, only parsing).
Notation "t ⦃⦃ r ⦄⦄" := ((fsub0 (aT := 2) (bT := 0) (s := rg_in_tm) (F := rg) (T := tm) ⟪[_; _] | 0 | []⟫ _ _ (r : adj rg _ _) t : tm _ _ _))
  (at level 1, left associativity, only parsing).

Example rsub_tyrall {R R' N} (r : rsub R R') (A : ty N (S R)) :
  (tyrall A) ⦃ r ⦄ = tyrall (A ⦃ lift r ⦄).
Proof. cbn; names; reflexivity. Qed.

Example tsub_tyrall {R N M} (a : tsub N M R) (A : ty N (S R)) :
  (tyrall A) [ a ] = tyrall (A [ (fun k (B : ty k R) => B ⦃ ⟦ \ · as _ ⟧ ⦄) <$> a ]).
Proof. cbn; names; reflexivity. Qed.

Example tsub_rlam {R N M K} (a : tsub N M R) (b : tm K N (S R)) :
  (rlam b) {{ a }} = rlam (b {{ (fun k (B : ty k R) => B ⦃ ⟦ \ · as _ ⟧ ⦄) <$> a }}).
Proof. cbn; names; reflexivity. Qed.

Example sub_rlam {R N K K'} (a : sub K K' N R) (b : tm K N (S R)) :
  (rlam b) [[ a ]] = rlam (b [[ (fun k (u : tm k N R) => u ⦃⦃ ⟦ \ · as _ ⟧ ⦄⦄) <$> a ]]).
Proof. cbn; names; reflexivity. Qed.

Example sub_tlam {R N K K'} (a : sub K K' N R) (b : tm K (S N) R) :
  (tlam b) [[ a ]] = tlam (b [[ (fun k (u : tm k N R) => u {{ ⟦ \ · as _ ⟧ }}) <$> a ]]).
Proof. cbn; names; reflexivity. Qed.

Example sub_rlam_compose {R N K K' K''} (a1 : sub K K' N R) (a2 : sub K' K'' N R) (b : tm K (S N) (S R)) :
  (rlam (tlam b)) [[a1]] [[a2]] = (rlam (tlam b)) [[a1 ⨾ a2]].
Proof. cbn; names; reflexivity. Qed.

End R.

(** System F with regions, terms between: types 0, terms 1, regions 2
    ([tm N K R]).  Terms have one other sort on each side; types' carrier
    in terms keeps regions, on the far side of terms. *)
Module M.

Inductive rg (R : nat) : Type := rvar (v : var R) | rheap.
Inductive ty (N R : nat) : Type :=
| tyvar (v : var N) | tyarr (A B : ty N R) | tyref (r : rg R) (A : ty N R) | tyall (B : ty (S N) R) | tyrall (B : ty N (S R)).
Inductive tm (N K R : nat) : Type :=
| tmvar (v : var K) | lam (A : ty N R) (b : tm N (S K) R) | app (t u : tm N K R) | tlam (b : tm (S N) K R)
| tapp (t : tm N K R) (A : ty N R) | rlam (b : tm N K (S R)) | rapp (t : tm N K R) (r : rg R).
Arguments rvar {R} v. Arguments rheap {R}.
Arguments tyvar {N R} v. Arguments tyarr {N R} A B. Arguments tyref {N R} r A. Arguments tyall {N R} B. Arguments tyrall {N R} B.
Arguments tmvar {N K R} v. Arguments lam {N K R} A b. Arguments app {N K R} t u. Arguments tlam {N K R} b.
Arguments tapp {N K R} t A. Arguments rlam {N K R} b. Arguments rapp {N K R} t r.

Definition kl_rg {B M} (f : morph 0 0 rg B M) {K L} (x : descent 0 0 B M K L) (r : rg @ K) : rg @ out K L :=
  match r with rvar v => f K L x v | rheap => rheap end.
Fixpoint kl_tyrg {B : scopes 1 0} {M} (f : morph 0 0 rg _ M) {K L} (x : descent 1 0 B M K L) (A : ty @ K) : ty @ out K L :=
  match A with
  | tyvar v => tyvar v | tyarr A A' => tyarr (kl_tyrg f x A) (kl_tyrg f x A')
  | tyref r A => tyref (kl_rg f x‹- +› r) (kl_tyrg f x A)
  | tyall A => tyall (kl_tyrg f (under 0 x) A) | tyrall A => tyrall (kl_tyrg f (under 1 x) A) end.
Fixpoint kl_ty {B M} (f : morph 0 1 ty B M) {K L} (x : descent 0 1 B M K L) (A : ty @ K) : ty @ out K L :=
  match A with
  | tyvar v => f K L x v | tyarr A A' => tyarr (kl_ty f x A) (kl_ty f x A') | tyref r A => tyref r (kl_ty f x A)
  | tyall A => tyall (kl_ty f (under 0 x) A) | tyrall A => tyrall (kl_ty f (under 1 x) A) end.
Fixpoint kl_tm {B M} (f : morph 1 1 tm B M) {K L} (x : descent 1 1 B M K L) (t : tm @ K) : tm @ out K L :=
  match t with
  | tmvar v => f K L x v | lam A u => lam A (kl_tm f (under 1 x) u) | app t u => app (kl_tm f x t) (kl_tm f x u)
  | tlam u => tlam (kl_tm f (under 0 x) u) | tapp t A => tapp (kl_tm f x t) A
  | rlam u => rlam (kl_tm f (under 2 x) u) | rapp t r => rapp (kl_tm f x t) r end.
Fixpoint kl_tmty {B : scopes 0 2} {M} (f : morph 0 1 ty _ M) {K L} (x : descent 0 2 B M K L) (t : tm @ K) : tm @ out K L :=
  match t with
  | tmvar v => tmvar v | lam A u => lam (kl_ty f x‹+ - +› A) (kl_tmty f (under 1 x) u) | app t u => app (kl_tmty f x t) (kl_tmty f x u)
  | tlam u => tlam (kl_tmty f (under 0 x) u) | tapp t A => tapp (kl_tmty f x t) (kl_ty f x‹+ - +› A)
  | rlam u => rlam (kl_tmty f (under 2 x) u) | rapp t r => rapp (kl_tmty f x t) r end.
Fixpoint kl_tmrg {B : scopes 2 0} {M} (f : morph 0 0 rg _ M) {K L} (x : descent 2 0 B M K L) (t : tm @ K) : tm @ out K L :=
  match t with
  | tmvar v => tmvar v | lam A u => lam (kl_tyrg f x‹+ - +› A) (kl_tmrg f (under 1 x) u) | app t u => app (kl_tmrg f x t) (kl_tmrg f x u)
  | tlam u => tlam (kl_tmrg f (under 0 x) u) | tapp t A => tapp (kl_tmrg f x t) (kl_tyrg f x‹+ - +› A)
  | rlam u => rlam (kl_tmrg f (under 2 x) u) | rapp t r => rapp (kl_tmrg f x t) (kl_rg f x‹- - +› r) end.

Definition rg_laws : sort_laws 0 0 rg (fun K v => rvar v) (@kl_rg). Proof. kleisli_induction. Defined.
Definition rg_in_ty : mask := false :: true :: nil.
Definition ty_in_tm : mask := true :: false :: true :: nil.
Definition rg_in_tm : mask := false :: false :: true :: nil.
#[local] Typeclasses Transparent rg_in_ty ty_in_tm rg_in_tm.
Definition tyrg_laws : fam_laws 1 0 rg_in_ty rg (fun K v => rvar v) (@kl_rg) ty (@kl_tyrg). Proof. kleisli_induction using rg_laws. Defined.
Definition ty_laws : sort_laws 0 1 ty (fun K v => tyvar v) (@kl_ty). Proof. kleisli_induction. Defined.
Definition tm_laws : sort_laws 1 1 tm (fun K v => tmvar v) (@kl_tm). Proof. kleisli_induction. Defined.
Definition tmty_laws : fam_laws 0 2 ty_in_tm ty (fun K v => tyvar v) (@kl_ty) tm (@kl_tmty). Proof. kleisli_induction using ty_laws. Defined.
Definition tmrg_laws : fam_laws 2 0 rg_in_tm rg (fun K v => rvar v) (@kl_rg) tm (@kl_tmrg). Proof. kleisli_induction using rg_laws and tyrg_laws. Defined.

#[local] Instance rg_kl : SortKleisli 0 0 rg := @kl_rg.
#[local] Instance rg_sy : SortSyntax 0 0 rg := {| svar K v := rvar v; slaws := rg_laws |}.
#[local] Instance tyrg_kl : FamKleisli 1 0 rg_in_ty rg ty := @kl_tyrg.
#[local] Instance tyrg_sy : FamSyntax 1 0 rg_in_ty rg ty := tyrg_laws.
#[local] Instance ty_kl : SortKleisli 0 1 ty := @kl_ty.
#[local] Instance ty_rg_commute : Commute (a := 0) (b := 0) SL 0 ty (fun K v => tyvar v).
Proof. commute_proof. Qed.
#[local] Instance ty_sy : SortSyntax 0 1 ty := {| svar K v := tyvar v; slaws := ty_laws |}.
#[local] Instance tmty_kl : FamKleisli 0 2 ty_in_tm ty tm := @kl_tmty.
#[local] Instance tmty_sy : FamSyntax 0 2 ty_in_tm ty tm := tmty_laws.
#[local] Instance tmrg_kl : FamKleisli 2 0 rg_in_tm rg tm := @kl_tmrg.
#[local] Instance tmrg_sy : FamSyntax 2 0 rg_in_tm rg tm := tmrg_laws.
#[local] Instance tm_kl : SortKleisli 1 1 tm := @kl_tm.

(** Types past terms (terms to their right, next), regions past terms
    (terms to their left, next), and regions past types on terms (types
    beyond terms, from regions). *)
#[local] Instance tm_ty_commute : Commute (a := 0) (b := 1) SR 0 tm (fun K v => tmvar v).
Proof. commute_proof. Qed.
#[local] Instance tm_rg_commute : Commute (a := 1) (b := 0) SL 0 tm (fun K v => tmvar v).
Proof. commute_proof. Qed.
#[local] Instance tm_rg_ty_commute : CommuteF (a := 1) (b := 0) (d := SL) (q := 1) (T := tm) tmty_kl.
Proof. commuteF_proof. Qed.
#[local] Instance tm_sy : SortSyntax 1 1 tm := {| svar K v := tmvar v; slaws := tm_laws |}.

Notation rsub R R' := (adj rg R R').
Notation tsub N M R := (adj (fun n => ty n R) N M).
Notation sub K K' N R := (adj (fun k => tm N k R) K K').
Notation "A [ a ]" := ((sub0 (na := 0) (nb := 1) (F := ty) ⟪[] | 0 | [_]⟫ _ _ a A : ty _ _))
  (at level 1, left associativity, only parsing).
Notation "A ⦃ r ⦄" := ((fsub0 (aT := 1) (bT := 0) (s := rg_in_ty) (F := rg) (T := ty) ⟪[_] | 0 | []⟫ _ _ (r : adj rg _ _) A : ty _ _))
  (at level 1, left associativity, only parsing).
Notation "t [[ a ]]" := ((sub0 (na := 1) (nb := 1) (F := tm) ⟪[_] | 0 | [_]⟫ _ _ a t : tm _ _ _))
  (at level 1, left associativity, only parsing).
Notation "t {{ a }}" := ((fsub0 (aT := 0) (bT := 2) (s := ty_in_tm) (F := ty) (T := tm) ⟪[] | 0 | [_; _]⟫ _ _ a t : tm _ _ _))
  (at level 1, left associativity, only parsing).
Notation "t ⦃⦃ r ⦄⦄" := ((fsub0 (aT := 2) (bT := 0) (s := rg_in_tm) (F := rg) (T := tm) ⟪[_; _] | 0 | []⟫ _ _ (r : adj rg _ _) t : tm _ _ _))
  (at level 1, left associativity, only parsing).

Example tsub_tyrall {R N M} (a : tsub N M R) (A : ty N (S R)) :
  (tyrall A) [ a ] = tyrall (A [ (fun k (B : ty k R) => B ⦃ ⟦ \ · as _ ⟧ ⦄) <$> a ]).
Proof. cbn; names; reflexivity. Qed.

Example tsub_rlam {R N M K} (a : tsub N M R) (b : tm N K (S R)) :
  (rlam b) {{ a }} = rlam (b {{ (fun k (B : ty k R) => B ⦃ ⟦ \ · as _ ⟧ ⦄) <$> a }}).
Proof. cbn; names; reflexivity. Qed.

(** Term substitution under a binder of each other sort: its payloads
    weakened by that sort's substitution. *)
Example sub_rlam {R N K K'} (a : sub K K' N R) (b : tm N K (S R)) :
  (rlam b) [[ a ]] = rlam (b [[ (fun k (u : tm N k R) => u ⦃⦃ ⟦ \ · as _ ⟧ ⦄⦄) <$> a ]]).
Proof. cbn; names; reflexivity. Qed.

Example sub_tlam {R N K K'} (a : sub K K' N R) (b : tm (S N) K R) :
  (tlam b) [[ a ]] = tlam (b [[ (fun k (u : tm N k R) => u {{ ⟦ \ · as _ ⟧ }}) <$> a ]]).
Proof. cbn; names; reflexivity. Qed.

Example sub_rlam_compose {R N K K' K''} (a1 : sub K K' N R) (a2 : sub K' K'' N R) (b : tm (S N) K (S R)) :
  (rlam (tlam b)) [[a1]] [[a2]] = (rlam (tlam b)) [[a1 ⨾ a2]].
Proof. cbn; names; reflexivity. Qed.

End M.
