(** * System F with regions: three sorts

    Regions ([rg R]), types over regions ([ty R N]: references [tyref r
    A], quantification over types and over regions) and terms over both
    ([tm R N K]: abstraction over each sort, application to each).  The
    types' substitution has a carrier, types, that keeps a sort other
    than its focus: regions.  So a term substitution's payloads are
    weakened along region and type binders, and a type substitution's
    payloads along region binders. *)

From Stdlib Require Import Arith List StrictProp.
From ShiftedNames.Core Require Import Label Var Adjustment Laws Scoped Indexed Syntax Sorts Subst PMap Pair Weak Names SubstNames.

(** ** The syntax *)

Inductive rg (R : nat) : Type :=
| rvar (v : var R)
| rheap.

Inductive ty (R N : nat) : Type :=
| tyvar (v : var N)
| tyarr (A B : ty R N)
| tyref (r : rg R) (A : ty R N)
| tyall (B : ty R (S N))
| tyrall (B : ty (S R) N).

Inductive tm (R N K : nat) : Type :=
| tmvar (v : var K)
| lam (A : ty R N) (b : tm R N (S K))
| app (t u : tm R N K)
| tlam (b : tm R (S N) K)
| tapp (t : tm R N K) (A : ty R N)
| rlam (b : tm (S R) N K)
| rapp (t : tm R N K) (r : rg R).

Arguments rvar {R} v.
Arguments rheap {R}.
Arguments tyvar {R N} v.
Arguments tyarr {R N} A B.
Arguments tyref {R N} r A.
Arguments tyall {R N} B.
Arguments tyrall {R N} B.
Arguments tmvar {R N K} v.
Arguments lam {R N K} A b.
Arguments app {R N K} t u.
Arguments tlam {R N K} b.
Arguments tapp {R N K} t A.
Arguments rlam {R N K} b.
Arguments rapp {R N K} t r.

(** ** The user's Kleisli functions

    Sorts: regions 0, types 1, terms 2. *)

Definition kl_rg {B M} (f : morph 0 0 rg B M) {K L} (x : descent 0 0 B M K L) (r : rg @ K) : rg @ out K L :=
  match r with
  | rvar v => f K L x v
  | rheap => rheap
  end.

(** Regions inside types. *)
Fixpoint kl_tyrg {B : scopes 0 1} {M} (f : morph 0 0 rg _ M) {K L} (x : descent 0 1 B M K L) (A : ty @ K) : ty @ out K L :=
  match A with
  | tyvar v => tyvar v
  | tyarr A A' => tyarr (kl_tyrg f x A) (kl_tyrg f x A')
  | tyref r A => tyref (kl_rg f x‹+ -› r) (kl_tyrg f x A)
  | tyall A => tyall (kl_tyrg f (under 1 x) A)
  | tyrall A => tyrall (kl_tyrg f (under 0 x) A)
  end.

Fixpoint kl_ty {B M} (f : morph 1 0 ty B M) {K L} (x : descent 1 0 B M K L) (A : ty @ K) : ty @ out K L :=
  match A with
  | tyvar v => f K L x v
  | tyarr A A' => tyarr (kl_ty f x A) (kl_ty f x A')
  | tyref r A => tyref r (kl_ty f x A)
  | tyall A => tyall (kl_ty f (under 1 x) A)
  | tyrall A => tyrall (kl_ty f (under 0 x) A)
  end.

Fixpoint kl_tm {B M} (f : morph 2 0 tm B M) {K L} (x : descent 2 0 B M K L) (t : tm @ K) : tm @ out K L :=
  match t with
  | tmvar v => f K L x v
  | lam A u => lam A (kl_tm f (under 2 x) u)
  | app t u => app (kl_tm f x t) (kl_tm f x u)
  | tlam u => tlam (kl_tm f (under 1 x) u)
  | tapp t A => tapp (kl_tm f x t) A
  | rlam u => rlam (kl_tm f (under 0 x) u)
  | rapp t r => rapp (kl_tm f x t) r
  end.

(** Types inside terms. *)
Fixpoint kl_tmty {B : scopes 1 1} {M} (f : morph 1 0 ty _ M) {K L} (x : descent 1 1 B M K L) (t : tm @ K) : tm @ out K L :=
  match t with
  | tmvar v => tmvar v
  | lam A u => lam (kl_ty f x‹+ + -› A) (kl_tmty f (under 2 x) u)
  | app t u => app (kl_tmty f x t) (kl_tmty f x u)
  | tlam u => tlam (kl_tmty f (under 1 x) u)
  | tapp t A => tapp (kl_tmty f x t) (kl_ty f x‹+ + -› A)
  | rlam u => rlam (kl_tmty f (under 0 x) u)
  | rapp t r => rapp (kl_tmty f x t) r
  end.

(** Regions inside terms: in the types inside, and directly. *)
Fixpoint kl_tmrg {B : scopes 0 2} {M} (f : morph 0 0 rg _ M) {K L} (x : descent 0 2 B M K L) (t : tm @ K) : tm @ out K L :=
  match t with
  | tmvar v => tmvar v
  | lam A u => lam (kl_tyrg f x‹+ + -› A) (kl_tmrg f (under 2 x) u)
  | app t u => app (kl_tmrg f x t) (kl_tmrg f x u)
  | tlam u => tlam (kl_tmrg f (under 1 x) u)
  | tapp t A => tapp (kl_tmrg f x t) (kl_tyrg f x‹+ + -› A)
  | rlam u => rlam (kl_tmrg f (under 0 x) u)
  | rapp t r => rapp (kl_tmrg f x t) (kl_rg f x‹+ - -› r)
  end.

(** ** Their laws *)

Definition rg_laws : sort_laws 0 0 rg (fun K v => rvar v) (@kl_rg).
Proof. kleisli_induction. Defined.

Definition rg_in_ty : mask := true :: false :: nil.
Definition ty_in_tm : mask := true :: true :: false :: nil.
Definition rg_in_tm : mask := true :: false :: false :: nil.
#[export] Typeclasses Transparent rg_in_ty ty_in_tm rg_in_tm.

Definition tyrg_laws : fam_laws 0 1 rg_in_ty rg (fun K v => rvar v) (@kl_rg) ty (@kl_tyrg).
Proof. kleisli_induction using rg_laws. Defined.

Definition ty_laws : sort_laws 1 0 ty (fun K v => tyvar v) (@kl_ty).
Proof. kleisli_induction. Defined.

Definition tm_laws : sort_laws 2 0 tm (fun K v => tmvar v) (@kl_tm).
Proof. kleisli_induction. Defined.

Definition tmty_laws : fam_laws 1 1 ty_in_tm ty (fun K v => tyvar v) (@kl_ty) tm (@kl_tmty).
Proof. kleisli_induction using ty_laws. Defined.

Definition tmrg_laws : fam_laws 0 2 rg_in_tm rg (fun K v => rvar v) (@kl_rg) tm (@kl_tmrg).
Proof. kleisli_induction using rg_laws and tyrg_laws. Defined.

(** ** The instances *)

#[export] Instance rg_kl : SortKleisli 0 0 rg := @kl_rg.
#[export] Instance rg_sy : SortSyntax 0 0 rg := {| svar K v := rvar v; slaws := rg_laws; sweak := weak00 _ _ _ |}.
#[export] Instance tyrg_kl : FamKleisli 0 1 rg_in_ty rg ty := @kl_tyrg.
#[export] Instance tyrg_sy : FamSyntax 0 1 rg_in_ty rg ty := tyrg_laws.
#[export] Instance ty_kl : SortKleisli 1 0 ty := @kl_ty.

(** Regions past types, on types. *)
#[export] Instance ty_rg_commute : Commute (a := 0) (b := 0) 0 ty (fun K v => (tyvar v : ty @ K)).
Proof. commute_proof. Qed.

(** Type substitution: its payloads weakened past region binders. *)
#[export] Instance ty_sy : SortSyntax 1 0 ty :=
  {| svar K v := tyvar v; slaws := ty_laws; sweak := weak10 (fun K v => (tyvar v : ty @ K)) |}.

#[export] Instance tmty_kl : FamKleisli 1 1 ty_in_tm ty tm := @kl_tmty.
#[export] Instance tmty_sy : FamSyntax 1 1 ty_in_tm ty tm := tmty_laws.
#[export] Instance tmrg_kl : FamKleisli 0 2 rg_in_tm rg tm := @kl_tmrg.
#[export] Instance tmrg_sy : FamSyntax 0 2 rg_in_tm rg tm := tmrg_laws.
#[export] Instance tm_kl : SortKleisli 2 0 tm := @kl_tm.

(** Types past terms, and regions past terms, on terms. *)
#[export] Instance tm_ty_commute : Commute (a := 1) (b := 0) 0 tm (fun K v => (tmvar v : tm @ K)).
Proof. commute_proof. Qed.

#[export] Instance tm_rg_commute : Commute (a := 0) (b := 1) 1 tm (fun K v => (tmvar v : tm @ K)).
Proof. commute_proof. Qed.

(** Regions past types, on terms (a family neither sort's own): at the
    types inside, the pair's law on types. *)
#[export] Instance tm_rg_ty_commute : CommuteF (a := 0) (b := 1) (T := tm) tmty_kl.
Proof. commuteF_proof. Qed.


(** Term substitution: its payloads weakened past type binders, then
    region binders.  The two weakenings' interchange comes from the
    instances above. *)
#[export] Instance tm_sy : SortSyntax 2 0 tm :=
  {| svar K v := tmvar v; slaws := tm_laws; sweak := weak20 (fun K v => (tmvar v : tm @ K)) |}.

(** ** Substitutions *)

Notation rsub R R' := (adj rg R R').
Notation tsub R N M := (adj (ty R) N M).
Notation sub R N K K' := (adj (tm R N) K K').

(** Parsed as the substitutions ([sub0], [fsub0]); printed as what [cbn]
    and [names] leave, the Kleisli functions along [apply] at the root. *)
Declare Scope rg_scope.
Notation "A [ a ]" := ((sub0 (na := 1) (nb := 0) (F := ty) ⟪[_] | 0 | []⟫ _ _ (a : adj (ty _) _ _) A : ty _ _))
  (at level 1, left associativity, only parsing) : rg_scope.
Notation "A ⦃ r ⦄" := ((fsub0 (aT := 0) (bT := 1) (s := rg_in_ty) (F := rg) (T := ty) ⟪[] | 0 | [_]⟫ _ _ (r : adj rg _ _) A : ty _ _))
  (at level 1, left associativity, only parsing) : rg_scope.
Notation "t [[ a ]]" := ((sub0 (na := 2) (nb := 0) (F := tm) ⟪[_; _] | 0 | []⟫ _ _ (a : adj (tm _ _) _ _) t : tm _ _ _))
  (at level 1, left associativity, only parsing) : rg_scope.
Notation "t {{ a }}" := ((fsub0 (aT := 1) (bT := 1) (s := ty_in_tm) (F := ty) (T := tm) ⟪[_] | 0 | [_]⟫ _ _ (a : adj (ty _) _ _) t : tm _ _ _))
  (at level 1, left associativity, only parsing) : rg_scope.
Notation "t ⦃⦃ r ⦄⦄" := ((fsub0 (aT := 0) (bT := 2) (s := rg_in_tm) (F := rg) (T := tm) ⟪[] | 0 | [_; _]⟫ _ _ (r : adj rg _ _) t : tm _ _ _))
  (at level 1, left associativity, only parsing) : rg_scope.
Open Scope rg_scope.
Notation "A [ a ]" := (skleisli _ _ (apply (na := 1) (nb := 0) (F := ty) _ a) here A)
  (at level 1, left associativity, format "A  [ a ]", only printing).
Notation "A ⦃ r ⦄" := (fkleisli (T := ty) _ _ (apply (F := rg) _ r) here A)
  (at level 1, left associativity, format "A  ⦃ r ⦄", only printing).
Notation "t [[ a ]]" := (skleisli _ _ (apply (na := 2) (nb := 0) (F := tm) _ a) here t)
  (at level 1, left associativity, format "t  [[ a ]]", only printing).
Notation "t {{ a }}" := (fkleisli (T := tm) _ _ (apply (F := ty) _ a) here t)
  (at level 1, left associativity, format "t  {{ a }}", only printing).
Notation "t ⦃⦃ r ⦄⦄" := (fkleisli (T := tm) _ _ (apply (F := rg) _ r) here t)
  (at level 1, left associativity, format "t  ⦃⦃ r ⦄⦄", only printing).

(** ** Under binders of the other sorts

    Going under a binder of another sort, a substitution's payloads are
    weakened past it (the class's weakening): [names] maps them, as
    [pmap], written as that sort's substitution. *)

(** Regions in types, under a region binder: lifted. *)
Example rsub_tyrall {R R' N} (r : rsub R R') (A : ty (S R) N) :
  (tyrall A) ⦃ r ⦄ = tyrall (A ⦃ lift r ⦄).
Proof. cbn; names; reflexivity. Qed.

(** Types under a region binder: the payloads' regions weakened. *)
Example tsub_tyrall {R N M} (a : tsub R N M) (A : ty (S R) N) :
  (tyrall A) [ a ] = tyrall (A [ (fun k (B : ty R k) => B ⦃ ⟦ \ · as _ ⟧ ⦄) <$> a ]).
Proof. cbn; names; reflexivity. Qed.

(** Types in terms, under a region binder (a sort the carrier, types,
    keeps): the same. *)
Example tsub_rlam {R N M K} (a : tsub R N M) (b : tm (S R) N K) :
  (rlam b) {{ a }} = rlam (b {{ (fun k (B : ty R k) => B ⦃ ⟦ \ · as _ ⟧ ⦄) <$> a }}).
Proof. cbn; names; reflexivity. Qed.

(** Terms under a region binder, and under a type binder: the payloads
    weakened past it by that sort's substitution. *)
Example sub_rlam {R N K K'} (a : sub R N K K') (b : tm (S R) N K) :
  (rlam b) [[ a ]] = rlam (b [[ (fun k (u : tm R N k) => u ⦃⦃ ⟦ \ · as _ ⟧ ⦄⦄) <$> a ]]).
Proof. cbn; names; reflexivity. Qed.

Example sub_tlam {R N K K'} (a : sub R N K K') (b : tm R (S N) K) :
  (tlam b) [[ a ]] = tlam (b [[ (fun k (u : tm R N k) => u {{ ⟦ \ · as _ ⟧ }}) <$> a ]]).
Proof. cbn; names; reflexivity. Qed.

(** Under both, composed: the two weakenings, one map. *)
Example sub_rlam_compose {R N K K' K''} (a1 : sub R N K K') (a2 : sub R N K' K'') (b : tm (S R) (S N) K) :
  (rlam (tlam b)) [[a1]] [[a2]] = (rlam (tlam b)) [[a1 ⨾ a2]].
Proof. cbn; names; reflexivity. Qed.

(** ** Fusing *)

Example sub_fuse {R N K K' K''} (a1 : sub R N K K') (a2 : sub R N K' K'') (t : tm R N K) :
  t [[a1]] [[a2]] = t [[a1 ⨾ a2]].
Proof. names; reflexivity. Qed.

Example rsub_fuse {R R' R'' N K} (r1 : rsub R R') (r2 : rsub R' R'') (t : tm R N K) :
  t ⦃⦃ r1 ⦄⦄ ⦃⦃ r2 ⦄⦄ = t ⦃⦃ r1 ⨾ r2 ⦄⦄.
Proof. names; reflexivity. Qed.
