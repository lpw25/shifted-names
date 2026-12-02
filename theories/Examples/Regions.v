(** * System F with regions: three sorts

    Regions ([rg R]), types over regions ([ty R N]: references [tyref r
    A], quantification over types and over regions) and terms over both
    ([tm R N K]: abstraction over each sort, application to each).  A
    type's payloads have regions: so a term substitution's payloads are
    weakened along region and type binders, and a type substitution's
    payloads along region binders. *)

From Stdlib Require Import Arith List StrictProp Lia.
From ShiftedNames.Core Require Import Label Var Adjustment Scoped Indexed Syntax Names GPMap
  Single SingleLaws SingleSubst SingleNames.
Import ListNotations.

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

(** The sorts: regions [0], types [1], terms [2]. *)
Definition rg_s : fam 3 := mkfam [0] rg.
Definition ty_s : fam 3 := mkfam [0; 1] ty.
Definition tm_s : fam 3 := mkfam [0; 1; 2] tm.
Definition rgS := [rg_s; ty_s; tm_s].

(** ** The user's Kleisli functions *)

Definition kl_rg [g K L] (f : sub rgS rg_s g K L) (r : rg @ K) : rg @ L :=
  match r with
  | rvar v => at_var 0 f rvar v
  | rheap => rheap
  end.

Fixpoint kl_ty [g K L] (f : sub rgS ty_s g K L) (A : ty @ K) : ty @ L :=
  match A with
  | tyvar v => at_var 1 f tyvar v
  | tyarr A A' => tyarr (kl_ty f A) (kl_ty f A')
  | tyref r A => tyref (on f kl_rg r) (kl_ty f A)
  | tyall A => tyall (kl_ty (up 1 f) A)
  | tyrall A => tyrall (kl_ty (up 0 f) A)
  end.

Fixpoint kl_tm [g K L] (f : sub rgS tm_s g K L) (t : tm @ K) : tm @ L :=
  match t with
  | tmvar v => at_var 2 f tmvar v
  | lam A u => lam (on f kl_ty A) (kl_tm (up 2 f) u)
  | app t u => app (kl_tm f t) (kl_tm f u)
  | tlam u => tlam (kl_tm (up 1 f) u)
  | tapp t A => tapp (kl_tm f t) (on f kl_ty A)
  | rlam u => rlam (kl_tm (up 0 f) u)
  | rapp t r => rapp (kl_tm f t) (on f kl_rg r)
  end.

Definition ksR : klts rgS rgS := pair kl_rg (pair kl_ty (pair kl_tm tt)).
Definition csR : ctors rgS 0 :=
  @pair (ctor rg_s 0) _ (fun K v => rvar v) (@pair (ctor ty_s 1) _ (fun K v => tyvar v) (@pair (ctor tm_s 2) unit (fun K v => tmvar v) tt)).

(** ** Their laws *)

Lemma rg_laws : kl_laws rgS ksR csR rg_s kl_rg.
Proof. kleisli_laws. Qed.

Lemma ty_laws : kl_laws rgS ksR csR ty_s kl_ty.
Proof. pose proof rg_laws. kleisli_laws. Qed.

Lemma tm_laws : kl_laws rgS ksR csR tm_s kl_tm.
Proof. pose proof rg_laws; pose proof ty_laws. kleisli_laws. Qed.

#[export] Instance rg_syn : Syn rgS ksR csR.
Proof. pose proof rg_laws; pose proof ty_laws; pose proof tm_laws; kleisli_syntax. Qed.

(** ** Substitutions *)

Notation rsub R R' := (adj rg R R').
Notation tsub R N M := (adj (ty R) N M).
Notation sub R N K K' := (adj (tm R N) K K').

Declare Scope rg_scope.
Notation "A [ a ]" := (kl_ty (asub rgS 1 stt (pair _ (pair 0 (pair 0 tt))) csR kl_ty (a : adj (ty _) _ _) ty_s) A : ty _ _)
  (at level 1, left associativity, only parsing) : rg_scope.
Notation "A ⦃ r ⦄" := (kl_ty (gsub rgS 0 stt (pair 0 tt) csR kl_rg (r : adj rg _ _) ty_s (pair 0 (pair _ tt))) A : ty _ _)
  (at level 1, left associativity, only parsing) : rg_scope.
Notation "t [[ a ]]" := (kl_tm (asub rgS 2 stt (pair _ (pair _ (pair 0 tt))) csR kl_tm (a : adj (tm _ _) _ _) tm_s) t : tm _ _ _)
  (at level 1, left associativity, only parsing) : rg_scope.
Notation "t {{ a }}" := (kl_tm (gsub rgS 1 stt (pair _ (pair 0 tt)) csR kl_ty (a : adj (ty _) _ _) tm_s (pair 0 (pair 0 (pair _ tt)))) t : tm _ _ _)
  (at level 1, left associativity, only parsing) : rg_scope.
Notation "t ⦃⦃ r ⦄⦄" := (kl_tm (gsub rgS 0 stt (pair 0 tt) csR kl_rg (r : adj rg _ _) tm_s (pair 0 (pair _ (pair _ tt)))) t : tm _ _ _)
  (at level 1, left associativity, only parsing) : rg_scope.
Open Scope rg_scope.
Notation "A [ a ]" := (kl_ty (asub _ 1 _ _ _ _ a _) A) (at level 1, left associativity, format "A  [ a ]", only printing).
Notation "A ⦃ r ⦄" := (kl_ty (gsub _ 0 _ _ _ _ r _ _) A) (at level 1, left associativity, format "A  ⦃ r ⦄", only printing).
Notation "t [[ a ]]" := (kl_tm (asub _ 2 _ _ _ _ a _) t) (at level 1, left associativity, format "t  [[ a ]]", only printing).
Notation "t {{ a }}" := (kl_tm (gsub _ 1 _ _ _ _ a _ _) t) (at level 1, left associativity, format "t  {{ a }}", only printing).
Notation "t ⦃⦃ r ⦄⦄" := (kl_tm (gsub _ 0 _ _ _ _ r _ _) t) (at level 1, left associativity, format "t  ⦃⦃ r ⦄⦄", only printing).

(** Payloads mapped by a substitution of another sort: [a <&> ⦃ r ⦄]
    (types), [a <&> ⦃⦃ r ⦄⦄] and [a <&> {{ b }}] (terms). *)
Notation "a <&> ⦃ r ⦄" := (@pmap (ty _) (ty _) (fun k u => kl_ty (gsub rgS 0 stt (pair 0 tt) csR kl_rg r ty_s (pair 0 (pair k tt))) u) _ _ a)
  (at level 50, left associativity, only parsing).
Notation "a <&> ⦃⦃ r ⦄⦄" := (@pmap (tm _ _) (tm _ _) (fun k u => kl_tm (gsub rgS 0 stt (pair 0 tt) csR kl_rg r tm_s (pair 0 (pair _ (pair k tt)))) u) _ _ a)
  (at level 50, left associativity, only parsing).
Notation "a <&> {{ b }}" := (@pmap (tm _ _) (tm _ _) (fun k u => kl_tm (gsub rgS 1 stt (pair _ (pair 0 tt)) csR kl_ty b tm_s (pair 0 (pair 0 (pair k tt)))) u) _ _ a)
  (at level 50, left associativity, only parsing).
Notation "a <&> ⦃ r ⦄" := (pmap (fun k u => kl_ty (gsub _ 0 _ _ _ _ r _ _) u) a) (at level 50, left associativity, format "a  <&>  ⦃ r ⦄", only printing).
Notation "a <&> ⦃⦃ r ⦄⦄" := (pmap (fun k u => kl_tm (gsub _ 0 _ _ _ _ r _ _) u) a) (at level 50, left associativity, format "a  <&>  ⦃⦃ r ⦄⦄", only printing).
Notation "a <&> {{ b }}" := (pmap (fun k u => kl_tm (gsub _ 1 _ _ _ _ b _ _) u) a) (at level 50, left associativity, format "a  <&>  {{ b }}", only printing).

(** ** Under binders of the other sorts

    Going under a binder of another sort, a substitution's payloads are
    weakened past it: [names] maps them by that sort's substitution
    by [⟦ \ · as _ ⟧], [a <&> ⦃ ⟦ \ · as _ ⟧ ⦄]. *)

(** Regions in types, under a region binder: lifted. *)
Example rsub_tyrall {R R' N} (r : rsub R R') (A : ty (S R) N) :
  (tyrall A) ⦃ r ⦄ = tyrall (A ⦃ lift r ⦄).
Proof. cbn; names; reflexivity. Qed.

(** Types under a region binder: the payloads' regions weakened. *)
Example tsub_tyrall {R N M} (a : tsub R N M) (A : ty (S R) N) :
  (tyrall A) [ a ] = tyrall (A [ a <&> ⦃ ⟦ \ · as _ ⟧ ⦄ ]).
Proof. cbn; names; reflexivity. Qed.

(** Types in terms, under a region binder (a sort the carrier, types,
    keeps): the same. *)
Example tsub_rlam {R N M K} (a : tsub R N M) (b : tm (S R) N K) :
  (rlam b) {{ a }} = rlam (b {{ a <&> ⦃ ⟦ \ · as _ ⟧ ⦄ }}).
Proof. cbn; names; reflexivity. Qed.

(** Terms under a region binder, and under a type binder: the payloads
    weakened past it by that sort's substitution. *)
Example sub_rlam {R N K K'} (a : sub R N K K') (b : tm (S R) N K) :
  (rlam b) [[ a ]] = rlam (b [[ a <&> ⦃⦃ ⟦ \ · as _ ⟧ ⦄⦄ ]]).
Proof. cbn; names; reflexivity. Qed.

Example sub_tlam {R N K K'} (a : sub R N K K') (b : tm R (S N) K) :
  (tlam b) [[ a ]] = tlam (b [[ a <&> {{ ⟦ \ · as _ ⟧ }} ]]).
Proof. cbn; names; reflexivity. Qed.

(** Under both: the payloads mapped past each, in turn. *)
Example sub_rlam_tlam {R N K K'} (a : sub R N K K') (b : tm (S R) (S N) K) :
  (rlam (tlam b)) [[ a ]] = rlam (tlam (b [[ a <&> ⦃⦃ ⟦ \ · as _ ⟧ ⦄⦄ <&> {{ ⟦ \ · as _ ⟧ }} ]])).
Proof. cbn; names; reflexivity. Qed.

(** Under both, composed. *)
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
