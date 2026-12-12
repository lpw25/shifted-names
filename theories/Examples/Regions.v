(** * System F with regions: three sorts

    Regions ([rg R]), types over regions ([ty R N]: references [tyref r
    A], quantification over types and over regions) and terms over both
    ([tm R N K]: abstraction over each sort, application to each).  A
    type's payloads have regions: so a term substitution's payloads are
    weakened along region and type binders, and a type substitution's
    payloads along region binders. *)

From Stdlib Require Import Arith List StrictProp Lia.
From ShiftedNames.Core Require Import Label Var Adjustment Scoped Indexed Syntax Names GPMap
  Single SingleLaws SingleSubst SingleNamesLaws SingleNames NamesTac.
From ShiftedNames.Tests Require Import SameForm.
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
Definition rg_s : fam 3 := Fam [0] rg.
Definition ty_s : fam 3 := Fam [0; 1] ty.
Definition tm_s : fam 3 := Fam [0; 1; 2] tm.
Definition rg_sig : syntax 3 := [rg_s; ty_s; tm_s].

(** ** The user's Kleisli functions *)

Definition kl_rg [g K L] (f : sub rg_sig 0 g K L) (r : rg @ K) : rg (first L) :=
  match r with
  | rvar v => at_var 0 f rvar v
  | rheap => rheap
  end.

Fixpoint kl_ty [g K L] (f : sub rg_sig 1 g K L) (A : ty @ K) : ty (first L) (first (second L)) :=
  match A with
  | tyvar v => at_var 1 f tyvar v
  | tyarr A A' => tyarr (kl_ty f A) (kl_ty f A')
  | tyref r A => tyref (on f kl_rg r) (kl_ty f A)
  | tyall A => tyall (kl_ty (up 1 f) A)
  | tyrall A => tyrall (kl_ty (up 0 f) A)
  end.

Fixpoint kl_tm [g K L] (f : sub rg_sig 2 g K L) (t : tm @ K) : tm (first L) (first (second L)) (first (second (second L))) :=
  match t with
  | tmvar v => at_var 2 f tmvar v
  | lam A u => lam (on f kl_ty A) (kl_tm (up 2 f) u)
  | app t u => app (kl_tm f t) (kl_tm f u)
  | tlam u => tlam (kl_tm (up 1 f) u)
  | tapp t A => tapp (kl_tm f t) (on f kl_ty A)
  | rlam u => rlam (kl_tm (up 0 f) u)
  | rapp t r => rapp (kl_tm f t) (on f kl_rg r)
  end.

(** ** Their laws *)

Definition rgS := Syn rg_sig (kl_rg, kl_ty, kl_tm) (@rvar, @tyvar, @tmvar).

Lemma rg_laws : Lawful rgS.
Proof. lawful. Qed.

(** ** Substitutions *)

Abbreviation rsub R R' := (adj rg R R').
Abbreviation tsub R N M := (adj (ty R) N M).
Abbreviation sub R N K K' := (adj (tm R N) K K').

(** The substitutions, from the syntax's laws: a sort's substitution of
    its own variables, [subst a t] ([Subst rg _], [Subst (ty R) _],
    [Subst (tm R N) _]), and a substitution of another sort's variables
    in a family, [subst_on a t] ([SubstOn rg (fun R => ty R N)],
    [SubstOn rg (fun R => tm R N K)], [SubstOn (ty R) (fun N => tm R N K)]).
    Each is the form [names] leaves.  Rocq cannot find the family of a
    [subst_on] from the term alone, so each has a name giving it:
    [rsubst_ty r A], [rsubst_tm r t], [tsubst a t]. *)

#[export] Instance rg_subst : Subst rg _ := lawful_subst rg_laws.
#[export] Instance ty_subst R : Subst (ty R) _ := lawful_subst rg_laws.
#[export] Instance tm_subst R N : Subst (tm R N) _ := lawful_subst rg_laws.
#[export] Instance ty_rgsubst N : SubstOn rg (fun R => ty R N) := lawful_subst_on rg_laws.
#[export] Instance tm_rgsubst N K : SubstOn rg (fun R => tm R N K) := lawful_subst_on rg_laws.
#[export] Instance tm_tysubst R K : SubstOn (ty R) (fun N => tm R N K) := lawful_subst_on rg_laws.

Abbreviation rsubst_ty r A := (@subst_on rg _ _ _ (ty_rgsubst _) _ _ r A).
Abbreviation rsubst_tm r t := (@subst_on rg _ _ _ (tm_rgsubst _ _) _ _ r t).
Abbreviation tsubst a t := (@subst_on (ty _) _ _ _ (tm_tysubst _ _) _ _ a t).

(** Payloads mapped by a substitution of another sort: types'
    [pmap_rsubst_ty r a], terms' [pmap_rsubst_tm r a] and
    [pmap_tsubst b a]. *)
Abbreviation pmap_rsubst_ty r a := (@pmap (ty _) (ty _) (fun k u => rsubst_ty r u) _ _ a).
Abbreviation pmap_rsubst_tm r a := (@pmap (tm _ _) (tm _ _) (fun k u => rsubst_tm r u) _ _ a).
Abbreviation pmap_tsubst b a := (@pmap (tm _ _) (tm _ _) (fun k u => tsubst b u) _ _ a).

(** ** Under binders of the other sorts

    Going under a binder of another sort, a substitution's payloads are
    weakened past it: [names] maps them by that sort's substitution
    by [⟦ \ · as _ ⟧], [pmap_rsubst_ty ⟦ \ · as _ ⟧ a]. *)

(** Regions in types, under a region binder: lifted. *)
Example rsub_tyrall {R R' N} (r : rsub R R') (A : ty (S R) N) :
  rsubst_ty r (tyrall A) = tyrall (rsubst_ty (lift r) A).
Proof. cbn; names; same_form. Qed.

(** Types under a region binder: the payloads' regions weakened. *)
Example tsub_tyrall {R N M} (a : tsub R N M) (A : ty (S R) N) :
  subst a (tyrall A) = tyrall (subst (pmap_rsubst_ty ⟦ \ · as _ ⟧ a) A).
Proof. cbn_lhs; names; same_form. Qed.

(** Types in terms, under a region binder (a sort the carrier, types,
    keeps): the same. *)
Example tsub_rlam {R N M K} (a : tsub R N M) (b : tm (S R) N K) :
  tsubst a (rlam b) = rlam (tsubst (pmap_rsubst_ty ⟦ \ · as _ ⟧ a) b).
Proof. cbn_lhs; names; same_form. Qed.

(** Terms under a region binder, and under a type binder: the payloads
    weakened past it by that sort's substitution. *)
Example sub_rlam {R N K K'} (a : sub R N K K') (b : tm (S R) N K) :
  subst a (rlam b) = rlam (subst (pmap_rsubst_tm ⟦ \ · as _ ⟧ a) b).
Proof. cbn_lhs; names; same_form. Qed.

Example sub_tlam {R N K K'} (a : sub R N K K') (b : tm R (S N) K) :
  subst a (tlam b) = tlam (subst (pmap_tsubst ⟦ \ · as _ ⟧ a) b).
Proof. cbn_lhs; names; same_form. Qed.

(** Under both: the payloads mapped past each, in turn. *)
Example sub_rlam_tlam {R N K K'} (a : sub R N K K') (b : tm (S R) (S N) K) :
  subst a (rlam (tlam b)) = rlam (tlam (subst (pmap_tsubst ⟦ \ · as _ ⟧ (pmap_rsubst_tm ⟦ \ · as _ ⟧ a)) b)).
Proof. cbn_lhs; names; same_form. Qed.

(** Under both, composed. *)
Example sub_rlam_compose {R N K K' K''} (a1 : sub R N K K') (a2 : sub R N K' K'') (b : tm (S R) (S N) K) :
  subst a2 (subst a1 (rlam (tlam b))) = subst (a1 ⨾ a2) (rlam (tlam b)).
Proof. cbn; names; same_form. Qed.

(** ** Fusing *)

Example sub_fuse {R N K K' K''} (a1 : sub R N K K') (a2 : sub R N K' K'') (t : tm R N K) :
  subst a2 (subst a1 t) = subst (a1 ⨾ a2) t.
Proof. names; same_form. Qed.

Example rsub_fuse {R R' R'' N K} (r1 : rsub R R') (r2 : rsub R' R'') (t : tm R N K) :
  rsubst_tm r2 (rsubst_tm r1 t) = rsubst_tm (r1 ⨾ r2) t.
Proof. names; same_form. Qed.
