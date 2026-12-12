(** * System F: two sorts

    Types have type variables; terms have type variables and term
    variables: [tm N K] is a term with [N] type variables and [K] term
    variables.  The user writes one Kleisli function per family, a
    routine recursion: at a variable [at_var], under a binder [up], on a
    subterm of another family [on].  Their laws are one tactic each.
    Type substitution is [subst a A] on types and [tsubst a t] on terms; term
    substitution is [subst a t]. *)

From Stdlib Require Import Arith List StrictProp Lia String.
From ShiftedNames.Core Require Import Label Var Adjustment Scoped Indexed Syntax Names GPMap
  Single SingleLaws SingleSubst SingleNamesLaws SingleNames NamesTac.
From ShiftedNames.Tests Require Import SameForm.
Import ListNotations.

(** ** The syntax *)

Inductive ty (N : nat) : Type :=
| tyvar (v : var N)
| tyarr (A B : ty N)
| tyall (B : ty (S N)).

Arguments tyvar {N} v.
Arguments tyarr {N} A B.
Arguments tyall {N} B.

Inductive tm (N K : nat) : Type :=
| tmvar (v : var K)
| lam (A : ty N) (b : tm N (S K))
| app (t u : tm N K)
| tlam (b : tm (S N) K)
| tapp (t : tm N K) (A : ty N).

Arguments tmvar {N K} v.
Arguments lam {N K} A b.
Arguments app {N K} t u.
Arguments tlam {N K} b.
Arguments tapp {N K} t A.

(** The sorts: types [0], terms [1]; each family with the sorts it has,
    named, so that [cbn] leaves the name until the family is taken
    apart. *)
Definition ty_s : fam 2 := Fam [0] ty.
Definition tm_s : fam 2 := Fam [0; 1] tm.
Definition sysF_sig : syntax 2 := [ty_s; tm_s].

(** ** The user's Kleisli functions *)

Fixpoint kl_ty [g K L] (f : sub sysF_sig 0 g K L) (A : ty @ K) : ty (first L) :=
  match A with
  | tyvar v => at_var 0 f tyvar v
  | tyarr A B => tyarr (kl_ty f A) (kl_ty f B)
  | tyall A => tyall (kl_ty (up 0 f) A)
  end.

Fixpoint kl_tm [g K L] (f : sub sysF_sig 1 g K L) (t : tm @ K) : tm (first L) (first (second L)) :=
  match t with
  | tmvar v => at_var 1 f tmvar v
  | lam A u => lam (on f kl_ty A) (kl_tm (up 1 f) u)
  | app t u => app (kl_tm f t) (kl_tm f u)
  | tlam u => tlam (kl_tm (up 0 f) u)
  | tapp t A => tapp (kl_tm f t) (on f kl_ty A)
  end.

(** ** The syntax and its laws

    The syntax: its families with its functions and its variables'
    constructors, each in the sorts' order.  Its laws, proved once: each
    function's, by induction on its terms, then the syntax's. *)

Definition sysF := Syn sysF_sig (kl_ty, kl_tm) (@tyvar, @tmvar).

Lemma sysF_laws : Lawful sysF.
Proof. lawful. Qed.

(** ** Substitutions *)

Abbreviation tsub N M := (adj ty N M).
Abbreviation sub N K K' := (adj (tm N) K K').

(** The substitutions, from the syntax's laws: a sort's substitution of
    its own variables, [subst a t] ([Subst ty _], [Subst (tm N) _]), and
    the substitution of the types' variables in a term, [subst_on a t]
    ([SubstOn ty (fun N => tm N K)]: the family with the type scope
    varying).  Each is the form [names] leaves; [cbn] unfolds them to the
    Kleisli functions.  Rocq cannot find the family [fun N => tm N K]
    from [t : tm N K] alone (it takes [tm N], with the term scope
    varying), so [tsubst a t] gives it: [subst_on] at that family. *)

#[export] Instance ty_subst : Subst ty _ := lawful_subst sysF_laws.
#[export] Instance tm_subst K : Subst (tm K) _ := lawful_subst sysF_laws.
#[export] Instance tm_tysubst N : SubstOn ty (fun K => tm K N) := lawful_subst_on sysF_laws.

Abbreviation tsubst a t := (@subst_on ty _ _ _ (tm_tysubst _) _ _ a t).

(** A term substitution [a] with its payloads substituted by the type
    substitution [b]: [pmap_tsubst b a] (the payload map [pmap] at
    [tsubst b], with its families given). *)
Abbreviation pmap_tsubst b a := (@pmap (tm _) (tm _) (fun k u => tsubst b u) _ _ a).

(** ** Type substitution in terms *)

Example tsub_tlam {N M K} (a : tsub N M) (b : tm (S N) K) :
  tsubst a (tlam b) = tlam (tsubst (lift a) b).
Proof. cbn_lhs; names; same_form. Qed.

Example tsub_lam {N M K} (a : tsub N M) (A : ty N) (b : tm N (S K)) :
  tsubst a (lam A b) = lam (subst a A) (tsubst a b).
Proof. cbn; names; same_form. Qed.

Example tsub_id {N K} (t : tm N K) : tsubst ⟦⟧ t = t.
Proof. names; same_form. Qed.

Example tsub_fuse {N M P K} (a : tsub M P) (b : tsub N M) (t : tm N K) :
  tsubst a (tsubst b t) = tsubst (b ⨾ a) t.
Proof. names; same_form. Qed.

Theorem topen_close {N K} x (t : tm N K) : tsubst ⟦ · \ x ⟧ (tsubst ⟦ x \ · ⟧ t) = t.
Proof. names; same_form. Qed.

Theorem tinst_subst_lift {N M K} (A : ty M) (a : tsub N M) (t : tm (S N) K) :
  tsubst ⟦ · := A ⟧ (tsubst (lift a) t) = tsubst ⟦ · := A | a ⟧ t.
Proof. names; same_form. Qed.

Example tbeta {N K} (b : tm (S N) K) (A : ty N) x :
  tsubst ⟦ · \ x ⟧ (tsubst ⟦ x \ · ⟧ (tapp (tlam b) A)) = tapp (tlam b) A.
Proof. names; same_form. Qed.

Example tsub_tapp {N M K} (a : tsub N M) (t : tm N K) (A : ty N) :
  tsubst a (tapp t A) = tapp (tsubst a t) (subst a A).
Proof. cbn; names; same_form. Qed.

(** A term variable under a type substitution: only its type scope
    changes, with or without [cbn] first. *)
Example tsub_tmvar {N M K} (a : tsub N M) (v : var K) :
  tsubst a (tmvar v) = tmvar v.
Proof. names; same_form. Qed.

Example tsub_lam_tmvar {N M K} (a : tsub N M) (A : ty N) :
  tsubst a (lam A (tapp (tmvar (K := S K) bvar0) A)) = lam (subst a A) (tapp (tmvar bvar0) (subst a A)).
Proof. cbn; names; same_form. Qed.

Example tsub_mat x y (A B : ty 0) (s : tsub 0 0) (t : tm 0 0) :
  tsubst s (tsubst ⟦ y := B ⟧ (tsubst ⟦ x := A ⟧ t)) = tsubst ⟦ x := (subst (⟦ y := B ⟧ ⨾ s) A); y := (subst s B) | s ⟧ t.
Proof. names; same_form. Qed.

(** ** Term substitution *)

Example sub_lam {N K K'} (a : sub N K K') (A : ty N) (b : tm N (S K)) :
  subst a (lam A b) = lam A (subst (lift a) b).
Proof. cbn; names; same_form. Qed.

Example sub_fuse {N K K' K''} (a : sub N K' K'') (b : sub N K K') (t : tm N K) :
  subst a (subst b t) = subst (b ⨾ a) t.
Proof. names; same_form. Qed.

Example sub_var {N K K'} x (u : tm N K') (a : sub N K K') :
  subst ⟦ x := u | a ⟧ (tmvar (fvar x 0)) = u.
Proof. cbn; names; same_form. Qed.

Open Scope string_scope.

(** A named variable under a type binder: the payload's free type
    variable is shifted past it, by computation. *)
Example named_under_tlam :
  subst ⟦ "x" := (lam (tyvar bvar0) (tmvar bvar0) : tm 1 0) ⟧ (tlam (tmvar (fvar "x" 0)) : tm 1 0)
  = tlam (lam (tyvar (@mk_var 2 (mk_rvar None 1) stt)) (tmvar bvar0)).
Proof. reflexivity. Qed.

(** ** Term substitution under type binders

    Going under a type binder, the payloads are weakened past it: [names]
    shows them mapped by the type substitution [⟦ \ · as _ ⟧]: [pmap_tsubst ⟦ \ · as _ ⟧ a]. *)
Example sub_tlam_compose {N K K' K''} (a1 : sub N K K') (a2 : sub N K' K'') (b : tm (S N) K) :
  subst a2 (subst a1 (tlam b)) = subst (a1 ⨾ a2) (tlam b).
Proof. cbn; names; same_form. Qed.

Example sub_tlam_lam {N K K'} (a : sub N K K') (A : ty (S N)) (b : tm (S N) (S K)) :
  subst ⟦⟧ (subst a (tlam (lam A b))) = subst a (tlam (lam A b)).
Proof. cbn; names; same_form. Qed.

(** Types under a type binder in a term: substituted with the lifted
    adjustment. *)
Example tsub_tlam_lam {N M K} (a : tsub N M) (A : ty (S N)) (b : tm (S N) (S K)) :
  tsubst a (tlam (lam A b)) = tlam (lam (subst (lift a) A) (tsubst (lift a) b)).
Proof. cbn; names; same_form. Qed.

(** Types under type binders in a term: [cbn] leaves the term's type
    substitution lifted and narrowed to types. *)
Example tsub_tapp_tyall {N M K} (a : tsub N M) (t : tm N K) (B : ty (S (S N))) :
  tsubst a (tapp t (tyall (tyall B))) = tapp (tsubst a t) (tyall (tyall (subst (lift (lift a)) B))).
Proof. cbn; names; same_form. Qed.

Example tsub_lam_tapp {N M K} (a : tsub N M) (A B : ty N) (b : tm N (S K)) :
  tsubst a (lam A (tapp b B)) = lam (subst a A) (tapp (tsubst a b) (subst a B)).
Proof. cbn; names; same_form. Qed.

(** A named variable's payload, under a type binder: its types weakened
    past it, by type substitution. *)
Example sub_tlam_inst x (u : tm 0 0) (b : tm 1 0) :
  subst ⟦ x := u ⟧ (tlam b) = tlam (subst ⟦ x := (tsubst ⟦ \ · as _ ⟧ u) ⟧ b).
Proof. cbn; names; same_form. Qed.

(** Any substitution: its payloads mapped by that type substitution. *)
Example sub_tlam {N K K'} (a : sub N K K') (b : tm (S N) K) :
  subst a (tlam b) = tlam (subst (pmap_tsubst ⟦ \ · as _ ⟧ a) b).
Proof. cbn_lhs; names; same_form. Qed.

(** ** Commuting

    A type substitution outside a term substitution: pushed inside it,
    the term substitution's payloads type-substituted. *)
Example comm_sub {N M K K'} (b : tsub N M) (a : sub N K K') (t : tm N K) :
  tsubst b (subst a t) = subst (pmap_tsubst b a) (tsubst b t).
Proof. names; same_form. Qed.

Example comm_sub_lam {N M K K'} (b : tsub N M) (a : sub N K K') (A : ty N) (t : tm N (S K)) :
  tsubst b (subst a (lam A t)) = lam (subst b A) (subst (lift (pmap_tsubst b a)) (tsubst b t)).
Proof. cbn_lhs; names; same_form. Qed.
