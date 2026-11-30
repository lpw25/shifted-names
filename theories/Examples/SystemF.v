(** * System F: two sorts

    Types have type variables; terms have type variables and term
    variables: [tm N K] is a term with [N] type variables and [K] term
    variables.  The user writes three Kleisli functions, each a routine
    recursion: types ([kl_ty]), terms along term variables ([kl_tm]) and
    terms along type variables ([kl_tmty], calling [kl_ty] on the types
    inside, [x‹+ -›]).  Their laws are one tactic each; the commuting law
    of the pair (types past terms) is one more, and gives the weakening of
    a term substitution's payloads past a type binder.  Type substitution
    is [A [a]] on types and [t {{ a }}] on terms; term substitution is
    [t [a]]. *)

From Stdlib Require Import Arith List StrictProp.
From ShiftedNames.Core Require Import Label Var Adjustment Laws Scoped Indexed Syntax Sorts Subst PMap Pair Weak Names SubstNames.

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

(** ** The user's Kleisli functions

    Sorts: types 0, terms 1.  Each function is focused on one sort; under
    a binder of sort [t], the descent is [under t x]. *)

Fixpoint kl_ty {B M} (f : morph 0 0 ty B M) {K L} (x : descent 0 0 B M K L) (A : ty @ K) : ty @ out K L :=
  match A with
  | tyvar v => f K L x v
  | tyarr A A' => tyarr (kl_ty f x A) (kl_ty f x A')
  | tyall A => tyall (kl_ty f (under 0 x) A)
  end.

Fixpoint kl_tm {B M} (f : morph 1 0 tm B M) {K L} (x : descent 1 0 B M K L) (t : tm @ K) : tm @ out K L :=
  match t with
  | tmvar v => f K L x v
  | lam A u => lam A (kl_tm f (under 1 x) u)
  | app t u => app (kl_tm f x t) (kl_tm f x u)
  | tlam u => tlam (kl_tm f (under 0 x) u)
  | tapp t A => tapp (kl_tm f x t) A
  end.

(** Types are inside terms, over the first of their sorts ([x‹+ -›]). *)
Fixpoint kl_tmty {B : scopes 0 1} {M} (f : morph 0 0 ty _ M)
    {K L} (x : descent 0 1 B M K L) (t : tm @ K) : tm @ out K L :=
  match t with
  | tmvar v => tmvar v
  | lam A u => lam (kl_ty f x‹+ -› A) (kl_tmty f (under 1 x) u)
  | app t u => app (kl_tmty f x t) (kl_tmty f x u)
  | tlam u => tlam (kl_tmty f (under 0 x) u)
  | tapp t A => tapp (kl_tmty f x t) (kl_ty f x‹+ -› A)
  end.

(** ** Their laws *)

Definition ty_laws : sort_laws 0 0 ty (fun K v => tyvar v) (@kl_ty).
Proof. kleisli_induction. Defined.

Definition tm_laws : sort_laws 1 0 tm (fun K v => tmvar v) (@kl_tm).
Proof. kleisli_induction. Defined.

Definition ty_in_tm : mask := true :: false :: nil.
#[export] Typeclasses Transparent ty_in_tm.

Definition tmty_laws : fam_laws 0 1 ty_in_tm ty (fun K v => tyvar v) (@kl_ty) tm (@kl_tmty).
Proof. kleisli_induction using ty_laws. Defined.

(** ** The instances *)

#[export] Instance ty_kl : SortKleisli 0 0 ty := @kl_ty.
#[export] Instance ty_sy : SortSyntax 0 0 ty := {| svar K v := tyvar v; slaws := ty_laws; sweak := weak00 _ _ _ |}.
#[export] Instance tmty_kl : FamKleisli 0 1 ty_in_tm ty tm := @kl_tmty.
#[export] Instance tmty_sy : FamSyntax 0 1 ty_in_tm ty tm := tmty_laws.
#[export] Instance tm_kl : SortKleisli 1 0 tm := @kl_tm.

(** Types past terms: the pair's commuting law. *)
#[export] Instance tm_commute : Commute (a := 0) (b := 0) 0 tm (fun K v => (tmvar v : tm @ K)).
Proof. commute_proof. Qed.

(** Term substitution: its payloads weakened past type binders by the
    commuting law. *)
#[export] Instance tm_sy : SortSyntax 1 0 tm :=
  {| svar K v := tmvar v; slaws := tm_laws; sweak := weak10 (fun K v => (tmvar v : tm @ K)) |}.

(** ** Substitutions *)

Notation tsub N M := (adj ty N M).
Notation sub N K K' := (adj (tm N) K K').

(** Parsed as the substitution ([sub0], [fsub0]); printed as what [cbn]
    and [names] leave, the Kleisli function along [apply] at the root. *)
Declare Scope sysf_scope.
Notation "A [ a ]" := ((sub0 (na := 0) (nb := 0) (F := ty) ⟪[] | 0 | []⟫ _ _ (a : adj ty _ _) A : ty _))
  (at level 1, left associativity, only parsing) : sysf_scope.
Notation "t {{ a }}" := ((fsub0 (aT := 0) (bT := 1) (s := ty_in_tm) (F := ty) (T := tm) ⟪[] | 0 | [_]⟫ _ _ (a : adj ty _ _) t : tm _ _))
  (at level 1, left associativity, only parsing) : sysf_scope.
Notation "t [[ a ]]" := ((sub0 (na := 1) (nb := 0) (F := tm) ⟪[_] | 0 | []⟫ _ _ (a : adj (tm _) _ _) t : tm _ _))
  (at level 1, left associativity, only parsing) : sysf_scope.
Open Scope sysf_scope.
Notation "A [ a ]" := (skleisli _ _ (apply (na := 0) (nb := 0) (F := ty) _ a) here A)
  (at level 1, left associativity, format "A  [ a ]", only printing).
Notation "t {{ a }}" := (fkleisli (T := tm) _ _ (apply (F := ty) _ a) here t)
  (at level 1, left associativity, format "t  {{ a }}", only printing).
Notation "t [[ a ]]" := (skleisli _ _ (apply (na := 1) (nb := 0) (F := tm) _ a) here t)
  (at level 1, left associativity, format "t  [[ a ]]", only printing).

(** ** Type substitution in terms *)

Example tsub_tlam {N M K} (a : tsub N M) (b : tm (S N) K) :
  (tlam b) {{ a }} = tlam (b {{ lift a }}).
Proof. cbn; names; reflexivity. Qed.

Example tsub_lam {N M K} (a : tsub N M) (A : ty N) (b : tm N (S K)) :
  (lam A b) {{ a }} = lam (A [a]) (b {{ a }}).
Proof. cbn; names; reflexivity. Qed.

Example tsub_id {N K} (t : tm N K) : t {{ ⟦⟧ }} = t.
Proof. names; reflexivity. Qed.

Example tsub_fuse {N M P K} (a : tsub M P) (b : tsub N M) (t : tm N K) :
  t {{ b }} {{ a }} = t {{ b ⨾ a }}.
Proof. names; reflexivity. Qed.

Theorem topen_close {N K} x (t : tm N K) : t {{ ⟦ x \ · ⟧ }} {{ ⟦ · \ x ⟧ }} = t.
Proof. names; reflexivity. Qed.

Theorem tinst_subst_lift {N M K} (A : ty M) (a : tsub N M) (t : tm (S N) K) :
  t {{ lift a }} {{ ⟦ · := A ⟧ }} = t {{ ⟦ · := A | a ⟧ }}.
Proof. names; reflexivity. Qed.

Example tbeta {N K} (b : tm (S N) K) (A : ty N) x :
  (tapp (tlam b) A) {{ ⟦ x \ · ⟧ }} {{ ⟦ · \ x ⟧ }} = tapp (tlam b) A.
Proof. names; reflexivity. Qed.

Example tsub_tapp {N M K} (a : tsub N M) (t : tm N K) (A : ty N) :
  (tapp t A) {{ a }} = tapp (t {{ a }}) (A [a]).
Proof. cbn; names; reflexivity. Qed.

Example tsub_mat x y (A B : ty 0) (s : tsub 0 0) (t : tm 0 0) :
  t {{ ⟦ x := A ⟧ }} {{ ⟦ y := B ⟧ }} {{ s }} = t {{ ⟦ x := (A [⟦ y := B ⟧ ⨾ s]); y := (B [s]) | s ⟧ }}.
Proof. names; reflexivity. Qed.

(** ** Term substitution *)

Example sub_lam {N K K'} (a : sub N K K') (A : ty N) (b : tm N (S K)) :
  (lam A b) [[a]] = lam A (b [[lift a]]).
Proof. cbn; names; reflexivity. Qed.

Example sub_fuse {N K K' K''} (a : sub N K' K'') (b : sub N K K') (t : tm N K) :
  t [[b]] [[a]] = t [[b ⨾ a]].
Proof. names; reflexivity. Qed.

From Stdlib Require Import String.
Open Scope string_scope.

(** A named variable under a type binder: the payload's free type
    variable is shifted past it, by computation. *)
Example named_under_tlam :
  (tlam (tmvar (fvar "x" 0)) : tm 1 0) [[ ⟦ "x" := (lam (tyvar bvar0) (tmvar bvar0) : tm 1 0) ⟧ ]]
  = tlam (lam (tyvar (@mk_var 2 (mk_rvar None 1) stt)) (tmvar bvar0)).
Proof. reflexivity. Qed.

(** ** Term substitution under type binders

    Going under a type binder, the payloads are weakened past it (the
    class's weakening, from the commuting law): [names] maps them, as
    [pmap]. *)
Example sub_tlam_compose {N K K' K''} (a1 : sub N K K') (a2 : sub N K' K'') (b : tm (S N) K) :
  (tlam b) [[a1]] [[a2]] = (tlam b) [[a1 ⨾ a2]].
Proof. cbn; names; reflexivity. Qed.

Example sub_tlam_lam {N K K'} (a : sub N K K') (A : ty (S N)) (b : tm (S N) (S K)) :
  (tlam (lam A b)) [[a]] [[⟦⟧]] = (tlam (lam A b)) [[a]].
Proof. cbn; names; reflexivity. Qed.

(** Types under a type binder in a term: substituted with the lifted
    adjustment. *)
Example tsub_tlam_lam {N M K} (a : tsub N M) (A : ty (S N)) (b : tm (S N) (S K)) :
  (tlam (lam A b)) {{ a }} = tlam (lam (A [lift a]) (b {{ lift a }})).
Proof. cbn; names; reflexivity. Qed.

Example tsub_lam_tapp {N M K} (a : tsub N M) (A B : ty N) (b : tm N (S K)) :
  (lam A (tapp b B)) {{ a }} = lam (A [a]) (tapp (b {{ a }}) (B [a])).
Proof. cbn; names; reflexivity. Qed.

(** A named variable's payload, under a type binder: its types weakened
    past it, by type substitution. *)
Example sub_tlam_inst x (u : tm 0 0) (b : tm 1 0) :
  (tlam b) [[ ⟦ x := u ⟧ ]] = tlam (b [[ ⟦ x := (u {{ ⟦ \ · as _ ⟧ }}) ⟧ ]]).
Proof. cbn; names; reflexivity. Qed.

(** Any substitution: its payloads mapped ([<$>]) by that type
    substitution. *)
Example sub_tlam {N K K'} (a : sub N K K') (b : tm (S N) K) :
  (tlam b) [[a]] = tlam (b [[ (fun k (u : tm N k) => u {{ ⟦ \ · as _ ⟧ }}) <$> a ]]).
Proof. cbn; names; reflexivity. Qed.

(** ** Commuting

    A type substitution outside a term substitution: pushed inside it by
    the pair's commuting law, the term substitution's payloads
    type-substituted. *)
Example comm_sub {N M K K'} (b : tsub N M) (a : sub N K K') (t : tm N K) :
  t [[a]] {{b}} = t {{b}} [[ (fun k (u : tm N k) => u {{ b }}) <$> a ]].
Proof. names; reflexivity. Qed.
