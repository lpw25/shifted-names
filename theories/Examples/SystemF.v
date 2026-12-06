(** * System F: two sorts

    Types have type variables; terms have type variables and term
    variables: [tm N K] is a term with [N] type variables and [K] term
    variables.  The user writes one Kleisli function per family, a
    routine recursion: at a variable [at_var], under a binder [up], on a
    subterm of another family [on].  Their laws are one tactic each.
    Type substitution is [A [a]] on types and [t {{ a }}] on terms; term
    substitution is [t [[ a ]]]. *)

From Stdlib Require Import Arith List StrictProp Lia String.
From ShiftedNames.Core Require Import Label Var Adjustment Scoped Indexed Syntax Names GPMap
  Single SingleLaws SingleSubst SingleNamesLaws SingleNames.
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

(** The sorts: types [0], terms [1]; each family with the sorts it has. *)
Definition ty_s : fam 2 := mkfam [0] ty.
Definition tm_s : fam 2 := mkfam [0; 1] tm.
Definition sysF := [ty_s; tm_s].

(** ** The user's Kleisli functions *)

Fixpoint kl_ty [g K L] (f : sub sysF ty_s g K L) (A : ty @ K) : ty (first L) :=
  match A with
  | tyvar v => at_var 0 f tyvar v
  | tyarr A B => tyarr (kl_ty f A) (kl_ty f B)
  | tyall A => tyall (kl_ty (up 0 f) A)
  end.

Fixpoint kl_tm [g K L] (f : sub sysF tm_s g K L) (t : tm @ K) : tm (first L) (first (second L)) :=
  match t with
  | tmvar v => at_var 1 f tmvar v
  | lam A u => lam (on f kl_ty A) (kl_tm (up 1 f) u)
  | app t u => app (kl_tm f t) (kl_tm f u)
  | tlam u => tlam (kl_tm (up 0 f) u)
  | tapp t A => tapp (kl_tm f t) (on f kl_ty A)
  end.

Definition ksF : klts sysF sysF := pair kl_ty (pair kl_tm tt).
Definition csF : ctors sysF 0 := @pair (ctor ty_s 0) _ (fun K v => tyvar v) (@pair (ctor tm_s 1) unit (fun K v => tmvar v) tt).

(** ** Their laws *)

Lemma ty_laws : kl_laws sysF ksF csF ty_s kl_ty.
Proof. kleisli_laws. Qed.

Lemma tm_laws : kl_laws sysF ksF csF tm_s kl_tm.
Proof. pose proof ty_laws. kleisli_laws. Qed.

#[export] Instance sysF_syn : Syn sysF ksF csF.
Proof. pose proof ty_laws; pose proof tm_laws; kleisli_syntax. Qed.

(** ** Substitutions *)

Notation tsub N M := (adj ty N M).
Notation sub N K K' := (adj (tm N) K K').

(** A sort's substitution of its own variables is declared once, by its
    [Subst] instance (the library's, for that sort of the syntax, the
    other sorts' scopes given), and written [subst a t]; a substitution
    of another sort's variables in a family by its [SubstOn] instance
    (the library's, for that sort and the family's function's laws, the
    family's other scopes given), written [subst_on a t].  Each is the form [names] leaves; [cbn] unfolds
    [subst] to the function along [asub], printed the same way.  Parsing
    spells out what printing leaves implicit. *)
#[export] Instance ty_subst : Subst ty (@tyvar) := syn_subst sysF_syn 0 (pair 0 (pair 0 tt)).
#[export] Instance tm_subst K : Subst (tm K) (@tmvar K) := syn_subst sysF_syn 1 (pair K (pair 0 tt)).
#[export] Instance tm_tysubst N : SubstOn ty (fun K => tm K N) := syn_subst_on sysF_syn 0 (pair 0 tt) tm_laws (pair 0 (pair N tt)).

Notation "A [ a ]" := (@subst ty _ _ _ _ a A)
  (at level 1, left associativity, only parsing).
Notation "t {{ a }}" := (@subst_on ty _ _ _ (tm_tysubst _) _ _ a t)
  (at level 1, left associativity, only parsing).
Notation "t [[ a ]]" := (@subst (tm _) _ _ _ _ a t)
  (at level 1, left associativity, only parsing).
(** Under binders [cbn] leaves the substitutions lifted, [up g s],
    printed [⇑ s]; the type substitution [a] of a term at a type in it
    is [narrow (gsub a)], printed [A {{ a }}]. *)
Notation "A [ a ]" := (@subst ty _ _ _ _ a A)
  (at level 1, left associativity, format "A  [ a ]", only printing).
Notation "t [[ a ]]" := (@subst (tm _) _ _ _ _ a t)
  (at level 1, left associativity, format "t  [[ a ]]", only printing).
Notation "t {{ a }}" := (@subst_on _ _ _ _ _ _ _ a t)
  (at level 1, left associativity, format "t  {{ a }}", only printing).
Notation "A [ s ]" := (kl_ty s A)
  (at level 1, left associativity, format "A  [ s ]", only printing).
Notation "t [[ s ]]" := (kl_tm s t)
  (at level 1, left associativity, format "t  [[ s ]]", only printing).
Notation "⇑ s" := (up _ s) (at level 9, s at level 9, format "⇑ s", only printing).
Notation "⇑ a" := (up _ (asub a)) (at level 9, a at level 9, format "⇑ a", only printing).
Notation "⇑ a" := (up _ (asub (a : _))) (at level 9, a at level 9, format "⇑ a", only printing).
Notation "{{ a }}" := (gsub a) (format "{{ a }}", only printing).
Notation "{{ a }}" := (gsub (a : _)) (format "{{ a }}", only printing).
Notation "↓ s" := (narrow s) (at level 9, s at level 9, format "↓ s", only printing).
Notation "A [ a ]" := (kl_ty (asub a) A)
  (at level 1, left associativity, format "A  [ a ]", only printing).
Notation "A [ a ]" := (kl_ty (asub (a : _)) A)
  (at level 1, left associativity, format "A  [ a ]", only printing).
Notation "A {{ a }}" := (kl_ty (narrow (gsub a)) A)
  (at level 1, left associativity, format "A  {{ a }}", only printing).
Notation "A {{ a }}" := (kl_ty (narrow (gsub (a : _))) A)
  (at level 1, left associativity, format "A  {{ a }}", only printing).
Notation "t [[ a ]]" := (kl_tm (asub a) t)
  (at level 1, left associativity, format "t  [[ a ]]", only printing).
Notation "t [[ a ]]" := (kl_tm (asub (a : _)) t)
  (at level 1, left associativity, format "t  [[ a ]]", only printing).
Notation "t {{ a }}" := (kl_tm (gsub a) t)
  (at level 1, left associativity, format "t  {{ a }}", only printing).
Notation "t {{ a }}" := (kl_tm (gsub (a : _)) t)
  (at level 1, left associativity, format "t  {{ a }}", only printing).
(** What [cbn] leaves at a variable: the substitution there. *)
Notation "v .[ s ]" := (var_at s v)
  (at level 1, left associativity, format "v .[ s ]", only printing).
Notation "v .[ a ]" := (var_at (asub a) v)
  (at level 1, left associativity, format "v .[ a ]", only printing).
Notation "v .[ a ]" := (var_at (asub (a : _)) v)
  (at level 1, left associativity, format "v .[ a ]", only printing).

(** A term substitution's payloads mapped by a type substitution:
    [a <&> {{ b }}], [a] then [b] on its payloads. *)
Notation "a <&> {{ b }}" := (@pmap (tm _) (tm _) (fun k u => @subst_on ty _ _ _ (tm_tysubst k) _ _ b u) _ _ a)
  (at level 50, left associativity, only parsing).
Notation "a <&> {{ b }}" := (pmap (fun k u => subst_on b u) a)
  (at level 50, left associativity, format "a  <&>  {{ b }}", only printing).
Notation "a <&> {{ b }}" := (pmap (fun k u => kl_tm (gsub b) u) a)
  (at level 50, left associativity, format "a  <&>  {{ b }}", only printing).
Notation "a <&> {{ b }}" := (pmap (fun k u => kl_tm (gsub (b : _)) u) a)
  (at level 50, left associativity, format "a  <&>  {{ b }}", only printing).

(** ** Type substitution in terms *)

Example tsub_tlam {N M K} (a : tsub N M) (b : tm (S N) K) :
  (tlam b) {{ a }} = tlam (b {{ lift a }}).
Proof. cbn; names; same_form. Qed.

Example tsub_lam {N M K} (a : tsub N M) (A : ty N) (b : tm N (S K)) :
  (lam A b) {{ a }} = lam (A [a]) (b {{ a }}).
Proof. cbn; names; same_form. Qed.

Example tsub_id {N K} (t : tm N K) : t {{ ⟦⟧ }} = t.
Proof. names; same_form. Qed.

Example tsub_fuse {N M P K} (a : tsub M P) (b : tsub N M) (t : tm N K) :
  t {{ b }} {{ a }} = t {{ b ⨾ a }}.
Proof. names; same_form. Qed.

Theorem topen_close {N K} x (t : tm N K) : t {{ ⟦ x \ · ⟧ }} {{ ⟦ · \ x ⟧ }} = t.
Proof. names; same_form. Qed.

Theorem tinst_subst_lift {N M K} (A : ty M) (a : tsub N M) (t : tm (S N) K) :
  t {{ lift a }} {{ ⟦ · := A ⟧ }} = t {{ ⟦ · := A | a ⟧ }}.
Proof. names; same_form. Qed.

Example tbeta {N K} (b : tm (S N) K) (A : ty N) x :
  (tapp (tlam b) A) {{ ⟦ x \ · ⟧ }} {{ ⟦ · \ x ⟧ }} = tapp (tlam b) A.
Proof. names; same_form. Qed.

Example tsub_tapp {N M K} (a : tsub N M) (t : tm N K) (A : ty N) :
  (tapp t A) {{ a }} = tapp (t {{ a }}) (A [a]).
Proof. cbn; names; same_form. Qed.

(** A term variable under a type substitution: only its type scope
    changes, with or without [cbn] first. *)
Example tsub_tmvar {N M K} (a : tsub N M) (v : var K) :
  (tmvar v) {{ a }} = tmvar v.
Proof. names; same_form. Qed.

Example tsub_lam_tmvar {N M K} (a : tsub N M) (A : ty N) :
  (lam A (tapp (tmvar (K := S K) bvar0) A)) {{ a }} = lam (A [a]) (tapp (tmvar bvar0) (A [a])).
Proof. cbn; names; same_form. Qed.

Example tsub_mat x y (A B : ty 0) (s : tsub 0 0) (t : tm 0 0) :
  t {{ ⟦ x := A ⟧ }} {{ ⟦ y := B ⟧ }} {{ s }} = t {{ ⟦ x := (A [⟦ y := B ⟧ ⨾ s]); y := (B [s]) | s ⟧ }}.
Proof. names; same_form. Qed.

(** ** Term substitution *)

Example sub_lam {N K K'} (a : sub N K K') (A : ty N) (b : tm N (S K)) :
  (lam A b) [[a]] = lam A (b [[lift a]]).
Proof. cbn; names; same_form. Qed.

Example sub_fuse {N K K' K''} (a : sub N K' K'') (b : sub N K K') (t : tm N K) :
  t [[b]] [[a]] = t [[b ⨾ a]].
Proof. names; same_form. Qed.

Example sub_var {N K K'} x (u : tm N K') (a : sub N K K') :
  (tmvar (fvar x 0)) [[ ⟦ x := u | a ⟧ ]] = u.
Proof. cbn; names; same_form. Qed.

Open Scope string_scope.

(** A named variable under a type binder: the payload's free type
    variable is shifted past it, by computation. *)
Example named_under_tlam :
  (tlam (tmvar (fvar "x" 0)) : tm 1 0) [[ ⟦ "x" := (lam (tyvar bvar0) (tmvar bvar0) : tm 1 0) ⟧ ]]
  = tlam (lam (tyvar (@mk_var 2 (mk_rvar None 1) stt)) (tmvar bvar0)).
Proof. reflexivity. Qed.

(** ** Term substitution under type binders

    Going under a type binder, the payloads are weakened past it: [names]
    shows them mapped by the type substitution [⟦ \ · as _ ⟧]: [a <&> {{ ⟦ \ · as _ ⟧ }}]. *)
Example sub_tlam_compose {N K K' K''} (a1 : sub N K K') (a2 : sub N K' K'') (b : tm (S N) K) :
  (tlam b) [[a1]] [[a2]] = (tlam b) [[a1 ⨾ a2]].
Proof. cbn; names; same_form. Qed.

Example sub_tlam_lam {N K K'} (a : sub N K K') (A : ty (S N)) (b : tm (S N) (S K)) :
  (tlam (lam A b)) [[a]] [[⟦⟧]] = (tlam (lam A b)) [[a]].
Proof. cbn; names; same_form. Qed.

(** Types under a type binder in a term: substituted with the lifted
    adjustment. *)
Example tsub_tlam_lam {N M K} (a : tsub N M) (A : ty (S N)) (b : tm (S N) (S K)) :
  (tlam (lam A b)) {{ a }} = tlam (lam (A [lift a]) (b {{ lift a }})).
Proof. cbn; names; same_form. Qed.

(** Types under type binders in a term: [cbn] leaves the term's type
    substitution lifted and narrowed to types. *)
Example tsub_tapp_tyall {N M K} (a : tsub N M) (t : tm N K) (B : ty (S (S N))) :
  (tapp t (tyall (tyall B))) {{ a }} = tapp (t {{ a }}) (tyall (tyall (B [lift (lift a)]))).
Proof. cbn; names; same_form. Qed.

Example tsub_lam_tapp {N M K} (a : tsub N M) (A B : ty N) (b : tm N (S K)) :
  (lam A (tapp b B)) {{ a }} = lam (A [a]) (tapp (b {{ a }}) (B [a])).
Proof. cbn; names; same_form. Qed.

(** A named variable's payload, under a type binder: its types weakened
    past it, by type substitution. *)
Example sub_tlam_inst x (u : tm 0 0) (b : tm 1 0) :
  (tlam b) [[ ⟦ x := u ⟧ ]] = tlam (b [[ ⟦ x := (u {{ ⟦ \ · as _ ⟧ }}) ⟧ ]]).
Proof. cbn; names; same_form. Qed.

(** Any substitution: its payloads mapped by that type substitution. *)
Example sub_tlam {N K K'} (a : sub N K K') (b : tm (S N) K) :
  (tlam b) [[a]] = tlam (b [[ a <&> {{ ⟦ \ · as _ ⟧ }} ]]).
Proof. cbn; names; same_form. Qed.

(** ** Commuting

    A type substitution outside a term substitution: pushed inside it,
    the term substitution's payloads type-substituted. *)
Example comm_sub {N M K K'} (b : tsub N M) (a : sub N K K') (t : tm N K) :
  t [[a]] {{b}} = t {{b}} [[ a <&> {{ b }} ]].
Proof. names; same_form. Qed.

Example comm_sub_lam {N M K K'} (b : tsub N M) (a : sub N K K') (A : ty N) (t : tm N (S K)) :
  (lam A t) [[a]] {{b}} = lam (A [b]) (t {{b}} [[ lift a <&> {{ b }} ]]).
Proof. cbn; names; same_form. Qed.
