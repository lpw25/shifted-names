(** * System F<: with records and patterns: the syntax

    The language of the POPLmark challenge (parts 1B and 2B).  Types
    have type variables, terms type variables and term variables, as in
    [SystemF.v].  Universal types and type abstractions carry their
    bound.

    A record type is a chain of fields ending in [trnil]:
    [trcons l A R] is the field [l : A] before the record type [R], and
    a record is a chain [rcons l t r] ending in [rnil].  Labels of
    fields are strings.  A label may occur twice: the first field of
    that label is the one there is ([rlook], [field]), in types and in
    records alike, so no rule needs labels distinct.

    A pattern is written in order, with its body: [plet t k] matches
    [t] against [k], which reads a stack of values ([t]'s to start
    with): [pvar A k'] binds the top of the stack, of type [A], for
    [k'], and [prcd ls k'] replaces the top of the stack, a record, by
    its fields [ls] in order.  When the stack is empty, [k'] is the
    body.  So POPLmark's [let {l = x : A, m = {n = y : B}} = t in b] is
    [plet t (prcd [l; m] (pvar A (prcd [n] (pvar B b'))))], [b'] being
    [b] with [x] and [y] bound in that order.  The pattern's binders are
    ordinary binders, one at a time. *)

From Stdlib Require Import Arith List StrictProp Lia String.
From ShiftedNames.Core Require Import Label Var Adjustment Scoped Indexed Syntax Names GPMap
  Single SingleLaws SingleSubst SingleNamesLaws SingleNames.
From ShiftedNames.Tests Require Import SameForm.
Import ListNotations.

(** ** The syntax *)

Inductive ty (N : nat) : Type :=
| tyvar (v : var N)
| top
| arr (A B : ty N)
| all (A : ty N) (B : ty (S N))
| trnil
| trcons (l : string) (A : ty N) (R : ty N).

Arguments tyvar {N} v.
Arguments top {N}.
Arguments arr {N} A B.
Arguments all {N} A B.
Arguments trnil {N}.
Arguments trcons {N} l A R.

Inductive tm (N K : nat) : Type :=
| tmvar (v : var K)
| abs (A : ty N) (b : tm N (S K))
| app (t u : tm N K)
| tabs (A : ty N) (b : tm (S N) K)
| tapp (t : tm N K) (A : ty N)
| rnil
| rcons (l : string) (t : tm N K) (r : tm N K)
| proj (t : tm N K) (l : string)
| plet (t : tm N K) (k : tm N K)
| pvar (A : ty N) (k : tm N (S K))
| prcd (ls : list string) (k : tm N K).

Arguments tmvar {N K} v.
Arguments abs {N K} A b.
Arguments app {N K} t u.
Arguments tabs {N K} A b.
Arguments tapp {N K} t A.
Arguments rnil {N K}.
Arguments rcons {N K} l t r.
Arguments proj {N K} t l.
Arguments plet {N K} t k.
Arguments pvar {N K} A k.
Arguments prcd {N K} ls k.

Definition ty_s : fam 2 := Fam [0] ty.
Definition tm_s : fam 2 := Fam [0; 1] tm.
Definition fsub_sig : syntax 2 := [ty_s; tm_s].

(** ** The Kleisli functions *)

Fixpoint kl_ty [g K L] (f : sub fsub_sig 0 g K L) (A : ty @ K) : ty (first L) :=
  match A with
  | tyvar v => at_var 0 f tyvar v
  | top => top
  | arr A B => arr (kl_ty f A) (kl_ty f B)
  | all A B => all (kl_ty f A) (kl_ty (up 0 f) B)
  | trnil => trnil
  | trcons l A R => trcons l (kl_ty f A) (kl_ty f R)
  end.

Fixpoint kl_tm [g K L] (f : sub fsub_sig 1 g K L) (t : tm @ K) : tm (first L) (first (second L)) :=
  match t with
  | tmvar v => at_var 1 f tmvar v
  | abs A b => abs (on f kl_ty A) (kl_tm (up 1 f) b)
  | app t u => app (kl_tm f t) (kl_tm f u)
  | tabs A b => tabs (on f kl_ty A) (kl_tm (up 0 f) b)
  | tapp t A => tapp (kl_tm f t) (on f kl_ty A)
  | rnil => rnil
  | rcons l t r => rcons l (kl_tm f t) (kl_tm f r)
  | proj t l => proj (kl_tm f t) l
  | plet t k => plet (kl_tm f t) (kl_tm f k)
  | pvar A k => pvar (on f kl_ty A) (kl_tm (up 1 f) k)
  | prcd ls k => prcd ls (kl_tm f k)
  end.

Definition fsub := Syn fsub_sig (kl_ty, kl_tm) (@tyvar, @tmvar).

Lemma fsub_laws : Lawful fsub.
Proof. lawful. Qed.

(** ** Substitutions, as in [SystemF.v] *)

Notation tsub N M := (adj ty N M).
Notation sub N K K' := (adj (tm N) K K').

#[export] Instance ty_subst : Subst ty _ := lawful_subst fsub_laws.
#[export] Instance tm_subst K : Subst (tm K) _ := lawful_subst fsub_laws.
#[export] Instance tm_tysubst N : SubstOn ty (fun K => tm K N) := lawful_subst_on fsub_laws.

Notation "A [ a ]" := (@subst ty _ _ _ _ a A)
  (at level 1, left associativity, only parsing).
Notation "t {{ a }}" := (@subst_on ty _ _ ((fun K N => tm N K) _) _ _ _ a t)
  (at level 1, left associativity, only parsing).
Notation "t [[ a ]]" := (@subst (tm _) _ _ _ _ a t)
  (at level 1, left associativity, only parsing).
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
Notation "v .[ s ]" := (var_at s v)
  (at level 1, left associativity, format "v .[ s ]", only printing).
Notation "v .[ a ]" := (var_at (asub a) v)
  (at level 1, left associativity, format "v .[ a ]", only printing).
Notation "v .[ a ]" := (var_at (asub (a : _)) v)
  (at level 1, left associativity, format "v .[ a ]", only printing).
Notation "a <&> {{ b }}" := (@pmap (tm _) (tm _) (fun k u => @subst_on ty _ _ (fun N => tm N k) _ _ _ b u) _ _ a)
  (at level 50, left associativity, only parsing).
Notation "a <&> {{ b }}" := (pmap (fun k u => subst_on b u) a)
  (at level 50, left associativity, format "a  <&>  {{ b }}", only printing).
Notation "a <&> {{ b }}" := (pmap (fun k u => kl_tm (gsub b) u) a)
  (at level 50, left associativity, format "a  <&>  {{ b }}", only printing).
Notation "a <&> {{ b }}" := (pmap (fun k u => kl_tm (gsub (b : _)) u) a)
  (at level 50, left associativity, format "a  <&>  {{ b }}", only printing).

(** ** Records *)

(** The type of the field [l] of a record type: the first field [l]. *)
Fixpoint rlook {N} (l : string) (R : ty N) : option (ty N) :=
  match R with
  | trcons l' A R' => if String.eqb l l' then Some A else rlook l R'
  | _ => None
  end.

(** [R] without its fields [l]. *)
Fixpoint rdrop {N} (l : string) (R : ty N) : ty N :=
  match R with
  | trcons l' A R' => if String.eqb l l' then rdrop l R' else trcons l' A (rdrop l R')
  | _ => R
  end.

(** A chain of fields ending in a type variable. *)
Fixpoint var_tail {N} (R : ty N) : Prop :=
  match R with
  | tyvar _ => True
  | trcons _ _ R' => var_tail R'
  | _ => False
  end.

Fixpoint is_rcd {N} (R : ty N) : Prop :=
  match R with
  | trnil => True
  | trcons _ _ R' => is_rcd R'
  | _ => False
  end.

(** The field [l] of a record. *)
Fixpoint field {N K} (l : string) (r : tm N K) : option (tm N K) :=
  match r with
  | rcons l' t r' => if String.eqb l l' then Some t else field l r'
  | _ => None
  end.

(** The size of a type, which renamings keep. *)
Fixpoint size {N} (A : ty N) : nat :=
  match A with
  | tyvar _ | top | trnil => 1
  | arr A B | all A B => S (size A + size B)
  | trcons _ A R => S (size A + size R)
  end.
