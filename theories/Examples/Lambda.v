(** * The λ-calculus as a client of the library

    The user's side is this file's first two sections: an indexed
    inductive, one Kleisli function, and its laws, by one tactic.
    Everything about substitution then comes from the library: the
    substitution of the one sort by an adjustment ([asub], along which
    [kl] substitutes), its laws ([SingleNamesLaws]) and [names]
    ([SingleNames]). *)

From Stdlib Require Import Arith List Lia Bool StrictProp.
From ShiftedNames.Core Require Import Label Var Adjustment Scoped Indexed Syntax Names GPMap
  Single SingleLaws SingleSubst SingleNamesLaws SingleNames.
From ShiftedNames.Tests Require Import SameForm.
Import ListNotations.

(** ** The syntax *)

(** The scope is a (non-uniform) parameter, not an index: constructors do
    not store it, so extracted terms carry no scope information. *)
Inductive tm (N : nat) : Type :=
| tvar (v : var N)
| tconst (n : nat)
| tapp (t1 t2 : tm N)
| tlam (b : tm (S N)).

Arguments tvar {N} v.
Arguments tconst {N} n.
Arguments tapp {N} t1 t2.
Arguments tlam {N} b.

(** One sort, its family the terms. *)
Definition tm_s : fam 1 := mkfam [0] tm.
Definition lamS := [tm_s].

(** ** The user's one function, and its laws

    A Kleisli function, structural on terms: the substitution at a
    variable, [up] under [tlam]. *)
Fixpoint kl [g K L] (f : sub lamS tm_s g K L) (t : tm @ K) : tm (first L) :=
  match t with
  | tvar v => at_var 0 f tvar v
  | tconst n => tconst n
  | tapp t1 t2 => tapp (kl f t1) (kl f t2)
  | tlam b => tlam (kl (up 0 f) b)
  end.

Definition ksL : klts lamS lamS := pair kl tt.
Definition csL : ctors lamS 0 := @pair (ctor tm_s 0) unit (fun K v => tvar v) tt.

(** The syntax's laws, declared once ([kleisli_syntax]: the function's,
    by induction on terms, then the syntax's); the substitution's
    instance is found from them. *)
#[export] Instance lam_syn : Syn lamS ksL csL.
Proof. kleisli_syntax. Qed.

(** ** Substitution, from the library *)

Notation sub N M := (adj tm N M).

Declare Scope tm_scope.
(** The sort's substitution is found from the syntax's laws, the
    instance [lam_syn], and named once ([:= _]: its body found, so that
    it is not found anew at each use).  [t [a]] is [subst a t], the form
    [names] leaves; [cbn] unfolds it to [kl] along the library's
    [asub a], printed the same way. *)
#[export] Instance tm_subst : Subst tm _ := _.
Notation "t [ a ]" := (@subst tm _ _ _ _ a t)
  (at level 1, left associativity, format "t  [ a ]") : tm_scope.
Open Scope tm_scope.
(** Under binders [cbn] leaves the substitution lifted, [up 0 (asub a)],
    printed [⇑ a]: [tlam b] becomes [tlam (b [⇑ a])]. *)
Notation "t [ s ]" := (kl s t)
  (at level 1, left associativity, format "t  [ s ]", only printing).
Notation "⇑ s" := (up 0 s) (at level 9, s at level 9, format "⇑ s", only printing).
Notation "⇑ a" := (up 0 (asub a)) (at level 9, a at level 9, format "⇑ a", only printing).
Notation "⇑ a" := (up 0 (asub (a : _))) (at level 9, a at level 9, format "⇑ a", only printing).
Notation "t [ a ]" := (kl (asub a) t)
  (at level 1, left associativity, format "t  [ a ]", only printing).
Notation "t [ a ]" := (kl (asub (a : _)) t)
  (at level 1, left associativity, format "t  [ a ]", only printing).
(** What [cbn] leaves at a variable: the substitution there. *)
Notation "v .[ s ]" := (var_at s v)
  (at level 1, left associativity, format "v .[ s ]", only printing).
Notation "v .[ a ]" := (var_at (asub a) v)
  (at level 1, left associativity, format "v .[ a ]", only printing).
Notation "v .[ a ]" := (var_at (asub (a : _)) v)
  (at level 1, left associativity, format "v .[ a ]", only printing).

(** The substitution law: [t [a]] is its substitution, by conversion. *)
Definition tm_law := subst_law lamS 0 stt (pair 0 (tt : vec 0)) csL ksL (syn_all _ _ _ lam_syn) (syn_vars _ _ _ lam_syn).

(** A substitution on a variable: what the adjustment sends it to. *)
Lemma subst_tvar_eval {N M} (a : sub N M) (v : var N) :
  (tvar v) [a] = Indexed.eval (fun v => tvar v) (fun K ρ u => u [ρ]) a v.
Proof. exact (sl_var _ _ _ tm_law N M a v). Qed.

Lemma subst_tvar_rename {N M} (a : sub N M) (v : var N) (w : var M) :
  Indexed.apply_var a v = Rename w -> (tvar v) [a] = tvar w.
Proof. intros H; rewrite subst_tvar_eval; exact (eval_rename _ _ a v w H). Qed.

(** Instantiating a binder with an open term. *)
Example inst_open :
  (tlam (tapp (tvar (@bvar 3 1 stt)) (tvar bvar0)) : tm 2) [⟦ · := (tapp (tvar bvar0) (tconst 1)) ⟧]
  = (tlam (tapp (tapp (tvar (@bvar 2 1 stt)) (tconst 1)) (tvar bvar0)) : tm 1).
Proof. reflexivity. Qed.

(** The laws, with terms of any scope in substitutions. *)
Example subst_fuse {N M K} (a : sub M K) (b : sub N M) (t : tm N) : t [b] [a] = t [b ⨾ a].
Proof. exact (sl_comp _ _ _ tm_law N M K a b t). Qed.

Example subst_under {N M} (a : sub N M) (b : tm (S N)) : (tlam b) [a] = tlam (b [lift a]).
Proof. cbn; names; same_form. Qed.

Example subst_id {N} (t : tm N) : t [⟦⟧] = t.
Proof. exact (sl_id _ _ _ tm_law N t). Qed.

(** Instantiating with an open term, as a law: the variable gets the term
    with the identity payload. *)
Example inst_var {N} (u : tm N) : (tvar bvar0 : tm (S N)) [⟦ · := u ⟧] = u.
Proof. transitivity (u [⟦⟧]); [reflexivity|exact (sl_id _ _ _ tm_law N u)]. Qed.

(** ** [names]

    Substitution is the library's [subst], an abbreviation for the
    Kleisli extension of its [apply]: [cbn] pushes it through the
    constructors, and [names] does the rest. *)
Example subst_tlam {N M} (a : sub N M) (b : tm (S N)) :
  (tlam b) [a] = tlam b [lift a].
Proof. cbn; names; same_form. Qed.

Example subst_two_binders {N M} (a : sub N M) (b c : tm (S (S N))) :
  (tlam (tlam (tapp b c))) [a]
  = tlam (tlam (tapp b [lift (lift a)] c [lift (lift a)])).
Proof. cbn; names; same_form. Qed.

(** Opening the innermost bound variable as [x] is [t [⟦ · \ x ⟧]],
    closing [x] is [t [⟦ x \ · ⟧]], and instantiating with a term [u] is
    [t [⟦ · := u ⟧]]. *)
Theorem open_close {N} x (t : tm N) : t [⟦ x \ · ⟧] [⟦ · \ x ⟧] = t.
Proof. names; same_form. Qed.

Theorem close_open {N} x (t : tm (S N)) : t [⟦ · \ x ⟧] [⟦ x \ · ⟧] = t.
Proof. names; same_form. Qed.

Theorem open_subst_lift {N M} x (a : sub N M) (t : tm (S N)) :
  t [lift a] [⟦ · \ x ⟧] = t [⟦ · | Γ \ x | Γ[a] ⟧].
Proof. names; same_form. Qed.

Theorem inst_subst_lift {N M} (u : tm M) (a : sub N M) (t : tm (S N)) :
  t [lift a] [⟦ · := u ⟧] = t [⟦ · := u | a ⟧].
Proof. names; same_form. Qed.

Example names_terms {N} x (t : tm (S N)) (u : tm N) :
  (tapp (tlam t) u) [⟦ x \ · ⟧] [⟦ · \ x ⟧] = tapp (tlam t) u.
Proof. names; same_form. Qed.

Example subst_var {N} x : (tvar bvar0 : tm (S N)) [⟦ · \ x ⟧] = tvar x.
Proof. names; same_form. Qed.

(** A term that is a variable is substituted as a renaming. *)
Example subst_var_term x y (M : tm 0) : M [⟦ x := (tvar (fvar y 0)) ⟧] = M [⟦ x as (fvar y 0) ⟧].
Proof. names; same_form. Qed.

Example subst_var_term_atom x y (M : tm 0) (s : sub 0 0) :
  M [⟦ x := (tvar (fvar y 0)) ⟧ ⨾ s] = M [(⟦ x as (fvar y 0) ⟧ : sub 0 0)] [s].
Proof. names; same_form. Qed.

(** A variable that a substitution sends through an atom is left there. *)
Example var_through_atom x y (s : sub 0 0) :
  (tvar (fvar x 0) : tm 0) [⟦ x := (tvar (fvar y 0)) ⟧ ⨾ s] = (tvar (fvar y 0)) [s].
Proof. names; same_form. Qed.

(** Substitutions nested in substitutions are converted all the way down. *)
Example nested_var_var x y z (M : tm 0) :
  M [⟦ x := ((tvar (fvar y 0)) [⟦ y := (tvar (fvar z 0)) ⟧]) ⟧] = M [⟦ x as (fvar z 0) ⟧].
Proof. names; same_form. Qed.

Example nested_var_term x y (u M : tm 0) (s : sub 0 0) :
  M [⟦ x := ((tvar (fvar y 0)) [⟦ y := u ⟧ ⨾ s]) ⟧] = M [⟦ x := (u [s]) ⟧].
Proof. names; same_form. Qed.

(** A payload with an atom in it is materialised. *)
Example mat_atom x y (N L M : tm 0) (s : sub 0 0) :
  M [⟦ x := N ⟧] [⟦ y := L ⟧] [s] = M [⟦ x := (N [⟦ y := L ⟧ ⨾ s]); y := (L [s]) | s ⟧].
Proof. names; same_form. Qed.

(** A substitution in a term of a substitution is normalised as part of
    the payload of that term. *)
Example nested_var x y z (u M : tm 0) :
  M [⟦ x := (u [⟦ y := (tvar (fvar z 0)) ⟧]) ⟧] = M [⟦ x := (u [(⟦ y as (fvar z 0) ⟧ : sub 0 0)]) ⟧].
Proof. names; same_form. Qed.

Example nested_open_close x y (u N M : tm 0) :
  M [⟦ x := (u [⟦ y := N ⟧ ⨾ ⟦ y \ · ⟧ ⨾ ⟦ · \ y ⟧]) ⟧] = M [⟦ x := (u [⟦ y := N ⟧]) ⟧].
Proof. names; same_form. Qed.

Example nested_after x y (u N L M : tm 0) :
  M [⟦ x := (u [⟦ y := N ⟧]) ⟧ ⨾ ⟦ y := L ⟧] = M [⟦ x := (u [⟦ y := N ⟧ ⨾ ⟦ y := L ⟧]); y := L ⟧].
Proof. names; same_form. Qed.

(** With open terms: substituting after instantiating, the de Bruijn
    substitution lemma, and opening then substituting for the name. *)
Theorem inst_subst {N M} (u : tm N) (a : sub N M) (t : tm (S N)) :
  t [⟦ · := u ⟧] [a] = t [lift a] [⟦ · := (u [a]) ⟧].
Proof. names; same_form. Qed.

Theorem inst_inst {N} (u : tm (S N)) (v : tm N) (t : tm (S (S N))) :
  t [⟦ · := u ⟧] [⟦ · := v ⟧] = t [lift ⟦ · := v ⟧] [⟦ · := (u [⟦ · := v ⟧]) ⟧].
Proof. names; same_form. Qed.

Theorem open_inst {N} x (u : tm N) (t : tm (S N)) :
  t [⟦ · \ x ⟧] [⟦ x := u ⟧] = t [⟦ · := u ⟧].
Proof. names; same_form. Qed.

(** Barendregt's substitution lemma. *)
Theorem barendregt x y (L N M : tm 0) : label_lt x y ->
  M [⟦ x := N ⟧] [⟦ y := L ⟧] = M [⟦ y := (L [⟦ \ x as _ ⟧]) ⟧] [⟦ x := (N [⟦ y := L ⟧]) ⟧].
Proof. intros; names; same_form. Qed.

From Stdlib Require Import String.
Open Scope string_scope.

(** A payload is any adjustment from the term's scope, written [u⟨| σ ⟩],
    or [u⟨ c ⟩] for the context form [⟦ c ⟧]. *)
Example payload_bound :
  (tvar (fvar "x" 0) : tm 0) [⟦ ("x") := (tapp (tvar bvar0) (tvar (fvar "y" 0)) : tm 1)⟨ · := (tconst 7) ⟩ ⟧]
  = tapp (tconst 7) (tvar (fvar "y" 0)).
Proof. reflexivity. Qed.

Example payload_explicit (σ : sub 1 0) (u : tm 1) :
  (⟦ ("x") := u⟨| σ ⟩ ⟧ : sub 0 0) = ⟦ ("x") := u⟨| ⟦ | σ ⟧ ⟩ ⟧.
Proof. reflexivity. Qed.

(** ** Closed terms

    A name for the terms with no bound variables free, the ones a client
    mostly works with. *)
Notation trm := (tm 0).

Example trm_identity (t : trm) : t [⟦⟧] = t.
Proof. exact (sl_id _ _ _ tm_law 0 t). Qed.

Example trm_names (t u : trm) x :
  (tapp t (tvar (fvar x 0)) : trm) [⟦ x := u ⟧] = tapp (t [⟦ x := u ⟧]) u.
Proof. cbn; names; same_form. Qed.
