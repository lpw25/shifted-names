(** * The λ-calculus as a client of the library

    The user's side is this file's first two sections: an indexed
    inductive, one Kleisli-extension function, and its laws, each a routine
    induction.  Everything about substitution then comes from the library
    ([Subst]), given the syntax as instances of [SortKleisli] and
    [SortSyntax] (a sort with no others). *)

From Stdlib Require Import Arith List Lia Bool StrictProp.
From ShiftedNames.Core Require Import Label Var Adjustment Laws Scoped Indexed Syntax Sorts Subst Weak Names SubstNames.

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

(** ** The user's one function, and its laws

    A Kleisli function, structural on terms: a morphism at a variable,
    the witness one binder down under [tlam]. *)
Fixpoint kl {B M} (f : morph 0 0 tm B M) {K L} (x : descent 0 0 B M K L) (t : tm @ K) : tm @ out K L :=
  match t with
  | tvar v => f K L x v
  | tconst n => tconst n
  | tapp t1 t2 => tapp (kl f x t1) (kl f x t2)
  | tlam b => tlam (kl f (under 0 x) b)
  end.

Definition tm_laws : sort_laws 0 0 tm (fun K v => tvar v) (@kl).
Proof. kleisli_induction. Defined.

(** ** Substitution, from the library *)

#[export] Instance tm_kl : SortKleisli 0 0 tm := @kl.
#[export] Instance tm_sy : SortSyntax 0 0 tm := {| svar K v := tvar v; slaws := tm_laws |}.

(** Substitution: at the root, along the morphism of an adjustment (no
    other sorts, so their scopes are none: [tmB]). *)
Notation tmB := (⟪[] | 0 | []⟫ : scopes 0 0).
Declare Scope tm_scope.
Notation "t [ a ]" := ((sub0 (na := 0) (nb := 0) (F := tm) tmB _ _ (a : adj tm _ _) t : tm _))
  (at level 1, left associativity, only parsing) : tm_scope.
Open Scope tm_scope.
Notation "t [ a ]" := (skleisli _ _ (apply (na := 0) (nb := 0) (F := tm) _ a) here t)
  (at level 1, left associativity, format "t  [ a ]", only printing).

(** Substitutions: scoped adjustments whose payloads are terms of any
    scope. *)
Notation sub N M := (adj tm N M).

(** A substitution on a variable: what the adjustment sends it to. *)
Lemma subst_tvar_eval {N M} (a : sub N M) (v : var N) :
  (tvar v) [a] = Indexed.eval (fun v => tvar v) (fun K ρ u => u [ρ]) a v.
Proof. exact (Subst.subst_tvar_eval wk_found tmB a v). Qed.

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
Proof. exact (subst_compose wk_found tmB a b t). Qed.

Example subst_under {N M} (a : sub N M) (b : tm (S N)) : (tlam b) [a] = tlam (b [lift a]).
Proof. exact (f_equal tlam (kl_apply_lift wk_found _ a here b)). Qed.

Example subst_id {N} (t : tm N) : t [⟦⟧] = t.
Proof. exact (subst_identity tmB t). Qed.

(** Instantiating with an open term, as a law: the variable gets the term
    with the identity payload. *)
Example inst_var {N} (u : tm N) : (tvar bvar0 : tm (S N)) [⟦ · := u ⟧] = u.
Proof. transitivity (u [⟦⟧]); [reflexivity|exact (subst_identity tmB u)]. Qed.

(** ** [names]

    Substitution is the library's [subst], an abbreviation for the
    Kleisli extension of its [apply]: [cbn] pushes it through the
    constructors, and [names] does the rest. *)
Example subst_tlam {N M} (a : sub N M) (b : tm (S N)) :
  (tlam b) [a] = tlam b [lift a].
Proof. cbn; names; reflexivity. Qed.

Example subst_two_binders {N M} (a : sub N M) (b c : tm (S (S N))) :
  (tlam (tlam (tapp b c))) [a]
  = tlam (tlam (tapp b [lift (lift a)] c [lift (lift a)])).
Proof. cbn; names; reflexivity. Qed.

(** Opening the innermost bound variable as [x] is [t [⟦ · \ x ⟧]],
    closing [x] is [t [⟦ x \ · ⟧]], and instantiating with a term [u] is
    [t [⟦ · := u ⟧]]. *)
Theorem open_close {N} x (t : tm N) : t [⟦ x \ · ⟧] [⟦ · \ x ⟧] = t.
Proof. names; reflexivity. Qed.

Theorem close_open {N} x (t : tm (S N)) : t [⟦ · \ x ⟧] [⟦ x \ · ⟧] = t.
Proof. names; reflexivity. Qed.

Theorem open_subst_lift {N M} x (a : sub N M) (t : tm (S N)) :
  t [lift a] [⟦ · \ x ⟧] = t [⟦ · | Γ \ x | Γ[a] ⟧].
Proof. names; reflexivity. Qed.

Theorem inst_subst_lift {N M} (u : tm M) (a : sub N M) (t : tm (S N)) :
  t [lift a] [⟦ · := u ⟧] = t [⟦ · := u | a ⟧].
Proof. names; reflexivity. Qed.

Example names_terms {N} x (t : tm (S N)) (u : tm N) :
  (tapp (tlam t) u) [⟦ x \ · ⟧] [⟦ · \ x ⟧] = tapp (tlam t) u.
Proof. names; reflexivity. Qed.

Example subst_var {N} x : (tvar bvar0 : tm (S N)) [⟦ · \ x ⟧] = tvar x.
Proof. names; reflexivity. Qed.

(** A term that is a variable is substituted as a renaming. *)
Example subst_var_term x y (M : tm 0) : M [⟦ x := (tvar (fvar y 0)) ⟧] = M [⟦ x as (fvar y 0) ⟧].
Proof. names; reflexivity. Qed.

Example subst_var_term_atom x y (M : tm 0) (s : sub 0 0) :
  M [⟦ x := (tvar (fvar y 0)) ⟧ ⨾ s] = M [(⟦ x as (fvar y 0) ⟧ : sub 0 0)] [s].
Proof. names; reflexivity. Qed.

(** A variable that a substitution sends through an atom is left there. *)
Example var_through_atom x y (s : sub 0 0) :
  (tvar (fvar x 0) : tm 0) [⟦ x := (tvar (fvar y 0)) ⟧ ⨾ s] = (tvar (fvar y 0)) [s].
Proof. names; reflexivity. Qed.

(** Substitutions nested in substitutions are converted all the way down. *)
Example nested_var_var x y z (M : tm 0) :
  M [⟦ x := ((tvar (fvar y 0)) [⟦ y := (tvar (fvar z 0)) ⟧]) ⟧] = M [⟦ x as (fvar z 0) ⟧].
Proof. names; reflexivity. Qed.

Example nested_var_term x y (u M : tm 0) (s : sub 0 0) :
  M [⟦ x := ((tvar (fvar y 0)) [⟦ y := u ⟧ ⨾ s]) ⟧] = M [⟦ x := (u [s]) ⟧].
Proof. names; reflexivity. Qed.

(** A payload with an atom in it is materialised. *)
Example mat_atom x y (N L M : tm 0) (s : sub 0 0) :
  M [⟦ x := N ⟧] [⟦ y := L ⟧] [s] = M [⟦ x := (N [⟦ y := L ⟧ ⨾ s]); y := (L [s]) | s ⟧].
Proof. names; reflexivity. Qed.

(** A substitution in a term of a substitution is normalised as part of
    the payload of that term. *)
Example nested_var x y z (u M : tm 0) :
  M [⟦ x := (u [⟦ y := (tvar (fvar z 0)) ⟧]) ⟧] = M [⟦ x := (u [(⟦ y as (fvar z 0) ⟧ : sub 0 0)]) ⟧].
Proof. names; reflexivity. Qed.

Example nested_open_close x y (u N M : tm 0) :
  M [⟦ x := (u [⟦ y := N ⟧ ⨾ ⟦ y \ · ⟧ ⨾ ⟦ · \ y ⟧]) ⟧] = M [⟦ x := (u [⟦ y := N ⟧]) ⟧].
Proof. names; reflexivity. Qed.

Example nested_after x y (u N L M : tm 0) :
  M [⟦ x := (u [⟦ y := N ⟧]) ⟧ ⨾ ⟦ y := L ⟧] = M [⟦ x := (u [⟦ y := N ⟧ ⨾ ⟦ y := L ⟧]); y := L ⟧].
Proof. names; reflexivity. Qed.

(** With open terms: substituting after instantiating, the de Bruijn
    substitution lemma, and opening then substituting for the name. *)
Theorem inst_subst {N M} (u : tm N) (a : sub N M) (t : tm (S N)) :
  t [⟦ · := u ⟧] [a] = t [lift a] [⟦ · := (u [a]) ⟧].
Proof. names; reflexivity. Qed.

Theorem inst_inst {N} (u : tm (S N)) (v : tm N) (t : tm (S (S N))) :
  t [⟦ · := u ⟧] [⟦ · := v ⟧] = t [lift ⟦ · := v ⟧] [⟦ · := (u [⟦ · := v ⟧]) ⟧].
Proof. names; reflexivity. Qed.

Theorem open_inst {N} x (u : tm N) (t : tm (S N)) :
  t [⟦ · \ x ⟧] [⟦ x := u ⟧] = t [⟦ · := u ⟧].
Proof. names; reflexivity. Qed.

(** Barendregt's substitution lemma. *)
Theorem barendregt x y (L N M : tm 0) : label_lt x y ->
  M [⟦ x := N ⟧] [⟦ y := L ⟧] = M [⟦ y := (L [⟦ \ x as _ ⟧]) ⟧] [⟦ x := (N [⟦ y := L ⟧]) ⟧].
Proof. intros; names; reflexivity. Qed.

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
Proof. exact (subst_identity tmB t). Qed.

Example trm_names (t u : trm) x :
  (tapp t (tvar (fvar x 0)) : trm) [⟦ x := u ⟧] = tapp (t [⟦ x := u ⟧]) u.
Proof. cbn; names; reflexivity. Qed.
