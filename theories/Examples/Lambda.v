(** * The λ-calculus as a client of the library

    The user's side is this file's first two sections: an indexed
    inductive, one Kleisli function, and its laws, by one tactic.
    Everything about substitution then comes from the library: the
    substitution of the one sort by an adjustment ([asub], along which
    [kl] substitutes), its laws ([SingleNamesLaws]) and [names]
    ([SingleNames]). *)

From Stdlib Require Import Arith List Lia Bool StrictProp.
From ShiftedNames.Core Require Import Label Var Adjustment Scoped Indexed Syntax Names GPMap
  Single SingleLaws SingleSubst SingleNamesLaws NamesTac.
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

(** One sort, its family the terms (with sort [0]'s scope). *)
Definition tm_s : fam 1 := Fam [0] tm.
Definition lam_sig : syntax 1 := [tm_s].

(** ** The user's one function, and its laws

    A Kleisli function, structural on terms: the substitution at a
    variable, [up] under [tlam]. *)
Fixpoint kl [g K L] (f : sub lam_sig 0 g K L) (t : tm @ K) : tm (first L) :=
  match t with
  | tvar v => at_var 0 f tvar v
  | tconst n => tconst n
  | tapp t1 t2 => tapp (kl f t1) (kl f t2)
  | tlam b => tlam (kl (up 0 f) b)
  end.

(** The syntax: its signature with its function and its variable
    constructor; its laws proved once ([lawful]: the function's, by
    induction on terms, then the syntax's). *)
Definition lamS := Syn lam_sig kl (@tvar).

Lemma lam_laws : Lawful lamS.
Proof. lawful. Qed.

(** ** Substitution, from the library *)

Abbreviation sub N M := (adj tm N M).

(** The sort's substitution, from the syntax's laws: [subst a t], the
    form [names] leaves.  [cbn] unfolds it to [kl] along the library's
    [asub a] (under a binder, along [up 0 (asub a)]), which [names]
    writes back as [subst]. *)
#[export] Instance tm_subst : Subst tm _ := lawful_subst lam_laws.

(** The substitution law: [subst a t] is its substitution, by conversion. *)
Definition tm_law := subst_law lam_sig 0 stt (pair 0 (tt : vec 0)) (@tvar) kl (lawful_all _ _ _ lam_laws) (lawful_vars _ _ _ lam_laws).

(** A substitution on a variable: what the adjustment sends it to. *)
Lemma subst_tvar_eval {N M} (a : sub N M) (v : var N) :
  subst a (tvar v) = Indexed.eval (fun v => tvar v) (fun K ρ u => subst ρ u) a v.
Proof. exact (sl_var _ _ _ tm_law N M a v). Qed.

Lemma subst_tvar_rename {N M} (a : sub N M) (v : var N) (w : var M) :
  Indexed.apply_var a v = Rename w -> subst a (tvar v) = tvar w.
Proof. intros H; rewrite subst_tvar_eval; exact (eval_rename _ _ a v w H). Qed.

(** Instantiating a binder with an open term. *)
Example inst_open :
  subst ⟦ · := (tapp (tvar bvar0) (tconst 1)) ⟧ (tlam (tapp (tvar (@bvar 3 1 stt)) (tvar bvar0)) : tm 2)
  = (tlam (tapp (tapp (tvar (@bvar 2 1 stt)) (tconst 1)) (tvar bvar0)) : tm 1).
Proof. reflexivity. Qed.

(** The laws, with terms of any scope in substitutions. *)
Example subst_fuse {N M K} (a : sub M K) (b : sub N M) (t : tm N) : subst a (subst b t) = subst (b ⨾ a) t.
Proof. exact (sl_comp _ _ _ tm_law N M K a b t). Qed.

Example subst_under {N M} (a : sub N M) (b : tm (S N)) : subst a (tlam b) = tlam (subst (lift a) b).
Proof. cbn; names; reflexivity. Qed.

Example subst_id {N} (t : tm N) : subst ⟦⟧ t = t.
Proof. exact (sl_id _ _ _ tm_law N t). Qed.

(** Instantiating with an open term, as a law: the variable gets the term
    with the identity payload. *)
Example inst_var {N} (u : tm N) : subst ⟦ · := u ⟧ (tvar bvar0 : tm (S N)) = u.
Proof. transitivity (subst ⟦⟧ u); [reflexivity|exact (sl_id _ _ _ tm_law N u)]. Qed.

(** ** [names]

    Substitution is the library's [subst], an abbreviation for the
    Kleisli extension of its [apply]: [cbn] pushes it through the
    constructors, and [names] does the rest. *)
Example subst_tlam {N M} (a : sub N M) (b : tm (S N)) :
  subst a (tlam b) = tlam (subst (lift a) b).
Proof. cbn; names; reflexivity. Qed.

Example subst_two_binders {N M} (a : sub N M) (b c : tm (S (S N))) :
  subst a (tlam (tlam (tapp b c)))
  = tlam (tlam (tapp (subst (lift (lift a)) b) (subst (lift (lift a)) c))).
Proof. cbn; names; reflexivity. Qed.

(** Opening the innermost bound variable as [x] is [subst ⟦ · \ x ⟧ t],
    closing [x] is [subst ⟦ x \ · ⟧ t], and instantiating with a term [u] is
    [subst ⟦ · := u ⟧ t]. *)
Theorem open_close {N} x (t : tm N) : subst ⟦ · \ x ⟧ (subst ⟦ x \ · ⟧ t) = t.
Proof. names; reflexivity. Qed.

Theorem close_open {N} x (t : tm (S N)) : subst ⟦ x \ · ⟧ (subst ⟦ · \ x ⟧ t) = t.
Proof. names; reflexivity. Qed.

Theorem open_subst_lift {N M} x (a : sub N M) (t : tm (S N)) :
  subst ⟦ · \ x ⟧ (subst (lift a) t) = subst ⟦ · | Γ \ x | Γ[a] ⟧ t.
Proof. names; reflexivity. Qed.

Theorem inst_subst_lift {N M} (u : tm M) (a : sub N M) (t : tm (S N)) :
  subst ⟦ · := u ⟧ (subst (lift a) t) = subst ⟦ · := u | a ⟧ t.
Proof. names; reflexivity. Qed.

Example names_terms {N} x (t : tm (S N)) (u : tm N) :
  subst ⟦ · \ x ⟧ (subst ⟦ x \ · ⟧ (tapp (tlam t) u)) = tapp (tlam t) u.
Proof. names; reflexivity. Qed.

Example subst_var {N} x : subst ⟦ · \ x ⟧ (tvar bvar0 : tm (S N)) = tvar x.
Proof. names; reflexivity. Qed.

(** A term that is a variable is substituted as a renaming. *)
Example subst_var_term x y (M : tm 0) : subst ⟦ x := (tvar (fvar y 0)) ⟧ M = subst ⟦ x as a; y as a \ y as a ⟧ M.
Proof. names; reflexivity. Qed.

Example subst_var_term_atom x y (M : tm 0) (s : sub 0 0) :
  subst (⟦ x := (tvar (fvar y 0)) ⟧ ⨾ s) M = subst s (subst (⟦ x as a; y as a \ y as a ⟧ : sub 0 0) M).
Proof. names; reflexivity. Qed.

(** A variable that a substitution sends through an atom is left there. *)
Example var_through_atom x y (s : sub 0 0) :
  subst (⟦ x := (tvar (fvar y 0)) ⟧ ⨾ s) (tvar (fvar x 0) : tm 0) = subst s (tvar (fvar y 0)).
Proof. names; reflexivity. Qed.

(** Substitutions nested in substitutions are converted all the way down. *)
Example nested_var_var x y z (M : tm 0) :
  subst ⟦ x := (subst ⟦ y := (tvar (fvar z 0)) ⟧ (tvar (fvar y 0))) ⟧ M = subst ⟦ x as a; z as a \ z as a ⟧ M.
Proof. names; reflexivity. Qed.

Example nested_var_term x y (u M : tm 0) (s : sub 0 0) :
  subst ⟦ x := (subst (⟦ y := u ⟧ ⨾ s) (tvar (fvar y 0))) ⟧ M = subst ⟦ x := (subst s u) ⟧ M.
Proof. names; reflexivity. Qed.

(** A payload with an atom in it is materialised. *)
Example mat_atom x y (N L M : tm 0) (s : sub 0 0) :
  subst s (subst ⟦ y := L ⟧ (subst ⟦ x := N ⟧ M)) = subst ⟦ x := (subst (⟦ y := L ⟧ ⨾ s) N); y := (subst s L) | s ⟧ M.
Proof. names; reflexivity. Qed.

(** A substitution in a term of a substitution is normalised as part of
    the payload of that term. *)
Example nested_var x y z (u M : tm 0) :
  subst ⟦ x := (subst ⟦ y := (tvar (fvar z 0)) ⟧ u) ⟧ M = subst ⟦ x := (subst (⟦ y as a; z as a \ z as a ⟧ : sub 0 0) u) ⟧ M.
Proof. names; reflexivity. Qed.

Example nested_open_close x y (u N M : tm 0) :
  subst ⟦ x := (subst (⟦ y := N ⟧ ⨾ ⟦ y \ · ⟧ ⨾ ⟦ · \ y ⟧) u) ⟧ M = subst ⟦ x := (subst ⟦ y := N ⟧ u) ⟧ M.
Proof. names; reflexivity. Qed.

Example nested_after x y (u N L M : tm 0) :
  subst (⟦ x := (subst ⟦ y := N ⟧ u) ⟧ ⨾ ⟦ y := L ⟧) M = subst ⟦ x := (subst (⟦ y := N ⟧ ⨾ ⟦ y := L ⟧) u); y := L ⟧ M.
Proof. names; reflexivity. Qed.

(** With open terms: substituting after instantiating, the de Bruijn
    substitution lemma, and opening then substituting for the name. *)
Theorem inst_subst {N M} (u : tm N) (a : sub N M) (t : tm (S N)) :
  subst a (subst ⟦ · := u ⟧ t) = subst ⟦ · := (subst a u) ⟧ (subst (lift a) t).
Proof. names; reflexivity. Qed.

Theorem inst_inst {N} (u : tm (S N)) (v : tm N) (t : tm (S (S N))) :
  subst ⟦ · := v ⟧ (subst ⟦ · := u ⟧ t) = subst ⟦ · := (subst ⟦ · := v ⟧ u) ⟧ (subst (lift ⟦ · := v ⟧) t).
Proof. names; reflexivity. Qed.

Theorem open_inst {N} x (u : tm N) (t : tm (S N)) :
  subst ⟦ x := u ⟧ (subst ⟦ · \ x ⟧ t) = subst ⟦ · := u ⟧ t.
Proof. names; reflexivity. Qed.

(** Barendregt's substitution lemma. *)
Theorem barendregt x y (L N M : tm 0) : label_lt x y ->
  subst ⟦ y := L ⟧ (subst ⟦ x := N ⟧ M) = subst ⟦ x := (subst ⟦ y := L ⟧ N) ⟧ (subst ⟦ y := (subst ⟦ \ x as _ ⟧ L) ⟧ M).
Proof. intros; names; reflexivity. Qed.

From Stdlib Require Import String.
Open Scope string_scope.

(** A payload is any adjustment from the term's scope, written [u⟨| σ ⟩],
    or [u⟨ c ⟩] for the context form [⟦ c ⟧]. *)
Example payload_bound :
  subst ⟦ ("x") := (tapp (tvar bvar0) (tvar (fvar "y" 0)) : tm 1)⟨ · := (tconst 7) ⟩ ⟧ (tvar (fvar "x" 0) : tm 0)
  = tapp (tconst 7) (tvar (fvar "y" 0)).
Proof. reflexivity. Qed.

Example payload_explicit (σ : sub 1 0) (u : tm 1) :
  (⟦ ("x") := u⟨| σ ⟩ ⟧ : sub 0 0) = ⟦ ("x") := u⟨| ⟦ | σ ⟧ ⟩ ⟧.
Proof. reflexivity. Qed.

(** ** Closed terms

    A name for the terms with no bound variables free, the ones a client
    mostly works with. *)
Abbreviation trm := (tm 0).

Example trm_identity (t : trm) : subst ⟦⟧ t = t.
Proof. exact (sl_id _ _ _ tm_law 0 t). Qed.

Example trm_names (t u : trm) x :
  subst ⟦ x := u ⟧ (tapp t (tvar (fvar x 0)) : trm) = tapp (subst ⟦ x := u ⟧ t) u.
Proof. cbn; names; reflexivity. Qed.
