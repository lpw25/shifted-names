(** * Variables computed from one

    A sort's variable at a renaming, [tvar (rn_var r v)], with [v] not
    written out, is read as the substitution it is, [rename r (tvar v)]
    ([SingleNames.var_laws]); a weakening among them:
    [tvar (rn_var ⟦ \ x as _ ⟧ v)] is [subst ⟦ \ x as _ ⟧ (tvar v)] and
    [tvar (rn_var ⟦ \ · as _ ⟧ v)] is [subst ⟦ \ · as _ ⟧ (tvar v)].  The
    two sides are not convertible: the reading is a lemma
    ([RenamingBase.tv_rn_var]).

    The other way, a substitution by a renaming left on such a variable
    is shown as the variable ([SingleNames.var_show]): a weakening as
    [rn_var] of it, [rn_var ⟦ \ x as _ ⟧ v] or [rn_var ⟦ \ · as _ ⟧ v]
    (the weakening in the form [names] leaves an adjustment in, which
    prints as written: [shows] compares the printed goal), a composite
    as the steps nested, the first innermost, and any other renaming as
    [rn_var r v]. *)
From Stdlib Require Import String StrictProp.
From ShiftedNames.Core Require Import Label Var Adjustment Indexed Syntax Names Single SingleSubst NamesTac Renaming.
From ShiftedNames.Examples Require Lambda SystemF.
From ShiftedNames.Tests Require Import SameForm.
Open Scope string_scope.

Module L.
Import Lambda.

(** The equations themselves. *)
Goal forall N x (v : var N), tvar (rn_var ⟦ \ x as _ ⟧ v) = subst ⟦ \ x as _ ⟧ (tvar v).
Proof. intros. names; same_form. Qed.

Goal forall N (v : var N), tvar (rn_var ⟦ \ · as _ ⟧ v) = subst ⟦ \ · as _ ⟧ (tvar v).
Proof. intros. names; same_form. Qed.

Goal forall N M (r : renaming N M) (v : var N), rename r (tvar v) = tvar (rn_var r v).
Proof. intros. names; same_form. Qed.

(** What [names] leaves: the variable, also with no other
    substitution in the goal. *)
Goal forall N x (v : var N) (P : tm N -> Prop), P (subst ⟦ \ x as _ ⟧ (tvar v)) -> P (tvar (rn_var ⟦ \ x as _ ⟧ v)).
Proof.
  intros N x v P H. names.
  shows (P (tvar (rn_var ⟦ \ x as _ ⟧ v))).
  names in H. exact H.
Qed.

(** The forms shown: a weakening as [rn_var] of it. *)
Goal forall N x (v : var N) (P : tm N -> Prop), P (subst ⟦ \ x as _ ⟧ (tvar v)).
Proof. intros. names. shows (P (tvar (rn_var ⟦ \ x as _ ⟧ v))). Abort.

Goal forall N (v : var N) (P : tm (S N) -> Prop), P (subst ⟦ \ · as _ ⟧ (tvar v)).
Proof. intros. names. shows (P (tvar (rn_var ⟦ \ · as _ ⟧ v))). Abort.

(** A composite of weakenings: the steps nested, the first innermost
    (in the normal form's order: the bound weakening last). *)
Goal forall N x y (v : var N) (P : tm (S N) -> Prop), P (subst (⟦ \ x as _ ⟧ ⨾ ⟦ \ · as _ ⟧ ⨾ ⟦ \ y as _ ⟧) (tvar v)).
Proof.
  intros. names.
  shows (P (tvar (rn_var ⟦ \ · as _ ⟧ (rn_var ⟦ \ y as _ ⟧ (rn_var ⟦ \ x as _ ⟧ v))))).
Abort.

(** A renaming atom, as [rename] or as [to_adj] of it. *)
Goal forall N M (r : renaming N M) (v : var N) (P : tm M -> Prop), P (rename r (tvar v)).
Proof. intros. names. lazymatch goal with |- P (tvar (rn_var r v)) => idtac end. Abort.

Goal forall N M (r : renaming N M) (v : var N) (P : tm M -> Prop), P (subst (to_adj r) (tvar v)).
Proof. intros. names. lazymatch goal with |- P (tvar (rn_var r v)) => idtac end. Abort.

(** Any other renaming, of the forms or over atoms: [rn_var] of it. *)
Goal forall N x y (v : var N) (P : tm N -> Prop), P (subst ⟦ x \ y ⟧ (tvar v)).
Proof. intros. names. lazymatch goal with |- P (tvar (rn_var _ v)) => change (P (tvar (rn_var ⟦ x \ y ⟧ v))) end. Abort.

Goal forall N x (v : var (S N)) (P : tm N -> Prop), P (subst ⟦ · \ x ⟧ (tvar v)).
Proof. intros. names. lazymatch goal with |- P (tvar (rn_var _ v)) => change (P (tvar (rn_var ⟦ · \ x ⟧ v))) end. Abort.

Goal forall N M (r : renaming N M) (v : var (S N)) (P : tm (S M) -> Prop), P (rename ⟦ · | r ⟧ (tvar v)).
Proof. intros. names. lazymatch goal with |- P (tvar (rn_var _ v)) => change (P (tvar (rn_var ⟦ · | r ⟧ v))) end. Abort.

Goal forall N M x (r : renaming N M) (v : var N) (P : tm M -> Prop), P (subst (⟦ \ x as _ ⟧ ⨾ to_adj r) (tvar v)).
Proof. intros. names. shows (P (tvar (rn_var r (rn_var ⟦ \ x as _ ⟧ v)))). Abort.

(** Shown so, read again, shown the same. *)
Goal forall N M x y (r : renaming N M) (v : var (S N)) (w : var N) (P : tm (S M) -> tm N -> tm N -> Prop),
  P (rename ⟦ · | r ⟧ (tvar v)) (subst ⟦ x \ y ⟧ (tvar w)) (subst (⟦ \ x as _ ⟧ ⨾ ⟦ \ y as _ ⟧) (tvar w)).
Proof.
  intros. names. names.
  lazymatch goal with |- P (tvar (rn_var _ v)) (tvar (rn_var _ w)) (tvar (rn_var _ (rn_var _ w))) => idtac end.
  shows (P (tvar (rn_var ⟦ · | r ⟧ v)) (tvar (rn_var ⟦ x \ y ⟧ w)) (tvar (rn_var ⟦ \ y as _ ⟧ (rn_var ⟦ \ x as _ ⟧ w)))).
  change (P (tvar (rn_var ⟦ · | r ⟧ v)) (tvar (rn_var ⟦ x \ y ⟧ w)) (tvar (rn_var ⟦ \ y as _ ⟧ (rn_var ⟦ \ x as _ ⟧ w)))).
Abort.

(** A substitution with terms is left. *)
Goal forall N x (u : tm N) (v : var N) (P : tm N -> Prop), P (subst ⟦ x := u ⟧ (tvar v)).
Proof. intros. names. lazymatch goal with |- P (subst _ (tvar v)) => idtac end. Abort.

Goal forall N (σ : sub N N) (v : var N) (P : tm N -> Prop), P (subst σ (tvar v)).
Proof. intros. names. lazymatch goal with |- P (subst σ (tvar v)) => idtac end. Abort.

(** The two ways of writing one are equal. *)
Goal forall N x y (v : var N), subst ⟦ x \ y ⟧ (tvar v) = tvar (rn_var ⟦ x \ y ⟧ v).
Proof. intros. names; same_form. Qed.

Goal forall N M x (r : renaming N M) (v : var N), rename (⟦ \ x as _ ⟧ ⨾ r) (tvar v) = tvar (rn_var r (rn_var ⟦ \ x as _ ⟧ v)).
Proof. intros. names; same_form. Qed.

(** A constructor for variables then applies (as [ne_var] in [NbE.v]). *)
Goal forall N M (r : renaming N M) (v : var N) (P : tm M -> Prop), (forall w, P (tvar w)) -> P (rename r (tvar v)).
Proof. intros N M r v P H. names. apply H. Qed.

(** Under a substitution: a chain. *)
Goal forall N M x (v : var N) (σ : sub N M), subst σ (tvar (rn_var ⟦ \ x as _ ⟧ v)) = subst (⟦ \ x as _ ⟧ ⨾ σ) (tvar v).
Proof. intros. names; same_form. Qed.

(** Evaluated when the substitution decides it. *)
Goal forall N x (v : var N) (u : tm N), subst ⟦ x := u ⟧ (tvar (rn_var ⟦ \ x as _ ⟧ v)) = tvar v.
Proof. intros. names; same_form. Qed.

Goal forall N (v : var N) (u : tm N), subst ⟦ · := u ⟧ (tvar (rn_var ⟦ \ · as _ ⟧ v)) = tvar v.
Proof. intros. names; same_form. Qed.

Goal forall N x y (v : var N), rename ⟦ x as (fvar y 0) ⟧ (tvar (rn_var ⟦ \ x as _ ⟧ v)) = tvar v.
Proof. intros. names; same_form. Qed.

Goal forall N x y (v : var N), subst ⟦ x \ y ⟧ (tvar (rn_var ⟦ \ x as _ ⟧ v)) = tvar (rn_var ⟦ \ y as _ ⟧ v).
Proof. intros. names; same_form. Qed.

(** Several functions: several substitutions. *)
Goal forall N x y (v : var N),
  tvar (rn_var ⟦ \ x as _ ⟧ (rn_var ⟦ \ y as _ ⟧ v)) = subst ⟦ \ x as _ ⟧ (subst ⟦ \ y as _ ⟧ (tvar v)).
Proof. intros. names; same_form. Qed.

Goal forall N M P (r : renaming N M) (s : renaming M P) (v : var N), tvar (rn_var s (rn_var r v)) = rename (r ⨾ s) (tvar v).
Proof. intros. names; same_form. Qed.

(** Inside a term, under a binder. *)
Goal forall N (v : var N) (u : tm N),
  subst ⟦ · := u ⟧ (tlam (tapp (tvar (rn_var ⟦ \ · as _ ⟧ (rn_var ⟦ \ · as _ ⟧ v))) (tvar bvar0))) = tlam (tapp (subst ⟦ \ · as _ ⟧ (tvar v)) (tvar bvar0)).
Proof. intros. cbn; names; same_form. Qed.

(** In a hypothesis, and one applied. *)
Goal forall (σ : sub 0 0) x (v : var 0) (P : tm 0 -> Prop),
  P (subst σ (tvar (rn_var ⟦ \ x as _ ⟧ v))) -> P (subst σ (subst ⟦ \ x as _ ⟧ (tvar v))).
Proof. intros σ x v P H. names in H. names. exact H. Qed.

Goal forall (σ : sub 0 0) x (P : tm 0 -> Prop),
  (forall v, P (subst σ (subst ⟦ \ x as _ ⟧ (tvar v)))) -> forall v, P (subst σ (tvar (rn_var ⟦ \ x as _ ⟧ v))).
Proof. intros σ x P H v. names in H. names. apply H. Qed.

(** A function on variables that is not the sort's variable constructor
    is left as it is. *)
Goal forall N x (v : var N) (f : forall K, var K -> tm K), f N (rn_var ⟦ \ x as _ ⟧ v) = f N (rn_var ⟦ \ x as _ ⟧ v).
Proof.
  intros. names.
  shows (f N (rn_var ⟦ \ x as _ ⟧ v) = f N (rn_var ⟦ \ x as _ ⟧ v)). reflexivity.
Qed.
End L.

Module F.
Import SystemF.

(** Two sorts: a term variable and a type variable. *)
Goal forall N K x (v : var K), (tmvar (rn_var ⟦ \ x as _ ⟧ v) : tm N K) = subst ⟦ \ x as _ ⟧ (tmvar v).
Proof. intros. names; same_form. Qed.

Goal forall N x (v : var N), tyvar (rn_var ⟦ \ x as _ ⟧ v) = subst ⟦ \ x as _ ⟧ (tyvar v).
Proof. intros. names; same_form. Qed.

Goal forall N K x (v : var K) (w : var N),
  (tapp (tmvar (rn_var ⟦ \ · as _ ⟧ v)) (tyvar (rn_var ⟦ \ x as _ ⟧ w)) : tm N (S K)) =
  tapp (subst ⟦ \ · as _ ⟧ (tmvar v)) (subst ⟦ \ x as _ ⟧ (tyvar w)).
Proof. intros. names; same_form. Qed.
(** Shown as the variables. *)
Goal forall N K x M (r : renaming N M) (v : var K) (w : var N) (P : tm N K -> ty M -> Prop),
  P (subst ⟦ \ x as _ ⟧ (tmvar v)) (rename r (tyvar w)).
Proof. intros. names. shows (P (tmvar (rn_var ⟦ \ x as _ ⟧ v)) (tyvar (rn_var r w))). Abort.

(** With no other substitution in the goal, and a type substitution on
    a term reaching one. *)
Goal forall N K x (v : var K) (P : tm N K -> Prop), P (subst ⟦ \ x as _ ⟧ (tmvar v)) -> P (tmvar (rn_var ⟦ \ x as _ ⟧ v)).
Proof. intros N K x v P H. names in H. exact H. Qed.

Goal forall N K x (v : var N) (t : tm N K) (A : ty N),
  tsubst ⟦ x := A ⟧ (tapp t (tyvar (rn_var ⟦ \ x as _ ⟧ v))) = tapp (tsubst ⟦ x := A ⟧ t) (tyvar v).
Proof. intros. cbn; names; same_form. Qed.
End F.

(** ** A variable looked up through renamings, written out

    [rn_var r w] with [w] written out is [w] looked up through [r], as
    [apply_var r w] is ([Names.names_rn]): the variable the normal form
    of [r] sends [w] to, or, when the look-up reaches an atom or a label
    it cannot decide, [rn_var] of the rest of the normal form on what
    the look-up has reached; nested, through the composite.  A second
    [names] leaves what the first shows. *)
Module R.
Import Lambda.

(** A weakening, on a literal label and on a label variable. *)
Goal forall (P : var 0 -> Prop), P (rn_var ⟦ \ "x" as _ ⟧ (fvar "x" 0)).
Proof. intros. names. shows (P (fvar "x" 1)). names. shows (P (fvar "x" 1)). Abort.

Goal forall (P : var 0 -> Prop), P (rn_var ⟦ \ "x" as _ ⟧ (fvar "y" 2)).
Proof. intros. names. shows (P (fvar "y" 2)). Abort.

Goal forall x (P : var 0 -> Prop), P (rn_var ⟦ \ x as _ ⟧ (fvar x 0)).
Proof. intros. names. shows (P (fvar x 1)). names. shows (P (fvar x 1)). Abort.

Goal forall x i (P : var 0 -> Prop), P (rn_var ⟦ \ x as _ ⟧ (fvar x i)).
Proof. intros. names. shows (P (fvar x (S i))). Abort.

Goal forall (P : var 2 -> Prop), P (rn_var ⟦ \ · as _ ⟧ bvar0).
Proof. intros. names. shows (P (bvar (M := 2) 1 stt)). Abort.

(** Labels decided by the facts; undecided, left as written. *)
Goal forall x y (P : var 0 -> Prop), label_lt x y -> P (rn_var ⟦ \ y as _ ⟧ (fvar x 0)).
Proof. intros. names. shows (P (fvar x 0)). Abort.

Goal forall x y (P : var 0 -> Prop), P (rn_var ⟦ \ y as _ ⟧ (fvar x 0)).
Proof. intros. names. shows (P (rn_var ⟦ \ y as _ ⟧ (fvar x 0))). Abort.

Goal forall x y z (P : var 0 -> Prop), P (rn_var ⟦ \ y as _ ⟧ (rn_var ⟦ \ x as _ ⟧ (fvar z 0))).
Proof.
  intros. names. shows (P (rn_var ⟦ \ y as _ ⟧ (rn_var ⟦ \ x as _ ⟧ (fvar z 0)))).
  names. shows (P (rn_var ⟦ \ y as _ ⟧ (rn_var ⟦ \ x as _ ⟧ (fvar z 0)))).
Abort.

(** Composites, nested or written with [⨾]. *)
Goal forall (P : var 0 -> Prop), P (rn_var ⟦ \ "a" as _ ⟧ (rn_var ⟦ \ "b" as _ ⟧ (fvar "a" 0))).
Proof. intros. names. shows (P (fvar "a" 1)). Abort.

Goal forall (P : var 1 -> Prop), P (rn_var (⟦ \ "x" as _ ⟧ ⨾ ⟦ \ · as _ ⟧ ⨾ ⟦ "x" \ "y" ⟧) (fvar "x" 0)).
Proof. intros. names. shows (P (fvar "x" 0)). Abort.

Goal forall x (P : var 1 -> Prop), P (rn_var (⟦ \ x as _ ⟧ ⨾ ⟦ \ · as _ ⟧ ⨾ ⟦ x \ "y" ⟧) (fvar x 0)).
Proof.
  intros. names. shows (P (rn_var ⟦ \ "y" as _ ⟧ (fvar x 0))).
  names. shows (P (rn_var ⟦ \ "y" as _ ⟧ (fvar x 0))).
Abort.

Goal forall x y z (P : var 0 -> Prop), P (rn_var (⟦ \ x as _ ⟧ ⨾ ⟦ \ y as _ ⟧) (fvar z 0)).
Proof.
  intros. names. shows (P (rn_var ⟦ \ y as _ ⟧ (rn_var ⟦ \ x as _ ⟧ (fvar z 0)))).
  names. shows (P (rn_var ⟦ \ y as _ ⟧ (rn_var ⟦ \ x as _ ⟧ (fvar z 0)))).
Abort.

(** An atom composed with a form: the look-up stops at the atom. *)
Goal forall (r : renaming 0 0) (P : var 0 -> Prop), P (rn_var (⟦ \ "x" as _ ⟧ ⨾ r) (fvar "y" 0)).
Proof. intros. names. shows (P (rn_var r (fvar "y" 0))). names. shows (P (rn_var r (fvar "y" 0))). Abort.

Goal forall (r : renaming 0 0) (P : var 0 -> Prop), P (rn_var r (rn_var ⟦ \ "x" as _ ⟧ (fvar "x" 0))).
Proof. intros. names. shows (P (rn_var r (fvar "x" 1))). Abort.

Goal forall (r : renaming 0 0) (P : var 0 -> Prop), P (rn_var ⟦ \ "x" as _ ⟧ (rn_var r (fvar "x" 0))).
Proof.
  intros. names. shows (P (rn_var ⟦ \ "x" as _ ⟧ (rn_var r (fvar "x" 0)))).
  names. shows (P (rn_var ⟦ \ "x" as _ ⟧ (rn_var r (fvar "x" 0)))).
Abort.

Goal forall (r : renaming 0 0), rn_var (r ⨾ ⟦ \ "x" as _ ⟧ ⨾ ⟦ "x" \ "z" ⟧) (fvar "y" 0) = rn_var ⟦ \ "z" as _ ⟧ (rn_var r (fvar "y" 0)).
Proof. intros. names; same_form. Qed.

(** As an equation, and under a sort's variable constructor. *)
Goal forall x, rn_var ⟦ \ x as _ ⟧ (rn_var ⟦ \ x as _ ⟧ (fvar (M := 0) x 0)) = fvar x 2.
Proof. intros. names; same_form. Qed.

Goal forall x (u : tm 0), subst ⟦ x := u ⟧ (tvar (rn_var ⟦ \ x as _ ⟧ (fvar x 0))) = tvar (fvar x 0).
Proof. intros. names; same_form. Qed.

(** A form's entry onto such a variable: the entry looking the variable
    up, read with the form. *)
Goal (⟦ "y" as (rn_var ⟦ \ "x" as _ ⟧ (fvar "x" 0)) ⟧ : renaming 0 0) = ⟦ "y" as (fvar "x" 1) ⟧.
Proof. names; same_form. Qed.

Goal forall x, (⟦ "y" as (rn_var ⟦ \ x as _ ⟧ (rn_var ⟦ \ x as _ ⟧ (fvar x 0))) ⟧ : renaming 0 0) = ⟦ "y" as (fvar x 2) ⟧.
Proof. intros. names; same_form. Qed.

Goal (⟦ · as (rn_var ⟦ \ "x" as _ ⟧ (fvar "x" 0)) ⟧ : renaming 1 0) = ⟦ · as (fvar "x" 1) ⟧.
Proof. names; same_form. Qed.

Goal (⟦ "y" as (rn_var ⟦ \ "x" as _ ⟧ (fvar "x" 0)) ⟧ : sub 0 0) = ⟦ "y" as (fvar "x" 1) ⟧.
Proof. names; same_form. Qed.

Goal forall x, ⟦ "y" as (rn_var ⟦ \ x as _ ⟧ (fvar x 0)) ⟧ ⨾ (⟦ \ "y" as _ ⟧ : renaming 0 0) = ⟦ "y" as (fvar x 1) ⟧ ⨾ ⟦ \ "y" as _ ⟧.
Proof. intros. names; same_form. Qed.

(** Through an atom, the entry is a look-up through it, and the form is
    normalised around it. *)
Goal forall (r : renaming 0 0), ⟦ "y" as (rn_var r (fvar "x" 0)) ⟧ = ⟦ "y" as (@fvar 0 "x" 0)⟨| r ⟩ ⟧.
Proof. intros. names; same_form. Qed.

Goal forall (r : renaming 0 0), (⟦ "y" as (rn_var r (fvar "x" 0)) ⟧ : sub 0 0) = ⟦ "y" as (@fvar 0 "x" 0)⟨| to_adj r ⟩ ⟧.
Proof. intros. names; same_form. Qed.

Goal forall (r : renaming 0 0), ⟦ \ "y" as _ ⟧ ⨾ ⟦ "y" as (rn_var r (fvar "x" 0)) ⟧ = (identity : renaming 0 0).
Proof. intros. names; same_form. Qed.

(** [apply_var] at such a variable. *)
Goal forall (u : tm 0), apply_var ⟦ "x" := u ⟧ (rn_var ⟦ \ "y" as _ ⟧ (fvar "x" 0)) = Bind u identity.
Proof. intros. names; same_form. Qed.

Goal forall x (u : tm 0), apply_var ⟦ x := u ⟧ (rn_var ⟦ \ x as _ ⟧ (fvar x 0)) = Rename (fvar x 0).
Proof. intros. names; same_form. Qed.

Goal forall x, apply_var (⟦ \ x as _ ⟧ : renaming 0 0) (rn_var ⟦ \ x as _ ⟧ (fvar x 0)) = Rename (fvar x 2).
Proof. intros. names; same_form. Qed.
End R.

(** ** Look-ups through an atom with a definition

    An atom [names] records a definition for, such as [to_adj] of a
    renaming written with forms (a map [pmap h a], read by [reify_pmap])
    or a [share], is looked up through as through its definition
    ([HShow.hlook_showD]), as the normaliser of the whole adjustment
    already did: a variable through it, a term reached through it, and
    [rn_var] through it ([Names.names_rn]). *)
Module RD.
Import Lambda.

(** The weakening's [to_adj], undone by the substitution after it. *)
Goal forall (r : renaming 0 0) (u : tm 0) (P : tm 0 -> Prop),
  P (subst ⟦ "x" := u ⟧ (rename ⟦ \ "x" as _ ⟧ (rename r (tvar (fvar "y" 0))))).
Proof.
  intros. names. shows (P (tvar (rn_var r (fvar "y" 0)))).
  names. shows (P (tvar (rn_var r (fvar "y" 0)))).
Abort.

Goal forall (r : renaming 0 0) (u : tm 0) (P : tm 0 -> Prop),
  P (subst ⟦ "x" := u ⟧ (tvar (rn_var (r ⨾ ⟦ \ "x" as _ ⟧) (fvar "y" 0)))).
Proof.
  intros. names. shows (P (tvar (rn_var r (fvar "y" 0)))).
  names. shows (P (tvar (rn_var r (fvar "y" 0)))).
Abort.

Goal forall (r : renaming 0 0) (u : tm 0),
  subst ⟦ "x" := u ⟧ (rename ⟦ \ "x" as _ ⟧ (rename r (tvar (fvar "y" 0)))) = rename r (tvar (fvar "y" 0)).
Proof. intros. names; same_form. Qed.

Goal forall (r : renaming 0 0) (u : tm 0),
  subst ⟦ "x" := u ⟧ (tvar (rn_var (r ⨾ ⟦ \ "x" as _ ⟧) (fvar "y" 0))) = rename r (tvar (fvar "y" 0)).
Proof. intros. names; same_form. Qed.

(** Label variables, an opaque variable. *)
Goal forall x y N (r : renaming N N) (u : tm N) (P : tm N -> Prop),
  P (subst ⟦ x := u ⟧ (rename ⟦ \ x as _ ⟧ (rename r (tvar (fvar y 0))))).
Proof.
  intros. names. shows (P (tvar (rn_var r (fvar y 0)))).
  names. shows (P (tvar (rn_var r (fvar y 0)))).
Abort.

Goal forall x N (r : renaming N N) (u : tm N) (v : var N),
  subst ⟦ x := u ⟧ (tvar (rn_var (r ⨾ ⟦ \ x as _ ⟧) v)) = tvar (rn_var r v).
Proof. intros. names; same_form. Qed.

(** Bound variables. *)
Goal forall N (r : renaming (S N) (S N)) (u : tm (S N)),
  subst ⟦ · := u ⟧ (rename ⟦ \ · as _ ⟧ (rename r (tvar bvar0))) = rename r (tvar bvar0).
Proof. intros. names; same_form. Qed.

Goal forall N (r : renaming N N) (u : tm N) (v : var N), subst ⟦ · := u ⟧ (tvar (rn_var (r ⨾ ⟦ \ · as _ ⟧) v)) = tvar (rn_var r v).
Proof. intros. names; same_form. Qed.

(** A term reached through the definition, and [apply_var]. *)
Goal forall (u : tm 0) (P : tm 0 -> Prop), P (subst (to_adj ⟦ "y" \ "x" ⟧ ⨾ ⟦ "x" := u ⟧) (tvar (fvar "y" 0))).
Proof. intros. names. shows (P u). Abort.

Goal forall (u : tm 0), apply_var (to_adj (⟦ \ "x" as _ ⟧ : renaming 0 0) ⨾ ⟦ "x" := u ⟧) (fvar "x" 0) = Rename (fvar "x" 0).
Proof. intros. names; same_form. Qed.

(** [rn_var] through a [share]: through its definition each time. *)
Goal forall (r : renaming 0 0) (P : var 0 -> Prop),
  P (rn_var (Indexed.share (⟦ \ "x" as _ ⟧ : renaming 0 0) (fun s => s ⨾ r ⨾ s)) (fvar "x" 0)).
Proof.
  intros. names. shows (P (rn_var ⟦ \ "x" as _ ⟧ (rn_var r (fvar "x" 1)))).
  names. shows (P (rn_var ⟦ \ "x" as _ ⟧ (rn_var r (fvar "x" 1)))).
Abort.
End RD.

(** ** A variable computed from an opaque one, as an entry's term

    [K (rn_var r v)], [K] a sort's variable constructor and [v] not
    written out, as an adjustment's entry ([⟦ y := tvar (rn_var r v) ⟧]),
    is read as outside one: as [rename r (K v)], by the same lemma
    ([RenamingBase.tv_rn_var]), a term with a payload that composes with
    what follows; and a payload left on such a variable, shown
    materialised, is shown as the variable ([SingleNames.var_show]). *)
Module RE.
Import Lambda.

(** The entry commutes with the weakening, as the term [tvar v]
    weakened. *)
Goal forall N (v : var N) (t : tm N),
  subst ⟦ "y" := (tvar (rn_var ⟦ \ "x" as _ ⟧ v)) ⟧ (rename ⟦ \ "x" as _ ⟧ t) = rename ⟦ \ "x" as _ ⟧ (subst ⟦ "y" := (tvar v) ⟧ t).
Proof. intros. names; same_form. Qed.

Goal forall N (v : var N) (t : tm N),
  subst (⟦ \ "x" as _ ⟧ ⨾ ⟦ "y" := (tvar (rn_var ⟦ \ "x" as _ ⟧ v)) ⟧) t = subst (⟦ "y" := (tvar v) ⟧ ⨾ ⟦ \ "x" as _ ⟧) t.
Proof. intros. names; same_form. Qed.

(** Shown so from either side, and read again, shown the same. *)
Goal forall N (v : var N) (t : tm N) (P : tm N -> Prop),
  P (subst ⟦ "y" := (tvar (rn_var ⟦ \ "x" as _ ⟧ v)) ⟧ (rename ⟦ \ "x" as _ ⟧ t)).
Proof.
  intros. names. shows (P (subst ⟦ "y" := (tvar (rn_var ⟦ \ "x" as _ ⟧ v)) | ⟦ \ "x" as _ ⟧ ⟧ t)).
  names. shows (P (subst ⟦ "y" := (tvar (rn_var ⟦ \ "x" as _ ⟧ v)) | ⟦ \ "x" as _ ⟧ ⟧ t)).
Abort.

Goal forall N (v : var N) (t : tm N) (P : tm N -> Prop), P (rename ⟦ \ "x" as _ ⟧ (subst ⟦ "y" := (tvar v) ⟧ t)).
Proof. intros. names. shows (P (subst ⟦ "y" := (tvar (rn_var ⟦ \ "x" as _ ⟧ v)) | ⟦ \ "x" as _ ⟧ ⟧ t)). Abort.

(** The entry written materialised: shown as the variable too. *)
Goal forall N (v : var N) (t : tm N) (P : tm N -> Prop), P (subst ⟦ "y" := (subst ⟦ \ "x" as _ ⟧ (tvar v)) ⟧ t).
Proof.
  intros. names. shows (P (subst ⟦ "y" := (tvar (rn_var ⟦ \ "x" as _ ⟧ v)) ⟧ t)).
  names. shows (P (subst ⟦ "y" := (tvar (rn_var ⟦ \ "x" as _ ⟧ v)) ⟧ t)).
Abort.

(** Label variables: with the labels' order known, and not. *)
Goal forall x y N (v : var N) (t : tm N), label_lt x y ->
  subst ⟦ y := (tvar (rn_var ⟦ \ x as _ ⟧ v)) ⟧ (rename ⟦ \ x as _ ⟧ t) = rename ⟦ \ x as _ ⟧ (subst ⟦ y := (tvar v) ⟧ t).
Proof. intros. names; same_form. Qed.

Goal forall x y N (v : var N) (t : tm N) (P : tm N -> Prop),
  P (subst ⟦ y := (tvar (rn_var ⟦ \ x as _ ⟧ v)) ⟧ (rename ⟦ \ x as _ ⟧ t)).
Proof.
  intros. names. shows (P (subst (⟦ \ x as _ ⟧ ⨾ ⟦ y := (tvar (rn_var ⟦ \ x as _ ⟧ v)) ⟧) t)).
  names. shows (P (subst (⟦ \ x as _ ⟧ ⨾ ⟦ y := (tvar (rn_var ⟦ \ x as _ ⟧ v)) ⟧) t)).
Abort.

(** Bound variables. *)
Goal forall N (v : var N) (t : tm (S N)),
  subst ⟦ · := (tvar (rn_var ⟦ \ · as _ ⟧ v)) ⟧ (rename ⟦ · | ⟦ \ · as _ ⟧ ⟧ t) = rename ⟦ \ · as _ ⟧ (subst ⟦ · := (tvar v) ⟧ t).
Proof. intros. names; same_form. Qed.

Goal forall N (v : var N) (t : tm (S N)) (P : tm (S N) -> Prop),
  P (subst ⟦ · := (tvar (rn_var ⟦ \ · as _ ⟧ v)) ⟧ (rename ⟦ · | ⟦ \ · as _ ⟧ ⟧ t)).
Proof.
  intros. names. shows (P (subst (⟦ · := (tvar v) ⟧ ⨾ ⟦ \ · as _ ⟧) t)).
  names. shows (P (subst (⟦ · := (tvar v) ⟧ ⨾ ⟦ \ · as _ ⟧) t)).
Abort.

(** Composed with a substitution after it, which undoes the weakening. *)
Goal forall N (v : var N) (u t : tm N),
  subst ⟦ "x" := u ⟧ (subst ⟦ "y" := (tvar (rn_var ⟦ \ "x" as _ ⟧ v)) ⟧ t) = subst ⟦ "y" := (tvar v); "x" := u ⟧ t.
Proof. intros. names; same_form. Qed.

(** On a variable written out: the entry's term. *)
Goal forall N (v : var N), subst ⟦ "y" := (tvar (rn_var ⟦ \ "x" as _ ⟧ v)) ⟧ (tvar (fvar "y" 0)) = tvar (rn_var ⟦ \ "x" as _ ⟧ v).
Proof. intros. names; same_form. Qed.

Goal forall N (v : var N) (P : tm N -> Prop),
  P (subst ⟦ "x" := (tvar (fvar "z" 0)) ⟧ (subst ⟦ "y" := (tvar (rn_var ⟦ \ "x" as _ ⟧ v)) ⟧ (tvar (fvar "y" 0)))).
Proof. intros. names. shows (P (tvar v)). Abort.

(** Renaming atoms: nested, left as written; [rename r (tvar v)] as an
    entry shown as the variable. *)
Goal forall N (r s : renaming N N) (v : var N) (t : tm N) (P : tm N -> Prop),
  P (subst ⟦ "y" := (tvar (rn_var s (rn_var r v))) ⟧ t).
Proof.
  intros. names. shows (P (subst ⟦ "y" := (tvar (rn_var s (rn_var r v))) ⟧ t)).
  names. shows (P (subst ⟦ "y" := (tvar (rn_var s (rn_var r v))) ⟧ t)).
Abort.

Goal forall N (r s : renaming N N) (v : var N) (t : tm N),
  subst ⟦ "y" := (tvar (rn_var s (rn_var r v))) ⟧ t = subst ⟦ "y" := (rename (r ⨾ s) (tvar v)) ⟧ t.
Proof. intros. names; same_form. Qed.

Goal forall N (r : renaming N N) (v : var N) (t : tm N) (P : tm N -> Prop), P (subst ⟦ "y" := (rename r (tvar v)) ⟧ t).
Proof. intros. names. shows (P (subst ⟦ "y" := (tvar (rn_var r v)) ⟧ t)). Abort.

(** Over a tail. *)
Goal forall N (v : var N) (σ : sub N N) (t : tm N) (P : tm N -> Prop),
  P (subst ⟦ "y" := (tvar (rn_var ⟦ \ "x" as _ ⟧ v)) | σ ⟧ t).
Proof.
  intros. names. shows (P (subst ⟦ "y" := (tvar (rn_var ⟦ \ "x" as _ ⟧ v)) | σ ⟧ t)).
  names. shows (P (subst ⟦ "y" := (tvar (rn_var ⟦ \ "x" as _ ⟧ v)) | σ ⟧ t)).
Abort.

(** A written variable through an atom is a variable: the form is a
    renaming's, shown as one, as [⟦ y := rename r (tvar w) ⟧] is. *)
Goal forall N (r : renaming N N) (t : tm N) (P : tm N -> Prop),
  P (subst ⟦ "y" := (tvar (rn_var (⟦ \ "x" as _ ⟧ ⨾ r) (fvar "x" 0))) ⟧ t).
Proof.
  intros. names. shows (P (rename ⟦ "y" as (fvar "x" 1)⟨| r ⟩ ⟧ t)).
  names. shows (P (rename ⟦ "y" as (fvar "x" 1)⟨| r ⟩ ⟧ t)).
Abort.
End RE.

Module RF.
Import SystemF.

(** Two sorts: a type variable as a type substitution's entry, on a
    term and on a type; a term variable as a term substitution's. *)
Goal forall N K (v : var N) (t : tm N K),
  tsubst ⟦ "y" := (tyvar (rn_var ⟦ \ "x" as _ ⟧ v)) ⟧ (tsubst ⟦ \ "x" as _ ⟧ t) = tsubst ⟦ \ "x" as _ ⟧ (tsubst ⟦ "y" := (tyvar v) ⟧ t).
Proof. intros. names; same_form. Qed.

Goal forall N (v : var N) (A : ty N),
  subst ⟦ "y" := (tyvar (rn_var ⟦ \ "x" as _ ⟧ v)) ⟧ (subst ⟦ \ "x" as _ ⟧ A) = subst ⟦ \ "x" as _ ⟧ (subst ⟦ "y" := (tyvar v) ⟧ A).
Proof. intros. names; same_form. Qed.

Goal forall N K (v : var K) (t : tm N K),
  subst ⟦ "y" := (tmvar (rn_var ⟦ \ "x" as _ ⟧ v)) ⟧ (subst ⟦ \ "x" as _ ⟧ t) = subst ⟦ \ "x" as _ ⟧ (subst ⟦ "y" := (tmvar v) ⟧ t).
Proof. intros. names; same_form. Qed.

Goal forall N K (v : var N) (t : tm N K) (P : tm N K -> Prop),
  P (tsubst ⟦ "y" := (tyvar (rn_var ⟦ \ "x" as _ ⟧ v)) ⟧ (tsubst ⟦ \ "x" as _ ⟧ t)).
Proof.
  intros. names. shows (P (tsubst ⟦ "y" := (tyvar (rn_var ⟦ \ "x" as _ ⟧ v)) | ⟦ \ "x" as _ ⟧ ⟧ t)).
  names. shows (P (tsubst ⟦ "y" := (tyvar (rn_var ⟦ \ "x" as _ ⟧ v)) | ⟦ \ "x" as _ ⟧ ⟧ t)).
Abort.
End RF.
