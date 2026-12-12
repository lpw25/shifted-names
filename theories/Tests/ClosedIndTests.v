(** * Induction on closed terms, derived ([closed_ind])

    Principles for closed terms whose binders are opened with every
    name: one sort, several (a family with type and term variables, or
    region, type and term variables), two variables bound at once, a
    family no sort's own, cases in any order, scopes other than [0]. *)
From Stdlib Require Import String.
From ShiftedNames.Core Require Import Label Var Adjustment Indexed Syntax Names Single SingleSubst SingleNames NamesTac
  Renaming ClosedInd.
From ShiftedNames.Examples Require Lambda SystemF Graded Regions CBPV.

Module L.
Import Lambda.


Lemma tm_cind (P : tm 0 -> Prop) :
  (forall v, P (tvar v)) -> (forall n, P (tconst n)) -> (forall t u, P t -> P u -> P (tapp t u)) ->
  (forall b, (forall x, P (subst ⟦ · \ x ⟧ b)) -> P (tlam b)) -> forall t, P t.
Proof. closed_ind. Qed.

(** The cases in another order, a premise first. *)
Lemma tm_cind' (P : tm 0 -> Prop) :
  (forall b, (forall x, P (subst ⟦ · \ x ⟧ b)) -> P (tlam b)) ->
  (forall t u, P u -> P t -> P (tapp t u)) -> (forall n, P (tconst n)) -> (forall v, P (tvar v)) ->
  forall t, P t.
Proof. closed_ind. Qed.

(** Terms with one variable free. *)
Lemma tm_cind1 (P : tm 1 -> Prop) :
  (forall v, P (tvar v)) -> (forall n, P (tconst n)) -> (forall t u, P t -> P u -> P (tapp t u)) ->
  (forall b, (forall x, P (subst ⟦ · \ x ⟧ b)) -> P (tlam b)) -> forall t, P t.
Proof. closed_ind. Qed.

(** The principle used: every closed term has a size. *)
Fixpoint size {N} (t : tm N) : nat :=
  match t with tvar _ | tconst _ => 1 | tapp t u => S (size t + size u) | tlam b => S (size b) end.

Goal forall t : tm 0, 0 < size t.
Proof. induction t using tm_cind; cbn; auto with arith. Qed.

End L.

Module F.
Import SystemF.

Lemma ty_cind (P : ty 0 -> Prop) :
  (forall v, P (tyvar v)) -> (forall A B, P A -> P B -> P (tyarr A B)) ->
  (forall B, (forall x, P (subst ⟦ · \ x ⟧ B)) -> P (tyall B)) -> forall A, P A.
Proof. closed_ind. Qed.

(** Terms bind types and terms. *)
Lemma tm_cind (P : tm 0 0 -> Prop) :
  (forall v, P (tmvar v)) ->
  (forall A b, (forall x, P (subst ⟦ · \ x ⟧ b)) -> P (lam A b)) ->
  (forall t u, P t -> P u -> P (app t u)) ->
  (forall b, (forall x, P (tsubst ⟦ · \ x ⟧ b)) -> P (tlam b)) ->
  (forall t A, P t -> P (tapp t A)) -> forall t, P t.
Proof. closed_ind. Qed.

End F.

Module G.
Import Graded.

(** A pair's eliminator binds two variables, opened with one name. *)

Lemma tm_cind (P : tm 0 -> Prop) :
  (forall v, P (tvar v)) -> P tunit -> (forall e b, P e -> P b -> P (tletunit e b)) ->
  (forall e1 e2, P e1 -> P e2 -> P (tpair e1 e2)) ->
  (forall e b, P e -> (forall x, P (subst ⟦ ·; · \ x; x ⟧ b)) -> P (tletpair e b)) ->
  (forall b, (forall x, P (subst ⟦ · \ x ⟧ b)) -> P (tlam b)) ->
  (forall f e, P f -> P e -> P (tapp f e)) -> (forall e, P e -> P (tbox e)) ->
  (forall e b, P e -> (forall x, P (subst ⟦ · \ x ⟧ b)) -> P (tletbox e b)) ->
  (forall e1 e2, P e1 -> P e2 -> P (twith e1 e2)) -> (forall e, P e -> P (tfst e)) ->
  (forall e, P e -> P (tsnd e)) -> (forall e, P e -> P (tinl e)) -> (forall e, P e -> P (tinr e)) ->
  (forall e b1 b2, P e -> (forall x, P (subst ⟦ · \ x ⟧ b1)) -> (forall x, P (subst ⟦ · \ x ⟧ b2)) ->
     P (tcase e b1 b2)) ->
  forall t, P t.
Proof. closed_ind. Qed.

(** Two names. *)
Lemma tm_cind2 (P : tm 0 -> Prop) :
  (forall v, P (tvar v)) -> P tunit -> (forall e b, P e -> P b -> P (tletunit e b)) ->
  (forall e1 e2, P e1 -> P e2 -> P (tpair e1 e2)) ->
  (forall e b, P e -> (forall x y, P (subst ⟦ ·; · \ x; y ⟧ b)) -> P (tletpair e b)) ->
  (forall b, (forall x, P (subst ⟦ · \ x ⟧ b)) -> P (tlam b)) ->
  (forall f e, P f -> P e -> P (tapp f e)) -> (forall e, P e -> P (tbox e)) ->
  (forall e b, P e -> (forall x, P (subst ⟦ · \ x ⟧ b)) -> P (tletbox e b)) ->
  (forall e1 e2, P e1 -> P e2 -> P (twith e1 e2)) -> (forall e, P e -> P (tfst e)) ->
  (forall e, P e -> P (tsnd e)) -> (forall e, P e -> P (tinl e)) -> (forall e, P e -> P (tinr e)) ->
  (forall e b1 b2, P e -> (forall x, P (subst ⟦ · \ x ⟧ b1)) -> (forall x, P (subst ⟦ · \ x ⟧ b2)) ->
     P (tcase e b1 b2)) ->
  forall t, P t.
Proof. closed_ind. Qed.

End G.

Module R.
Import Regions.

(** Three sorts: terms bind regions, types and terms. *)
Lemma tm_cind (P : tm 0 0 0 -> Prop) :
  (forall v, P (tmvar v)) ->
  (forall A b, (forall x, P (subst ⟦ · \ x ⟧ b)) -> P (lam A b)) ->
  (forall t u, P t -> P u -> P (app t u)) ->
  (forall b, (forall x, P (tsubst ⟦ · \ x ⟧ b)) -> P (tlam b)) ->
  (forall t A, P t -> P (tapp t A)) ->
  (forall b, (forall x, P (rsubst_tm ⟦ · \ x ⟧ b)) -> P (rlam b)) ->
  (forall t r, P t -> P (rapp t r)) -> forall t, P t.
Proof. closed_ind. Qed.

Lemma ty_cind (P : ty 0 0 -> Prop) :
  (forall v, P (tyvar v)) -> (forall A B, P A -> P B -> P (tyarr A B)) ->
  (forall r A, P A -> P (tyref r A)) ->
  (forall B, (forall x, P (subst ⟦ · \ x ⟧ B)) -> P (tyall B)) ->
  (forall B, (forall x, P (rsubst_ty ⟦ · \ x ⟧ B)) -> P (tyrall B)) -> forall A, P A.
Proof. closed_ind. Qed.

End R.

Module C.
Import CBPV.

(** Computations, no sort's own family (values a part of them, not
    inducted on). *)
Lemma comp_cind (P : comp 0 -> Prop) :
  (forall v, P (cret v)) -> (forall c k, P c -> (forall x, P (subst_on ⟦ · \ x ⟧ k)) -> P (cbind c k)) ->
  (forall c, (forall x, P (subst_on ⟦ · \ x ⟧ c)) -> P (clam c)) -> (forall c v, P c -> P (capp c v)) ->
  (forall v, P (cforce v)) -> (forall v c, (forall x, P (subst_on ⟦ ·; · \ x; x ⟧ c)) -> P (csplit v c)) ->
  forall c, P c.
Proof. closed_ind. Qed.

End C.
