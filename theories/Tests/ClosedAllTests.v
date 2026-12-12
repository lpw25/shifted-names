(** * Every closed term has it ([closed_all])

    Predicates on closed terms whose binders are opened with every
    name, defined inductively by the user, proved of every closed term:
    one sort, several (a family with type and term variables, or region,
    type and term variables), two variables bound at once, a family no
    sort's own, constructors in any order, scopes other than [0], in
    [Prop] and in [Set] (a function defined by recursion on it, as
    [examples/Lambda.v]'s CPS transform is). *)
From Stdlib Require Import String Arith.
From ShiftedNames.Core Require Import Label Var Adjustment Indexed Syntax Names Single SingleSubst SingleNames
  Renaming ClosedAll.
From ShiftedNames.Examples Require Lambda SystemF Graded Regions CBPV.

Module L.
Import Lambda.

Inductive tm_closed : tm 0 -> Prop :=
| c_var v : tm_closed (tvar v)
| c_const n : tm_closed (tconst n)
| c_app t u : tm_closed t -> tm_closed u -> tm_closed (tapp t u)
| c_lam b : (forall x, tm_closed (subst ⟦ · \ x ⟧ b)) -> tm_closed (tlam b).

Lemma tm_closed_all t : tm_closed t.
Proof. closed_all. Qed.

(** The constructors in another order, a premise first. *)
Inductive tm_closed' : tm 0 -> Prop :=
| c'_lam b : (forall x, tm_closed' (subst ⟦ · \ x ⟧ b)) -> tm_closed' (tlam b)
| c'_app t u : tm_closed' u -> tm_closed' t -> tm_closed' (tapp t u)
| c'_const n : tm_closed' (tconst n)
| c'_var v : tm_closed' (tvar v).

Lemma tm_closed'_all t : tm_closed' t.
Proof. closed_all. Qed.

(** Terms with one variable free. *)
Inductive tm_closed1 : tm 1 -> Prop :=
| c1_var v : tm_closed1 (tvar v)
| c1_const n : tm_closed1 (tconst n)
| c1_app t u : tm_closed1 t -> tm_closed1 u -> tm_closed1 (tapp t u)
| c1_lam b : (forall x, tm_closed1 (subst ⟦ · \ x ⟧ b)) -> tm_closed1 (tlam b).

Lemma tm_closed1_all t : tm_closed1 t.
Proof. closed_all. Qed.

(** Induction on tm_closed terms: every one has a size. *)
Fixpoint size {N} (t : tm N) : nat :=
  match t with tvar _ | tconst _ => 1 | tapp t u => S (size t + size u) | tlam b => S (size b) end.

Goal forall t : tm 0, 0 < size t.
Proof. intros t; induction (tm_closed_all t); cbn; auto with arith. Qed.

(** In [Set], as [examples/Lambda.v]'s [Vclosed]: a function defined
    by recursion on it, here the number of [tapp] nodes, a body counted
    opened with one name, as the CPS transform opens it. *)
Inductive Vclosed : tm 0 -> Set :=
| vc_var v : Vclosed (tvar v)
| vc_const n : Vclosed (tconst n)
| vc_lam b : (forall x, Vclosed (subst ⟦ · \ x ⟧ b)) -> Vclosed (tlam b)
| vc_app f e : Vclosed f -> Vclosed e -> Vclosed (tapp f e).

Lemma Vclosed_all t : Vclosed t.
Proof. closed_all. Qed.

Fixpoint apps' {t} (h : Vclosed t) : nat :=
  match h with
  | vc_var _ | vc_const _ => 0
  | vc_lam _ h => apps' (h "x"%string)
  | vc_app _ _ f e => S (apps' f + apps' e)
  end.

Definition apps t := apps' (Vclosed_all t).

(** [Vclosed_all] does not compute (it transports along equations
    [names] proves), so [apps]'s equations are lemmas: [apps'] does not
    depend on the proof (a body compared at the name it is opened
    with), and each equation is [apps'] at a proof built from the
    parts. *)
Lemma apps'_irr {t} (p : Vclosed t) : forall t' (q : Vclosed t'), t = t' -> apps' p = apps' q.
Proof.
  induction p as [v|n|b h IH|f e pf IHf pe IHe]; intros t' [v'|n'|b' h'|f' e' qf qe] E;
    try discriminate E; cbn; try reflexivity.
  - injection E as <-; apply IH; reflexivity.
  - injection E as <- <-; rewrite (IHf _ qf eq_refl), (IHe _ qe eq_refl); reflexivity.
Qed.

Lemma apps_app t u : apps (tapp t u) = S (apps t + apps u).
Proof. exact (apps'_irr _ _ (vc_app t u (Vclosed_all t) (Vclosed_all u)) eq_refl). Qed.

Lemma apps_lam b : apps (tlam b) = apps (subst ⟦ · \ ("x"%string) ⟧ b).
Proof. exact (apps'_irr _ _ (vc_lam b (fun x => Vclosed_all _)) eq_refl). Qed.

End L.

Module F.
Import SystemF.

Inductive ty_closed : ty 0 -> Prop :=
| tc_var v : ty_closed (tyvar v)
| tc_arr A B : ty_closed A -> ty_closed B -> ty_closed (tyarr A B)
| tc_all B : (forall x, ty_closed (subst ⟦ · \ x ⟧ B)) -> ty_closed (tyall B).

Lemma ty_closed_all A : ty_closed A.
Proof. closed_all. Qed.

(** Terms bind types and terms. *)
Inductive tm_closed : tm 0 0 -> Prop :=
| c_var v : tm_closed (tmvar v)
| c_lam A b : (forall x, tm_closed (subst ⟦ · \ x ⟧ b)) -> tm_closed (lam A b)
| c_app t u : tm_closed t -> tm_closed u -> tm_closed (app t u)
| c_tlam b : (forall x, tm_closed (tsubst ⟦ · \ x ⟧ b)) -> tm_closed (tlam b)
| c_tapp t A : tm_closed t -> tm_closed (tapp t A).

Lemma tm_closed_all t : tm_closed t.
Proof. closed_all. Qed.

End F.

Module G.
Import Graded.

(** A pair's eliminator binds two variables, opened with one name. *)
Inductive tm_closed : tm 0 -> Prop :=
| c_var v : tm_closed (tvar v)
| c_unit : tm_closed tunit
| c_letunit e b : tm_closed e -> tm_closed b -> tm_closed (tletunit e b)
| c_pair e1 e2 : tm_closed e1 -> tm_closed e2 -> tm_closed (tpair e1 e2)
| c_letpair e b : tm_closed e -> (forall x, tm_closed (subst ⟦ ·; · \ x; x ⟧ b)) -> tm_closed (tletpair e b)
| c_lam b : (forall x, tm_closed (subst ⟦ · \ x ⟧ b)) -> tm_closed (tlam b)
| c_app f e : tm_closed f -> tm_closed e -> tm_closed (tapp f e)
| c_box e : tm_closed e -> tm_closed (tbox e)
| c_letbox e b : tm_closed e -> (forall x, tm_closed (subst ⟦ · \ x ⟧ b)) -> tm_closed (tletbox e b)
| c_with e1 e2 : tm_closed e1 -> tm_closed e2 -> tm_closed (twith e1 e2)
| c_fst e : tm_closed e -> tm_closed (tfst e)
| c_snd e : tm_closed e -> tm_closed (tsnd e)
| c_inl e : tm_closed e -> tm_closed (tinl e)
| c_inr e : tm_closed e -> tm_closed (tinr e)
| c_case e b1 b2 : tm_closed e -> (forall x, tm_closed (subst ⟦ · \ x ⟧ b1)) -> (forall x, tm_closed (subst ⟦ · \ x ⟧ b2)) ->
    tm_closed (tcase e b1 b2).

Lemma tm_closed_all t : tm_closed t.
Proof. closed_all. Qed.

(** Two names. *)
Inductive tm_closed2 : tm 0 -> Prop :=
| c2_var v : tm_closed2 (tvar v)
| c2_unit : tm_closed2 tunit
| c2_letunit e b : tm_closed2 e -> tm_closed2 b -> tm_closed2 (tletunit e b)
| c2_pair e1 e2 : tm_closed2 e1 -> tm_closed2 e2 -> tm_closed2 (tpair e1 e2)
| c2_letpair e b : tm_closed2 e -> (forall x y, tm_closed2 (subst ⟦ ·; · \ x; y ⟧ b)) -> tm_closed2 (tletpair e b)
| c2_lam b : (forall x, tm_closed2 (subst ⟦ · \ x ⟧ b)) -> tm_closed2 (tlam b)
| c2_app f e : tm_closed2 f -> tm_closed2 e -> tm_closed2 (tapp f e)
| c2_box e : tm_closed2 e -> tm_closed2 (tbox e)
| c2_letbox e b : tm_closed2 e -> (forall x, tm_closed2 (subst ⟦ · \ x ⟧ b)) -> tm_closed2 (tletbox e b)
| c2_with e1 e2 : tm_closed2 e1 -> tm_closed2 e2 -> tm_closed2 (twith e1 e2)
| c2_fst e : tm_closed2 e -> tm_closed2 (tfst e)
| c2_snd e : tm_closed2 e -> tm_closed2 (tsnd e)
| c2_inl e : tm_closed2 e -> tm_closed2 (tinl e)
| c2_inr e : tm_closed2 e -> tm_closed2 (tinr e)
| c2_case e b1 b2 : tm_closed2 e -> (forall x, tm_closed2 (subst ⟦ · \ x ⟧ b1)) -> (forall x, tm_closed2 (subst ⟦ · \ x ⟧ b2)) ->
    tm_closed2 (tcase e b1 b2).

Lemma tm_closed2_all t : tm_closed2 t.
Proof. closed_all. Qed.

End G.

Module R.
Import Regions.

(** Three sorts: terms bind regions, types and terms. *)
Inductive tm_closed : tm 0 0 0 -> Prop :=
| c_var v : tm_closed (tmvar v)
| c_lam A b : (forall x, tm_closed (subst ⟦ · \ x ⟧ b)) -> tm_closed (lam A b)
| c_app t u : tm_closed t -> tm_closed u -> tm_closed (app t u)
| c_tlam b : (forall x, tm_closed (tsubst ⟦ · \ x ⟧ b)) -> tm_closed (tlam b)
| c_tapp t A : tm_closed t -> tm_closed (tapp t A)
| c_rlam b : (forall x, tm_closed (rsubst_tm ⟦ · \ x ⟧ b)) -> tm_closed (rlam b)
| c_rapp t r : tm_closed t -> tm_closed (rapp t r).

Lemma tm_closed_all t : tm_closed t.
Proof. closed_all. Qed.

Inductive ty_closed : ty 0 0 -> Prop :=
| tc_var v : ty_closed (tyvar v)
| tc_arr A B : ty_closed A -> ty_closed B -> ty_closed (tyarr A B)
| tc_ref r A : ty_closed A -> ty_closed (tyref r A)
| tc_all B : (forall x, ty_closed (subst ⟦ · \ x ⟧ B)) -> ty_closed (tyall B)
| tc_rall B : (forall x, ty_closed (rsubst_ty ⟦ · \ x ⟧ B)) -> ty_closed (tyrall B).

Lemma ty_closed_all A : ty_closed A.
Proof. closed_all. Qed.

End R.

Module C.
Import CBPV.

(** Computations, no sort's own family (values a part of them, not
    inducted on). *)
Inductive comp_closed : comp 0 -> Prop :=
| c_ret v : comp_closed (cret v)
| c_bind c k : comp_closed c -> (forall x, comp_closed (subst_on ⟦ · \ x ⟧ k)) -> comp_closed (cbind c k)
| c_lam c : (forall x, comp_closed (subst_on ⟦ · \ x ⟧ c)) -> comp_closed (clam c)
| c_app c v : comp_closed c -> comp_closed (capp c v)
| c_force v : comp_closed (cforce v)
| c_split v c : (forall x, comp_closed (subst_on ⟦ ·; · \ x; x ⟧ c)) -> comp_closed (csplit v c).

Lemma comp_closed_all c : comp_closed c.
Proof. closed_all. Qed.

End C.
