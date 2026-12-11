(** * Relations between substitutions, pointwise

    For judgements on terms of any scope with no context, such as
    parallel reduction: [srel R σ τ] relates [σ]'s and [τ]'s values at
    every variable.  It goes under a binder when [R] relates each
    variable to itself and is stable along the weakening the binder
    adds ([srel_lift]), and it holds for the instantiations of a binder
    with related terms ([srel_single]).  A variable of scope [S N] is
    the new bound one or an old one weakened ([tv_S_cases]). *)

From Stdlib Require Import String StrictProp.
From ShiftedNames.Core Require Import Label Var Adjustment Laws Scoped Indexed NamesLaws Names SingleNames Context Renaming.

Section SRel.

Context {T : nat -> Type} {tv : forall K, var K -> T K} {Sb : Subst T tv}.

(** A variable of scope [S N]: the new bound one, or an old one weakened
    past it. *)
Lemma tv_S_cases {N} (v : var (S N)) : v = bvar0 \/ exists w : var N, tv (S N) v = subst ⟦ \ · as _ ⟧ (tv N w).
Proof.
  assert (Hw : forall w : var N, subst ⟦ \ · as _ ⟧ (tv N w) = tv (S N) (rn_var rn_weaken_bound w))
    by (intros w; rewrite <- to_adj_weaken_bound, <- rename_def; apply rename_var).
  destruct v as [[[x|] [|i]] Hv].
  - right; exists (fvar x 0); rewrite Hw; f_equal; apply var_eq; reflexivity.
  - right; exists (fvar x (S i)); rewrite Hw; f_equal; apply var_eq; reflexivity.
  - left; apply var_eq; reflexivity.
  - right; exists (@mk_var N (mk_rvar None i) Hv); rewrite Hw; f_equal; apply var_eq; reflexivity.
Qed.

Local Notation L := (@subst_law T tv Sb).

Lemma lift_weaken {N M} (a : adj T N M) : compose (lift a) ⟦ \ · as _ ⟧ = compose ⟦ \ · as _ ⟧ a.
Proof. names; reflexivity. Qed.

Lemma single_weaken {N} (u : T N) : compose ⟦ · := u ⟧ ⟦ \ · as _ ⟧ = identity.
Proof. names; reflexivity. Qed.

Lemma subst_lift_bvar0 {N M} (a : adj T N M) : subst (lift a) (tv (S N) bvar0) = tv (S M) bvar0.
Proof.
  apply sub_tv_rename, apply_var_rename; rewrite adj_raw_lift, rapply_lift; reflexivity.
Qed.

Lemma subst_single_bvar0 {N} (u : T N) : subst ⟦ · := u ⟧ (tv (S N) bvar0) = u.
Proof.
  rewrite (sub_tv_bind _ _ u identity); [apply (sl_id _ _ _ (@subst_law T tv Sb))|].
  apply apply_var_of; reflexivity.
Qed.

Variable R : forall K, T K -> T K -> Prop.

Definition srel {N M} (σ τ : adj T N M) : Prop := forall v : var N, R M (subst σ (tv N v)) (subst τ (tv N v)).

Definition rvar_refl : Prop := forall K (v : var K), R K (tv K v) (tv K v).

Definition rwk_stable : Prop := forall K (t u : T K), R K t u -> R (S K) (subst ⟦ \ · as _ ⟧ t) (subst ⟦ \ · as _ ⟧ u).

Lemma srel_refl {N M} (σ : adj T N M) : (forall t, R M t t) -> srel σ σ.
Proof. intros H v; apply H. Qed.

Theorem srel_lift {N M} (σ τ : adj T N M) : rvar_refl -> rwk_stable -> srel σ τ -> srel (lift σ) (lift τ).
Proof.
  intros Hv Hw H v; destruct (tv_S_cases v) as [->|[w E]].
  - rewrite !subst_lift_bvar0; apply Hv.
  - rewrite E, !(sl_comp _ _ _ L), !lift_weaken, <- !(sl_comp _ _ _ L); apply Hw, H.
Qed.

Theorem srel_single {N} (u u' : T N) : rvar_refl -> R N u u' -> srel ⟦ · := u ⟧ ⟦ · := u' ⟧.
Proof.
  intros Hv H v; destruct (tv_S_cases v) as [->|[w E]].
  - rewrite !subst_single_bvar0; exact H.
  - rewrite E, !(sl_comp _ _ _ L), !single_weaken, !(sl_id _ _ _ L); apply Hv.
Qed.

End SRel.
