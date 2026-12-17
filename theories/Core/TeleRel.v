(** * The relation on telescopes

    [Context.v]'s relation for telescopes ([Tele.v]): a judgement [P]
    accepts each variable of [Γ] substituted by [σ], against [Δ] at the
    variable's value substituted too, as a dependent calculus needs
    ([trel]).  A telescope's value is read as a term of the whole
    telescope ([tval]); [thas Γ v A] says [v] has the value [A].  The
    library's part of the metatheory, as for unordered contexts: the
    identity, going under a binder, weakening the target, and a
    singleton substitution ([Examples/LambdaPi.v] uses them). *)

From Stdlib Require Import List String Bool StrictProp Arith Lia.
From ShiftedNames.Core Require Import Label Var Adjustment Laws Scoped Indexed VMap NamesLaws Tele Context Names SingleNames Renaming.

Section TeleRel.

Context {T : nat -> Type} {tv : forall K, var K -> T K} {Sb : Subst T tv}.

Local Abbreviation L := (@subst_law T tv Sb).
Local Abbreviation tele := (tele (T := T)).

Implicit Types (Γ Δ : tele) (A B : T 0) (σ : adj T 0 0).

(** [v] has the value [A] in [Γ]. *)
Definition thas Γ (v : var 0) A : Prop :=
  match var_raw v with mk_rvar (Some x) i => tval Γ x i = Some A | mk_rvar None _ => False end.

Lemma thas_here Γ x A : thas (tcons Γ x A) (fvar x 0) (subst ⟦ \ x as _ ⟧ A).
Proof. unfold thas; cbn [var_raw fvar]; apply tval_here. Qed.

Lemma thas_shift Γ x A (v : var 0) B : thas Γ v B -> thas (tcons Γ x A) (rn_var ⟦ \ x as _ ⟧ v) (subst ⟦ \ x as _ ⟧ B).
Proof.
  unfold thas; rewrite rn_var_weaken_raw; destruct v as [[[y|] i] Hv]; unfold shift_rvar; cbn [var_raw v_label v_index label_eqb]; [|contradiction].
  intros H; destruct (String.eqb_spec x y) as [->|Hne]; cbn [andb Nat.leb].
  - rewrite tval_there, H; reflexivity.
  - rewrite tval_other, H by exact Hne; reflexivity.
Qed.

Lemma thas_cons_cases Γ x A (v : var 0) B :
  thas (tcons Γ x A) v B ->
  (v = fvar x 0 /\ B = subst ⟦ \ x as _ ⟧ A) \/
  (exists v' B', v = rn_var ⟦ \ x as _ ⟧ v' /\ thas Γ v' B' /\ B = subst ⟦ \ x as _ ⟧ B').
Proof.
  destruct v as [[[y|] i] Hv]; unfold thas; cbn [var_raw]; [|contradiction].
  destruct (String.eqb_spec x y) as [<-|Hne].
  - destruct i as [|i]; intros H.
    + left; rewrite tval_here in H; injection H as <-; split; [apply var_eq; reflexivity|reflexivity].
    + right; rewrite tval_there in H; destruct (tval Γ x i) as [B'|] eqn:E; [|discriminate].
      injection H as <-; exists (mk_var (mk_rvar (Some x) i) stt), B'; split; [|split; [exact E|reflexivity]].
      apply var_eq; rewrite rn_var_weaken_raw; unfold shift_rvar; cbn; rewrite String.eqb_refl; reflexivity.
  - intros H; right; rewrite tval_other in H by exact Hne; destruct (tval Γ y i) as [B'|] eqn:E; [|discriminate].
    injection H as <-; exists (mk_var (mk_rvar (Some y) i) Hv), B'; split; [|split; [exact E|reflexivity]].
    apply var_eq; rewrite rn_var_weaken_raw; unfold shift_rvar; cbn; rewrite (proj2 (String.eqb_neq _ _) Hne); reflexivity.
Qed.

(** An empty binding [tskip Γ x]: no value at [x⁰], the rest shifted. *)
Lemma thas_skip_here Γ x A : ~ thas (tskip Γ x) (fvar x 0) A.
Proof. unfold thas; cbn [var_raw fvar]; rewrite tval_skip_here; discriminate. Qed.

Lemma thas_skip_shift Γ x (v : var 0) B : thas Γ v B -> thas (tskip Γ x) (rn_var ⟦ \ x as _ ⟧ v) (subst ⟦ \ x as _ ⟧ B).
Proof.
  unfold thas; rewrite rn_var_weaken_raw; destruct v as [[[y|] i] Hv]; unfold shift_rvar; cbn [var_raw v_label v_index label_eqb]; [|contradiction].
  intros H; destruct (String.eqb_spec x y) as [->|Hne]; cbn [andb Nat.leb].
  - rewrite tval_skip_there, H; reflexivity.
  - rewrite tval_skip_other, H by exact Hne; reflexivity.
Qed.

Lemma thas_skip_cases Γ x (v : var 0) B :
  thas (tskip Γ x) v B -> exists v' B', v = rn_var ⟦ \ x as _ ⟧ v' /\ thas Γ v' B' /\ B = subst ⟦ \ x as _ ⟧ B'.
Proof.
  destruct v as [[[y|] i] Hv]; unfold thas; cbn [var_raw]; [|contradiction].
  destruct (String.eqb_spec x y) as [<-|Hne].
  - destruct i as [|i]; intros H; [rewrite tval_skip_here in H; discriminate|].
    rewrite tval_skip_there in H; destruct (tval Γ x i) as [B'|] eqn:E; [|discriminate].
    injection H as <-; exists (mk_var (mk_rvar (Some x) i) stt), B'; split; [|split; [exact E|reflexivity]].
    apply var_eq; rewrite rn_var_weaken_raw; unfold shift_rvar; cbn; rewrite String.eqb_refl; reflexivity.
  - intros H; rewrite tval_skip_other in H by exact Hne; destruct (tval Γ y i) as [B'|] eqn:E; [|discriminate].
    injection H as <-; exists (mk_var (mk_rvar (Some y) i) Hv), B'; split; [|split; [exact E|reflexivity]].
    apply var_eq; rewrite rn_var_weaken_raw; unfold shift_rvar; cbn; rewrite (proj2 (String.eqb_neq _ _) Hne); reflexivity.
Qed.

(** The relation: each entry's variable substituted by [σ] is accepted
    by [P] against [Δ] at the entry's value, also substituted. *)
Definition trel (P : tele -> T 0 -> T 0 -> Prop) σ Γ Δ : Prop :=
  forall v A, thas Γ v A -> P Δ (subst σ (tv 0 v)) (subst σ A).

Definition tis_var Δ (t : T 0) A : Prop := exists w, t = tv 0 w /\ thas Δ w A.

Definition twk_stable (P : tele -> T 0 -> T 0 -> Prop) : Prop :=
  forall Δ t A y B, P Δ t A -> P (tcons Δ y B) (subst ⟦ \ y as _ ⟧ t) (subst ⟦ \ y as _ ⟧ A).

#[local] Transparent identity out_free in_free cform cform_id.

Lemma tis_var_wk : twk_stable tis_var.
Proof.
  intros Δ t A y B [w [-> Hw]]; exists (rn_var ⟦ \ y as _ ⟧ w); split; [|apply thas_shift, Hw].
  apply sub_tv_rename, apply_var_weaken.
Qed.

Lemma trel_impl P Q σ Γ Δ : trel P σ Γ Δ -> (forall t A, P Δ t A -> Q Δ t A) -> trel Q σ Γ Δ.
Proof. intros H1 H2 v A Hv; apply H2, H1, Hv. Qed.

Theorem trel_id P Γ : (forall v A, thas Γ v A -> P Γ (tv 0 v) A) -> trel P identity Γ Γ.
Proof. intros H v A Hv; rewrite !(sl_id _ _ _ L); apply H, Hv. Qed.

Corollary tis_var_id Γ : trel tis_var identity Γ Γ.
Proof. apply trel_id; intros v A H; exists v; split; [reflexivity|exact H]. Qed.

Theorem trel_weaken P σ Γ Δ y B :
  twk_stable P -> trel P σ Γ Δ -> trel P ⟦ | Γ \ y as _ | Γ[σ] ⟧ Γ (tcons Δ y B).
Proof.
  intros Hw H v A Hv; change ⟦ | Γ \ y as _ | Γ[σ] ⟧ with (out_free y σ).
  rewrite out_free_compose, <- !(sl_comp _ _ _ L); apply Hw, H, Hv.
Qed.

Theorem trel_under P σ Γ Δ x y A :
  P (tcons Δ y (subst σ A)) (tv 0 (fvar y 0)) (subst ⟦ \ y as _ ⟧ (subst σ A)) -> twk_stable P ->
  trel P σ Γ Δ -> trel P ⟦ x | Γ \ y | Γ[σ] ⟧ (tcons Γ x A) (tcons Δ y (subst σ A)).
Proof.
  intros H0 Hw H v B Hv.
  assert (Ec : compose ⟦ x | Γ \ y | Γ[σ] ⟧ ⟦ \ x as _ ⟧ = compose ⟦ \ y as _ ⟧ σ) by (ltac2:(SingleNames.names_pass ()); reflexivity).
  destruct (thas_cons_cases _ _ _ _ _ Hv) as [[-> ->]|[v' [B' [-> [Hv' ->]]]]].
  - rewrite (sl_comp _ _ _ L), Ec, <- (sl_comp _ _ _ L).
    rewrite (sub_tv_same _ (in_free x (Rename (fvar y 0)) (out_free y σ)) _ (fvar x 0)) by reflexivity.
    rewrite (sub_tv_rename _ _ (fvar y 0)) by apply apply_var_in_free_here; exact H0.
  - rewrite (sl_comp _ _ _ L), Ec, <- (sl_comp _ _ _ L).
    change ⟦ x | Γ \ y | Γ[σ] ⟧ with (in_free x (Rename (fvar y 0)) (out_free y σ)).
    rewrite (sub_tv_same _ (out_free y σ) _ v') by apply apply_var_in_free_shift.
    rewrite out_free_compose, <- (sl_comp _ _ _ L); apply Hw, H, Hv'.
Qed.

Corollary tis_var_under σ Γ Δ x y A :
  trel tis_var σ Γ Δ -> trel tis_var ⟦ x | Γ \ y | Γ[σ] ⟧ (tcons Γ x A) (tcons Δ y (subst σ A)).
Proof. apply trel_under; [exists (fvar y 0); split; [reflexivity|apply thas_here]|apply tis_var_wk]. Qed.

Corollary tis_var_weaken σ Γ Δ y B :
  trel tis_var σ Γ Δ -> trel tis_var ⟦ | Γ \ y as _ | Γ[σ] ⟧ Γ (tcons Δ y B).
Proof. apply trel_weaken, tis_var_wk. Qed.

Theorem trel_single P Γ x A (u : T 0) :
  P Γ u A -> (forall v B, thas Γ v B -> P Γ (tv 0 v) B) -> trel P ⟦ x := u ⟧ (tcons Γ x A) Γ.
Proof.
  intros H0 H v B Hv.
  assert (Ec : compose (⟦ x := u ⟧ : adj T 0 0) ⟦ \ x as _ ⟧ = identity) by (ltac2:(SingleNames.names_pass ()); reflexivity).
  destruct (thas_cons_cases _ _ _ _ _ Hv) as [[-> ->]|[v' [B' [-> [Hv' ->]]]]].
  - rewrite (sl_comp _ _ _ L), Ec, (sl_id _ _ _ L).
    change (⟦ x := u ⟧ : adj T 0 0) with (in_free x (Bind u identity) (@identity T 0)).
    rewrite (sub_tv_bind _ _ u identity) by apply apply_var_in_free_here; rewrite (sl_id _ _ _ L); exact H0.
  - rewrite (sl_comp _ _ _ L), Ec, (sl_id _ _ _ L).
    rewrite (sub_tv_rename _ _ v'); [apply H, Hv'|].
    change (⟦ x := u ⟧ : adj T 0 0) with (in_free x (Bind u identity) (@identity T 0)).
    rewrite apply_var_in_free_shift; apply apply_var_identity.
Qed.

(** *** Splitting over entries, for [names] *)

Theorem trel_cons_entry P σ Γ Δ x A :
  entry (P Δ (subst σ (tv 0 (fvar x 0))) (subst σ (subst ⟦ \ x as _ ⟧ A))) ->
  trel P (compose σ ⟦ \ x as _ ⟧) Γ Δ -> trel P σ (tcons Γ x A) Δ.
Proof.
  intros H0 H v B Hv.
  destruct (thas_cons_cases _ _ _ _ _ Hv) as [[-> ->]|[v' [B' [-> [Hv' ->]]]]]; [exact H0|].
  rewrite (sub_tv_same _ (compose σ ⟦ \ x as _ ⟧) _ v') by (symmetry; apply apply_var_compose_weaken).
  rewrite (sl_comp _ _ _ L); apply H, Hv'.
Qed.

(** An empty binding in the source holds nothing. *)
Theorem trel_skip_iff P σ Γ Δ x : trel P σ (tskip Γ x) Δ <-> trel P (compose σ ⟦ \ x as _ ⟧) Γ Δ.
Proof.
  split; intros H v B Hv.
  - rewrite (sub_tv_same _ σ v (rn_var ⟦ \ x as _ ⟧ v)) by apply apply_var_compose_weaken.
    rewrite <- (sl_comp _ _ _ L); apply H, thas_skip_shift, Hv.
  - destruct (thas_skip_cases _ _ _ _ Hv) as [v' [B' [-> [Hv' ->]]]].
    rewrite (sub_tv_same _ (compose σ ⟦ \ x as _ ⟧) _ v') by (symmetry; apply apply_var_compose_weaken).
    rewrite (sl_comp _ _ _ L); apply H, Hv'.
Qed.

Theorem trel_skip_intro P σ Γ Δ x : trel P (compose σ ⟦ \ x as _ ⟧) Γ Δ -> trel P σ (tskip Γ x) Δ.
Proof. apply trel_skip_iff. Qed.

Theorem trel_empty P σ Δ : trel P σ tempty Δ.
Proof.
  intros [[[x|] i] Hw] A Hv; unfold thas in Hv; cbn [var_raw] in Hv; [rewrite tval_empty in Hv; discriminate|contradiction].
Qed.

Lemma trel_eq P σ σ' Γ Δ : σ = σ' -> trel P σ' Γ Δ -> trel P σ Γ Δ.
Proof. intros ->; exact (fun H => H). Qed.

End TeleRel.

(** ** Kits for telescopes

    As for unordered contexts ([Renaming.Kit]): the variable rule, and
    stability along renamings, the value renamed too. *)
Class TKit {T : nat -> Type} {tv : forall K, var K -> T K} {Sb : Subst T tv} (P : tele (T := T) -> T 0 -> T 0 -> Prop) : Prop := {
  tkit_var : forall Δ v A, thas Δ v A -> P Δ (tv 0 v) A;
  tkit_ren : forall (r : renaming 0 0) Δ Δ' t A, trel tis_var (to_adj r) Δ Δ' -> P Δ t A -> P Δ' (rename r t) (rename r A) }.

Section TKits.

Context {T : nat -> Type} {tv : forall K, var K -> T K} {Sb : Subst T tv}.

(** *** Along substitutions: as for unordered contexts
    ([Context.stable_along]), the value moved too. *)
Definition tstable_along (J P J' : tele -> T 0 -> T 0 -> Prop) : Prop :=
  forall Γ t A, J Γ t A -> forall σ Δ, trel P σ Γ Δ -> J' Δ (subst σ t) (subst σ A).

Lemma tis_var_along P : tstable_along tis_var P P.
Proof. intros Γ t A [w [-> Hw]] σ Δ H; apply H, Hw. Qed.

Theorem trel_comp P Q R σ τ Γ Δ Θ :
  tstable_along P Q R -> trel P σ Γ Δ -> trel Q τ Δ Θ -> trel R (compose τ σ) Γ Θ.
Proof.
  intros Hs H1 H2 v A Hv; rewrite <- !(sl_comp _ _ _ (@subst_law T tv Sb)).
  exact (Hs _ _ _ (H1 v A Hv) τ Θ H2).
Qed.

(** The renaming lemma, with the variable rule, is a kit. *)
Definition tkit_of_ren P (Hv : forall Δ v A, thas Δ v A -> P Δ (tv 0 v) A) (Hr : tstable_along P tis_var P) : TKit (Sb := Sb) P :=
  {| tkit_var := Hv; tkit_ren := fun r Δ Δ' t A Hc H => Hr Δ t A H (to_adj r) Δ' Hc |}.

#[export] Instance tis_var_kit : TKit (Sb := Sb) tis_var.
Proof. apply tkit_of_ren; [intros Δ v A H; exists v; split; [reflexivity|exact H]|apply tis_var_along]. Defined.

(** Weakening is a renaming. *)
Lemma trel_is_var_weaken (Δ : tele) y B : trel tis_var ⟦ \ y as _ ⟧ Δ (tcons Δ y B).
Proof. intros v A Hv; apply tis_var_wk; exists v; split; [reflexivity|exact Hv]. Qed.

(** Weakening into an empty binding, its inverse, and forgetting an
    entry's value: renamings. *)
Lemma trel_is_var_weaken_skip (Δ : tele) y : trel tis_var ⟦ \ y as _ ⟧ Δ (tskip Δ y).
Proof.
  intros v A Hv; exists (rn_var ⟦ \ y as _ ⟧ v); split; [apply sub_tv_rename, apply_var_weaken|apply thas_skip_shift, Hv].
Qed.

Lemma trel_is_var_contract_skip (Δ : tele) y z : trel tis_var ⟦ y as a; z as a \ z as a ⟧ (tskip Δ y) Δ.
Proof.
  intros v B Hv; destruct (thas_skip_cases _ _ _ _ Hv) as [v' [B' [-> [Hv' ->]]]].
  exists v'; split; [apply sub_tv_rename, apply_var_contract_shift|].
  rewrite (sl_comp _ _ _ (@subst_law T tv Sb)), compose_contract_weaken, (sl_id _ _ _ (@subst_law T tv Sb)); exact Hv'.
Qed.

Lemma trel_is_var_forget (Δ : tele) y B : trel tis_var identity (tskip Δ y) (tcons Δ y B).
Proof.
  intros v A Hv; destruct (thas_skip_cases _ _ _ _ Hv) as [v' [A' [-> [Hv' ->]]]].
  exists (rn_var ⟦ \ y as _ ⟧ v'); split; [apply sub_tv_rename, apply_var_identity|].
  rewrite (sl_id _ _ _ (@subst_law T tv Sb)); apply thas_shift, Hv'.
Qed.

(** Along a renaming of the target. *)
Lemma trel_ren_kit P {K : TKit (Sb := Sb) P} (r : renaming 0 0) σ Γ Δ Δ' :
  trel tis_var (to_adj r) Δ Δ' -> trel P σ Γ Δ -> trel P (compose (to_adj r) σ) Γ Δ'.
Proof.
  intros Hr H v A Hv; rewrite <- !(sl_comp _ _ _ (@subst_law T tv Sb)).
  apply (tkit_ren r Δ Δ'); [exact Hr|apply H, Hv].
Qed.

(** Past an empty binding the target adds: an equivalence. *)
Lemma trel_wk_skip_kit P {K : TKit (Sb := Sb) P} σ Γ Δ y :
  trel P σ Γ Δ -> trel P (compose ⟦ \ y as _ ⟧ σ) Γ (tskip Δ y).
Proof.
  intros H; assert (Hr : trel tis_var ((to_adj (⟦ \ y as _ ⟧ : renaming 0 0) : adj T 0 0)) Δ (tskip Δ y))
    by (rewrite to_adj_weaken; apply trel_is_var_weaken_skip).
  pose proof (trel_ren_kit P _ σ Γ Δ _ Hr H) as R; rewrite to_adj_weaken in R; exact R.
Qed.

Lemma trel_wk_skip_inv_kit P {K : TKit (Sb := Sb) P} σ Γ Δ y :
  trel P (compose ⟦ \ y as _ ⟧ σ) Γ (tskip Δ y) -> trel P σ Γ Δ.
Proof.
  intros H; assert (Hr : trel tis_var ((to_adj (⟦ y as a; y as a \ y as a ⟧ : renaming 0 0) : adj T 0 0)) (tskip Δ y) Δ)
    by (rewrite to_adj_contract; apply trel_is_var_contract_skip).
  pose proof (trel_ren_kit P _ _ Γ _ _ Hr H) as R.
  rewrite to_adj_contract, compose_assoc, compose_contract_weaken, compose_identity_l in R; exact R.
Qed.

Theorem trel_wk_skip_iff P {K : TKit (Sb := Sb) P} σ Γ Δ y :
  trel P (compose ⟦ \ y as _ ⟧ σ) Γ (tskip Δ y) <-> trel P σ Γ Δ.
Proof. split; [apply trel_wk_skip_inv_kit|apply trel_wk_skip_kit]; exact K. Qed.

Lemma trel_wk_skip_id_kit P {K : TKit (Sb := Sb) P} Γ Δ y :
  trel P identity Γ Δ -> trel P ⟦ \ y as _ ⟧ Γ (tskip Δ y).
Proof. intros H; pose proof (trel_wk_skip_kit P _ Γ Δ y H) as H'; rewrite compose_identity_r in H'; exact H'. Qed.

(** Forgetting an entry's value: not an equivalence. *)
Lemma trel_forget_kit P {K : TKit (Sb := Sb) P} σ Γ Δ y B :
  trel P σ Γ (tskip Δ y) -> trel P σ Γ (tcons Δ y B).
Proof.
  intros H; assert (Hr : trel tis_var ((to_adj (identity : renaming 0 0) : adj T 0 0)) (tskip Δ y) (tcons Δ y B))
    by (rewrite to_adj_id; apply trel_is_var_forget).
  pose proof (trel_ren_kit P _ σ Γ _ _ Hr H) as R; rewrite to_adj_id, compose_identity_l in R; exact R.
Qed.

Lemma tkit_wk P {K : TKit (Sb := Sb) P} : twk_stable P.
Proof.
  intros Δ t A y B H.
  assert (Hc : trel tis_var ((to_adj (⟦ \ y as _ ⟧ : renaming 0 0) : adj T 0 0)) Δ (tcons Δ y B)) by (rewrite to_adj_weaken; apply trel_is_var_weaken).
  pose proof (tkit_ren ⟦ \ y as _ ⟧ Δ (tcons Δ y B) t A Hc H) as H'.
  rewrite to_adj_weaken in H'; exact H'.
Qed.

(** Past an entry the target adds: its value forgotten, then past the
    empty binding. *)
Lemma trel_wk_kit P {K : TKit (Sb := Sb) P} σ Γ Δ y B :
  trel P σ Γ Δ -> trel P (compose ⟦ \ y as _ ⟧ σ) Γ (tcons Δ y B).
Proof. intros H; exact (trel_forget_kit P _ _ _ _ _ (trel_wk_skip_kit P _ _ _ _ H)). Qed.

Lemma trel_wk_id_kit P {K : TKit (Sb := Sb) P} Γ Δ y B :
  trel P identity Γ Δ -> trel P ⟦ \ y as _ ⟧ Γ (tcons Δ y B).
Proof. intros H; pose proof (trel_wk_kit P _ Γ Δ y B H) as H'; rewrite compose_identity_r in H'; exact H'. Qed.

Lemma trel_id_kit P {K : TKit (Sb := Sb) P} Γ : trel P identity Γ Γ.
Proof. apply trel_id; intros v A H; apply tkit_var, H. Qed.

(** Under a binder, by the kit: the target's value the source's
    substituted. *)
Lemma trel_lift_kit P {K : TKit (Sb := Sb) P} σ Γ Δ x y A B :
  B = subst σ A -> trel P σ Γ Δ -> trel P ⟦ x | Γ \ y | Γ[σ] ⟧ (tcons Γ x A) (tcons Δ y B).
Proof. intros ->; apply trel_under; [apply tkit_var, thas_here|apply (tkit_wk P)]. Qed.

End TKits.

(** ** Well-formed telescopes: [⊢ Γ]

    [twf J Γ]: each entry's value is accepted by [J] in the telescope
    it extended, as [⊢ Γ] asks of a dependent calculus with
    [J Γ A := Γ ⊢ A : s].  Every value of a well-formed telescope is then
    accepted in the whole telescope, if [J] is stable along renamings
    ([twf_thas]). *)

Section TWf.

Context {T : nat -> Type} {tv : forall K, var K -> T K} {Sb : Subst T tv}.

Local Abbreviation tele := (tele (T := T)).

Inductive twf (J : tele -> T 0 -> Prop) : tele -> Prop :=
| twf_empty : twf J tempty
| twf_cons Γ x A : twf J Γ -> J Γ A -> twf J (tcons Γ x A)
| twf_skip Γ x : twf J Γ -> twf J (tskip Γ x).

Definition tren_stable (J : tele -> T 0 -> Prop) : Prop :=
  forall (r : renaming 0 0) Γ Δ A, trel tis_var (to_adj r) Γ Δ -> J Γ A -> J Δ (rename r A).

Lemma tren_stable_wk J : tren_stable J -> forall Γ A y B, J Γ A -> J (tcons Γ y B) (subst ⟦ \ y as _ ⟧ A).
Proof.
  intros HJ Γ A y B H; pose proof (HJ ⟦ \ y as _ ⟧ Γ (tcons Γ y B) A) as H'.
  rewrite to_adj_weaken in H'; apply H', H; apply trel_is_var_weaken.
Qed.

Lemma tren_stable_wk_skip J : tren_stable J -> forall Γ A y, J Γ A -> J (tskip Γ y) (subst ⟦ \ y as _ ⟧ A).
Proof.
  intros HJ Γ A y H; pose proof (HJ ⟦ \ y as _ ⟧ Γ (tskip Γ y) A) as H'.
  rewrite to_adj_weaken in H'; apply H', H; apply trel_is_var_weaken_skip.
Qed.

Theorem twf_thas J : tren_stable J -> forall Γ, twf J Γ -> forall v A, thas Γ v A -> J Γ A.
Proof.
  intros HJ Γ HΓ; induction HΓ as [|Γ x A0 _ IH H0|Γ x _ IH]; intros v A Hv.
  - destruct v as [[[x|] i] Hw]; unfold thas in Hv; cbn [var_raw] in Hv; [rewrite tval_empty in Hv; discriminate|contradiction].
  - destruct (thas_cons_cases _ _ _ _ _ Hv) as [[-> ->]|[v' [B' [-> [Hv' ->]]]]].
    + apply (tren_stable_wk J HJ), H0.
    + apply (tren_stable_wk J HJ), (IH v' B' Hv').
  - destruct (thas_skip_cases _ _ _ _ Hv) as [v' [B' [-> [Hv' ->]]]].
    apply (tren_stable_wk_skip J HJ), (IH v' B' Hv').
Qed.

(** A kit's judgement is stable along renamings. *)
Lemma tren_stable_kit (P : tele -> T 0 -> T 0 -> Prop) {K : TKit (Sb := Sb) P} (s : T 0) :
  (forall r, rename r s = s) -> tren_stable (fun Γ A => P Γ A s).
Proof. intros Hs r Γ Δ A Hr H; rewrite <- (Hs r); apply (tkit_ren r Γ Δ A s Hr H). Qed.

End TWf.
