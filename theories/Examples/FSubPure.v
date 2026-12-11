(** * POPLmark 1A and 2A: pure System F<:

    The parts Autosubst's solution covers, with its rules: subtyping
    without well-formedness, reflexivity at type variables, and the
    evaluation of its [eval].  Type variables with their bounds are in a
    telescope, term variables in an unordered context, as in
    [FSubSub.v] and [FSubTyping.v], whose proofs these are without
    records and patterns.  Reflexivity, which here is not a rule, and
    transitivity are by induction on closed types ([ty_cind]). *)

From Stdlib Require Import List StrictProp String.
From ShiftedNames.Core Require Import Label Var Adjustment Scoped Indexed Syntax Names GPMap NamesLaws Tele
  Context Single SingleLaws SingleSubst SingleNamesLaws SingleNames TeleRel Renaming.
From ShiftedNames.Core Require TeleNorm.
From ShiftedNames.Tests Require Import SameForm.
Import ListNotations.

(** ** Syntax *)

Inductive ty (N : nat) : Type :=
| tyvar (v : var N)
| top
| arr (A B : ty N)
| all (A : ty N) (B : ty (S N)).

Arguments tyvar {N} v.
Arguments top {N}.
Arguments arr {N} A B.
Arguments all {N} A B.

Inductive tm (N K : nat) : Type :=
| tmvar (v : var K)
| abs (A : ty N) (b : tm N (S K))
| app (t u : tm N K)
| tabs (A : ty N) (b : tm (S N) K)
| tapp (t : tm N K) (A : ty N).

Arguments tmvar {N K} v.
Arguments abs {N K} A b.
Arguments app {N K} t u.
Arguments tabs {N K} A b.
Arguments tapp {N K} t A.

Definition fsub_sig : syntax 2 := [Fam [0] ty; Fam [0; 1] tm].

Fixpoint kl_ty [g K L] (f : sub fsub_sig 0 g K L) (A : ty @ K) : ty (first L) :=
  match A with
  | tyvar v => at_var 0 f tyvar v
  | top => top
  | arr A B => arr (kl_ty f A) (kl_ty f B)
  | all A B => all (kl_ty f A) (kl_ty (up 0 f) B)
  end.

Fixpoint kl_tm [g K L] (f : sub fsub_sig 1 g K L) (t : tm @ K) : tm (first L) (first (second L)) :=
  match t with
  | tmvar v => at_var 1 f tmvar v
  | abs A b => abs (on f kl_ty A) (kl_tm (up 1 f) b)
  | app t u => app (kl_tm f t) (kl_tm f u)
  | tabs A b => tabs (on f kl_ty A) (kl_tm (up 0 f) b)
  | tapp t A => tapp (kl_tm f t) (on f kl_ty A)
  end.

Definition fsub := Syn fsub_sig (kl_ty, kl_tm) (@tyvar, @tmvar).

Lemma fsub_laws : Lawful fsub.
Proof. lawful. Qed.

Abbreviation tsub N M := (adj ty N M).
Abbreviation sub N K K' := (adj (tm N) K K').
Abbreviation tctx := (tele (T := ty)).

#[export] Instance ty_subst : Subst ty _ := lawful_subst fsub_laws.
#[export] Instance tm_subst K : Subst (tm K) _ := lawful_subst fsub_laws.
#[export] Instance tm_tysubst N : SubstOn ty (fun K => tm K N) := lawful_subst_on fsub_laws.
Abbreviation tsubst a t := (@subst_on ty _ _ _ (tm_tysubst _) _ _ a t).
Abbreviation pmap_tsubst b a := (@pmap (tm _) (tm _) (fun k u => tsubst b u) _ _ a).

Lemma ren_tyvar {N M} (r : renaming N M) v : rename r (tyvar v) = tyvar (rn_var r v).
Proof. apply rename_var. Qed.

Lemma ren_arr {N M} (r : renaming N M) (A B : ty N) : rename r (arr A B) = arr (rename r A) (rename r B).
Proof. names; cbn; names; reflexivity. Qed.

Lemma ren_all {N M} (r : renaming N M) (A : ty N) B : rename r (all A B) = all (rename r A) (rename (rn_lift r) B).
Proof. names; cbn; names; reflexivity. Qed.

Lemma ren_open {N} (r : renaming N 0) (B : ty (S N)) x :
  subst ⟦ · \ x ⟧ (rename (rn_lift r) B) = rename (rn_compose (rn_open x) (rn_lift r)) B.
Proof. names; reflexivity. Qed.

(** ** Subtyping *)

Reserved Notation "Δ ⊢ S <: T" (at level 70, S at next level).

Inductive subty (Δ : tctx) : ty 0 -> ty 0 -> Prop :=
| SA_Top S : Δ ⊢ S <: top
| SA_Refl v : Δ ⊢ tyvar v <: tyvar v
| SA_Trans_TVar v U T : thas Δ v U -> Δ ⊢ U <: T -> Δ ⊢ tyvar v <: T
| SA_Arrow S1 S2 T1 T2 : Δ ⊢ T1 <: S1 -> Δ ⊢ S2 <: T2 -> Δ ⊢ arr S1 S2 <: arr T1 T2
| SA_All S1 S2 T1 T2 :
    Δ ⊢ T1 <: S1 -> (forall x, tcons Δ x T1 ⊢ subst ⟦ · \ x ⟧ S2 <: subst ⟦ · \ x ⟧ T2) -> Δ ⊢ all S1 S2 <: all T1 T2
where "Δ ⊢ S <: T" := (subty Δ S T).

Lemma sconv {Δ S T} S' T' : Δ ⊢ S <: T -> S = S' -> T = T' -> Δ ⊢ S' <: T'.
Proof. intros H <- <-; exact H. Qed.

(** Induction on closed types: a quantifier's body opened with every
    name, as [Lambda.v]'s CPS example does for terms.  Proved once, by
    induction through every renaming. *)
Lemma ty_cind (P : ty 0 -> Prop) :
  (forall v, P (tyvar v)) -> P top -> (forall A B, P A -> P B -> P (arr A B)) ->
  (forall A B, P A -> (forall x, P (subst ⟦ · \ x ⟧ B)) -> P (all A B)) -> forall A, P A.
Proof.
  intros Hv Ht Ha Hl.
  assert (H : forall N (A : ty N) (r : renaming N 0), P (rename r A)).
  { induction A as [? v|?|? A IA B IB|? A IA B IB]; intros r.
    - rewrite ren_tyvar; apply Hv.
    - apply Ht.
    - rewrite ren_arr; apply Ha; [apply IA|apply IB].
    - rewrite ren_all; apply Hl; [apply IA|intros x; rewrite ren_open; apply IB]. }
  intros A; assert (E : rename rn_id A = A) by (names; reflexivity); rewrite <- E; apply H.
Qed.

Lemma sub_refl Δ A : Δ ⊢ A <: A.
Proof. revert Δ; induction A using ty_cind; intros Δ; constructor; auto. Qed.

(** Subtyping along a relation with a kit whose images are below
    what the entries' bounds are below. *)
Theorem sub_along (P : tctx -> ty 0 -> ty 0 -> Prop) {HK : TKit P} :
  (forall Δ t B T, P Δ t B -> Δ ⊢ B <: T -> Δ ⊢ t <: T) -> tstable_along subty P subty.
Proof.
  intros HP; red.
  induction 1 as [Δ S|Δ v|Δ v U T Hv _ IH|Δ S1 S2 T1 T2 _ IH1 _ IH2|Δ S1 S2 T1 T2 _ IH1 _ IH2]; intros σ Δ' Hσ.
  - cbn; apply SA_Top.
  - apply sub_refl.
  - exact (HP _ _ _ _ (Hσ v U Hv) (IH _ _ Hσ)).
  - cbn; apply SA_Arrow; [apply IH1|apply IH2]; exact Hσ.
  - cbn; apply SA_All; [apply (IH1 _ _ Hσ)|intros x].
    refine (sconv _ _ (IH2 x ⟦ x | R \ x | R[σ] ⟧ (tcons Δ' x (subst σ T1)) _) _ _); names; first [assumption|same_form].
Qed.

Theorem sub_rename {Δ S T} : Δ ⊢ S <: T -> forall (σ : tsub 0 0) Δ', trel tis_var σ Δ Δ' -> Δ' ⊢ subst σ S <: subst σ T.
Proof. apply sub_along; [exact _|intros D t B T0 [w [-> Hw] ] HB; exact (SA_Trans_TVar _ _ _ _ Hw HB)]. Qed.

Corollary sub_weaken {Δ S T} y B : Δ ⊢ S <: T -> tcons Δ y B ⊢ subst ⟦ \ y as _ ⟧ S <: subst ⟦ \ y as _ ⟧ T.
Proof. intros H; apply (sub_rename H); names. Qed.

(** ** Transitivity and narrowing *)

Definition trans_at (Q : ty 0) : Prop := forall Δ S T, Δ ⊢ S <: Q -> Δ ⊢ Q <: T -> Δ ⊢ S <: T.

(** Transitivity through every renaming of [B]. *)
Definition trans_ren (B : ty 0) : Prop := forall r : renaming 0 0, trans_at (rename r B).

Lemma trans_ren_at (Q : ty 0) : trans_ren Q -> trans_at Q.
Proof. intros H; assert (E : rename rn_id Q = Q) by (names; reflexivity); rewrite <- E; apply H. Qed.

Lemma trans_ren_rename (B : ty 0) (s : renaming 0 0) : trans_ren B -> trans_ren (rename s B).
Proof.
  intros H r; assert (E : rename r (rename s B) = rename (rn_compose r s) B) by (names; reflexivity).
  rewrite E; apply H.
Qed.

(** The narrowing relation: an entry goes to a variable with its bound,
    or to a variable whose bound is below the entry's, through which
    transitivity holds. *)
Definition nrel (Δ : tctx) (t B : ty 0) : Prop :=
  tis_var Δ t B \/ (trans_ren B /\ exists w P, t = tyvar w /\ thas Δ w P /\ Δ ⊢ P <: B).

Lemma nrel_var Δ v A : thas Δ v A -> nrel Δ (tyvar v) A.
Proof. intros H; left; exists v; split; [reflexivity|exact H]. Qed.

Lemma nrel_ren (r : renaming 0 0) Δ Δ' t A : trel tis_var (to_adj r) Δ Δ' -> nrel Δ t A -> nrel Δ' (rename r t) (rename r A).
Proof.
  intros Hc [H|[Hs [w [P [-> [Hw HP] ] ] ] ] ].
  - left; rewrite !rename_def; exact (tis_var_along tis_var _ _ _ H _ _ Hc).
  - right; split; [apply trans_ren_rename, Hs|rewrite !rename_def].
    destruct (Hc w P Hw) as [w' [E Hw'] ].
    exists w', (subst (to_adj r) P); split; [exact E|split; [exact Hw'|exact (sub_rename HP _ _ Hc)] ].
Qed.

#[local] Instance nrel_kit : TKit nrel := {| tkit_var := nrel_var; tkit_ren := nrel_ren |}.

Lemma narrow_last {Δ x Q P S T} : trans_ren Q -> tcons Δ x Q ⊢ S <: T -> Δ ⊢ P <: Q -> tcons Δ x P ⊢ S <: T.
Proof.
  intros HQ H HP.
  refine (sconv _ _ (sub_along nrel _ _ _ _ H identity (tcons Δ x P) _) _ _); [| |names; same_form..].
  - intros D t B T0 [ [w [-> Hw] ]|[Hs [w [P' [-> [Hw HP'] ] ] ] ] ] HB; [exact (SA_Trans_TVar _ _ _ _ Hw HB)|].
    exact (SA_Trans_TVar _ _ _ _ Hw (trans_ren_at _ Hs _ _ _ HP' HB)).
  - names; right; split; [|exists (fvar x 0), (subst ⟦ \ x as _ ⟧ P); split; [reflexivity|split; [apply thas_here|apply sub_weaken, HP] ] ].
    exact (trans_ren_rename Q (rn_weaken x) HQ).
Qed.

Lemma sub_inv_arr {Δ A B T} : Δ ⊢ arr A B <: T -> T = top \/ exists A' B', T = arr A' B' /\ Δ ⊢ A' <: A /\ Δ ⊢ B <: B'.
Proof. intros H; inversion H; subst; [left; reflexivity|right; eexists _, _; split; [reflexivity|split; eassumption] ]. Qed.

Lemma sub_inv_all {Δ A B T} : Δ ⊢ all A B <: T ->
  T = top \/ exists A' B', T = all A' B' /\ Δ ⊢ A' <: A /\
                           forall x, tcons Δ x A' ⊢ subst ⟦ · \ x ⟧ B <: subst ⟦ · \ x ⟧ B'.
Proof. intros H; inversion H; subst; [left; reflexivity|right; eexists _, _; split; [reflexivity|split; eassumption] ]. Qed.

(** Transitivity through a type whose parts it holds through, by
    induction on the derivation into it. *)
Definition parts_ok (Q : ty 0) : Prop :=
  match Q with
  | arr A B => trans_ren A /\ trans_ren B
  | all A B => trans_ren A /\ forall x, trans_ren (subst ⟦ · \ x ⟧ B)
  | _ => True
  end.

Theorem trans_parts (Q : ty 0) : parts_ok Q -> trans_at Q.
Proof.
  intros HQ Δ S T HSQ; revert HQ T.
  induction HSQ as [Δ S|Δ v|Δ v U Q Hv _ IH|Δ S1 S2 T1 T2 H1 _ H2 _|Δ S1 S2 T1 T2 H1 _ H2 _]; intros HQ T HQT; cbn [parts_ok] in HQ.
  - inversion HQT; apply SA_Top.
  - exact HQT.
  - exact (SA_Trans_TVar _ _ _ _ Hv (IH HQ T HQT)).
  - destruct HQ as [HT1 HT2].
    destruct (sub_inv_arr HQT) as [->|[A' [B' [-> [HA HB] ] ] ] ]; [apply SA_Top|apply SA_Arrow].
    + exact (trans_ren_at _ HT1 _ _ _ HA H1).
    + exact (trans_ren_at _ HT2 _ _ _ H2 HB).
  - destruct HQ as [HT1 HT2].
    destruct (sub_inv_all HQT) as [->|[A' [B' [-> [HA HB] ] ] ] ]; [apply SA_Top|apply SA_All].
    + exact (trans_ren_at _ HT1 _ _ _ HA H1).
    + intros x; exact (trans_ren_at _ (HT2 x) _ _ _ (narrow_last HT1 (H2 x) HA) (HB x)).
Qed.

Theorem trans_all (B : ty 0) : trans_ren B.
Proof.
  induction B as [v| |A B IHA IHB|A B IHA IHB] using ty_cind; intros r; apply trans_parts.
  - rewrite ren_tyvar; exact I.
  - exact I.
  - rewrite ren_arr; split; apply trans_ren_rename; assumption.
  - rewrite ren_all; split; [apply trans_ren_rename; assumption|intros x].
    assert (E : subst ⟦ · \ x ⟧ (rename (rn_lift r) B) = rename (rn_lift_free x r) (subst ⟦ · \ x ⟧ B))
      by (names; same_form).
    rewrite E; apply trans_ren_rename, IHB.
Qed.

Theorem sub_trans {Δ S Q T} : Δ ⊢ S <: Q -> Δ ⊢ Q <: T -> Δ ⊢ S <: T.
Proof. exact (trans_ren_at Q (trans_all Q) Δ S T). Qed.

Theorem sub_narrowing {Δ x Q P S T} : tcons Δ x Q ⊢ S <: T -> Δ ⊢ P <: Q -> tcons Δ x P ⊢ S <: T.
Proof. apply narrow_last, trans_all. Qed.

(** ** Substitution *)

Definition subk (Δ : tctx) (t B : ty 0) : Prop := Δ ⊢ t <: B.

Lemma subk_var Δ v A : thas Δ v A -> subk Δ (tyvar v) A.
Proof. intros H; exact (SA_Trans_TVar _ _ _ _ H (sub_refl _ _)). Qed.

#[export] Instance subk_kit : TKit subk := tkit_of_ren subk subk_var (fun Δ t A H => sub_rename H).

Theorem sub_subst {Δ S T} : Δ ⊢ S <: T -> forall (σ : tsub 0 0) Δ', trel subk σ Δ Δ' -> Δ' ⊢ subst σ S <: subst σ T.
Proof. apply sub_along; [exact _|intros D t B T0 H HB; exact (sub_trans H HB)]. Qed.

(** ** Typing *)

Reserved Notation "Δ ;; Γ ⊢ t ~ A" (at level 70, Γ at next level, t at next level).

Inductive types (Δ : tctx) (Γ : ctx (ty 0)) : tm 0 0 -> ty 0 -> Prop :=
| T_Var (v : var 0) A : Γ ∋ v ~ A -> Δ ;; Γ ⊢ tmvar v ~ A
| T_Abs A b B : (forall x, Δ ;; Γ & x ~ A ⊢ subst ⟦ · \ x ⟧ b ~ B) -> Δ ;; Γ ⊢ abs A b ~ arr A B
| T_App t u A B : Δ ;; Γ ⊢ t ~ arr A B -> Δ ;; Γ ⊢ u ~ A -> Δ ;; Γ ⊢ app t u ~ B
| T_TAbs A b B :
    (forall x, tcons Δ x A ;; ctx_subst ⟦ \ x as _ ⟧ Γ ⊢ tsubst ⟦ · \ x ⟧ b ~ subst ⟦ · \ x ⟧ B) ->
    Δ ;; Γ ⊢ tabs A b ~ all A B
| T_TApp t A B C : Δ ;; Γ ⊢ t ~ all A B -> Δ ⊢ C <: A -> Δ ;; Γ ⊢ tapp t C ~ subst ⟦ · := C ⟧ B
| T_Sub t A B : Δ ;; Γ ⊢ t ~ A -> Δ ⊢ A <: B -> Δ ;; Γ ⊢ t ~ B
where "Δ ;; Γ ⊢ t ~ A" := (types Δ Γ t A).

Lemma conv {Δ Γ t A} Γ' t' A' : Δ ;; Γ ⊢ t ~ A -> Γ = Γ' -> t = t' -> A = A' -> Δ ;; Γ' ⊢ t' ~ A'.
Proof. intros H <- <- <-; exact H. Qed.

(** A relation on term contexts carried under a type substitution [w]. *)
Lemma crel_tsub (P Q : ctx (ty 0) -> tm 0 0 -> ty 0 -> Prop) (σ : sub 0 0 0) Γ Γ' (w : tsub 0 0) :
  (forall t A, P Γ' t A -> Q (ctx_subst w Γ') (tsubst w t) (subst w A)) ->
  σ ∷ Γ ⇒[P] Γ' -> pmap_tsubst w σ ∷ (ctx_subst w Γ) ⇒[Q] (ctx_subst w Γ').
Proof.
  intros Hf Hσ; refine (crel_cmap (T := tm 0) P Q (subst w) (fun t => tsubst w t) σ (pmap_tsubst w σ) Γ Γ' Hf _ Hσ).
  intros v; names; same_form.
Qed.

Theorem trenaming {Δ} Γ t A : Δ ;; Γ ⊢ t ~ A -> forall (σ : sub 0 0 0) Γ', σ ∷ Γ ⇒[is_var] Γ' -> Δ ;; Γ' ⊢ subst σ t ~ A.
Proof.
  induction 1 as [Δ Γ v A Hv|Δ Γ A b B _ IH|Δ Γ t u A B _ IHt _ IHu|Δ Γ A b B _ IH|Δ Γ t A B C _ IH HC|Δ Γ t A B _ IH HB];
    intros σ Γ' Hσ.
  - destruct (Hσ v A Hv) as [w [E Hw] ]; rewrite E; apply T_Var, Hw.
  - cbn; apply T_Abs; intros x.
    refine (conv _ _ _ (IH x ⟦ x | R \ x | R[σ] ⟧ (Γ' & x ~ A)%ctx _) eq_refl _ eq_refl); names; first [assumption|same_form].
  - cbn; apply (T_App _ _ _ _ A); [apply IHt|apply IHu]; exact Hσ.
  - cbn; apply T_TAbs; intros x.
    refine (conv _ _ _ (IH x _ _ (crel_tsub is_var is_var σ Γ Γ' ⟦ \ x as _ ⟧ _ Hσ)) eq_refl _ eq_refl);
      [intros t A' [u [-> Hu] ]; exists u; split; [names; same_form|apply has_cmap, Hu]|names; same_form].
  - cbn; apply (T_TApp _ _ _ A); [apply IH, Hσ|exact HC].
  - apply (T_Sub _ _ _ A); [apply IH, Hσ|exact HB].
Qed.

Definition typesk Δ (Γ : ctx (ty 0)) (t : tm 0 0) (A : ty 0) : Prop := Δ ;; Γ ⊢ t ~ A.

#[local] Instance typesk_kit Δ : Kit (typesk Δ) := kit_of_ren (typesk Δ) (T_Var Δ) (@trenaming Δ).

Theorem tsubstitution {Δ} Γ t A : Δ ;; Γ ⊢ t ~ A ->
  forall (ρ : tsub 0 0) Δ', trel subk ρ Δ Δ' -> Δ' ;; ctx_subst ρ Γ ⊢ tsubst ρ t ~ subst ρ A.
Proof.
  induction 1 as [Δ Γ v A Hv|Δ Γ A b B _ IH|Δ Γ t u A B _ IHt _ IHu|Δ Γ A b B _ IH|Δ Γ t A B C _ IH HC|Δ Γ t A B _ IH HB];
    intros ρ Δ' Hρ.
  - refine (conv _ _ _ (T_Var _ _ v _ (has_ctx_subst ρ _ _ _ Hv)) eq_refl _ eq_refl); names; same_form.
  - refine (conv _ _ _ (T_Abs _ _ (subst ρ A) (tsubst ρ b) (subst ρ B) _) eq_refl _ _); [|cbn; names; same_form..].
    intros x; refine (conv _ _ _ (IH x ρ Δ' Hρ) _ _ eq_refl); names; same_form.
  - refine (conv _ _ _ (T_App _ _ _ _ (subst ρ A) _ (IHt _ _ Hρ) (IHu _ _ Hρ)) eq_refl _ eq_refl); cbn; names; same_form.
  - refine (conv _ _ _ (T_TAbs _ _ (subst ρ A) (tsubst (lift ρ) b) (subst (lift ρ) B) _) eq_refl _ _); [|cbn; names; same_form..].
    intros x; refine (conv _ _ _ (IH x ⟦ x | R \ x | R[ρ] ⟧ (tcons Δ' x (subst ρ A)) _) _ _ _); names; first [assumption|same_form].
  - refine (conv _ _ _ (T_TApp _ _ _ (subst ρ A) (subst (lift ρ) B) (subst ρ C) _ (sub_subst HC _ _ Hρ)) eq_refl _ _);
      [refine (conv _ _ _ (IH _ _ Hρ) eq_refl eq_refl _)|..]; cbn; names; same_form.
  - apply (T_Sub _ _ _ (subst ρ A)); [apply IH, Hρ|apply (sub_subst HB _ _ Hρ)].
Qed.

Theorem substitution {Δ} Γ t A : Δ ;; Γ ⊢ t ~ A ->
  forall (σ : sub 0 0 0) Γ', σ ∷ Γ ⇒[typesk Δ] Γ' -> Δ ;; Γ' ⊢ subst σ t ~ A.
Proof.
  induction 1 as [Δ Γ v A Hv|Δ Γ A b B _ IH|Δ Γ t u A B _ IHt _ IHu|Δ Γ A b B _ IH|Δ Γ t A B C _ IH HC|Δ Γ t A B _ IH HB];
    intros σ Γ' Hσ.
  - exact (Hσ v A Hv).
  - cbn; apply T_Abs; intros x.
    refine (conv _ _ _ (IH x ⟦ x | R \ x | R[σ] ⟧ (Γ' & x ~ A)%ctx _) eq_refl _ eq_refl); names; first [assumption|same_form].
  - cbn; apply (T_App _ _ _ _ A); [apply IHt|apply IHu]; exact Hσ.
  - cbn; apply T_TAbs; intros x.
    refine (conv _ _ _ (IH x _ _ (crel_tsub (typesk Δ) (typesk (tcons Δ x A)) σ Γ Γ' ⟦ \ x as _ ⟧ _ Hσ)) eq_refl _ eq_refl).
    + intros t A' H; apply (tsubstitution _ _ _ H); names.
    + names; same_form.
  - cbn; apply (T_TApp _ _ _ A); [apply IH, Hσ|exact HC].
  - apply (T_Sub _ _ _ A); [apply IH, Hσ|exact HB].
Qed.

(** ** Evaluation *)

Definition value (t : tm 0 0) : Prop := match t with abs _ _ | tabs _ _ => True | _ => False end.

Inductive step : tm 0 0 -> tm 0 0 -> Prop :=
| E_AppAbs A b u : step (app (abs A b) u) (subst ⟦ · := u ⟧ b)
| E_TAppTAbs A b C : step (tapp (tabs A b) C) (tsubst ⟦ · := C ⟧ b)
| E_App1 t t' u : step t t' -> step (app t u) (app t' u)
| E_App2 v u u' : value v -> step u u' -> step (app v u) (app v u')
| E_TApp t t' C : step t t' -> step (tapp t C) (tapp t' C).

(** ** Inversion *)

Lemma abs_inv {Δ Γ t T A B} : Δ ;; Γ ⊢ t ~ T -> value t -> Δ ⊢ T <: arr A B ->
  exists S1 b S2, t = abs S1 b /\ Δ ⊢ A <: S1 /\ (forall x, Δ ;; Γ & x ~ S1 ⊢ subst ⟦ · \ x ⟧ b ~ S2) /\ Δ ⊢ S2 <: B.
Proof.
  intros H; revert A B; induction H as [|Δ Γ S1 b S2 Hb| |Δ Γ S1 b S2 _ _| |Δ Γ t T0 T _ IH HT]; intros X Y Hv HS; try contradiction.
  - destruct (sub_inv_arr HS) as [E|[A' [B' [E [HA HB] ] ] ] ]; [discriminate|injection E as <- <-].
    exists S1, b, S2; split; [reflexivity|split; [exact HA|split; [exact Hb|exact HB] ] ].
  - destruct (sub_inv_all HS) as [E|[A' [B' [E _] ] ] ]; discriminate.
  - exact (IH _ _ Hv (sub_trans HT HS)).
Qed.

Lemma tabs_inv {Δ Γ t T A B} : Δ ;; Γ ⊢ t ~ T -> value t -> Δ ⊢ T <: all A B ->
  exists S1 b S2, t = tabs S1 b /\ Δ ⊢ A <: S1 /\
    (forall x, tcons Δ x S1 ;; ctx_subst ⟦ \ x as _ ⟧ Γ ⊢ tsubst ⟦ · \ x ⟧ b ~ subst ⟦ · \ x ⟧ S2) /\
    (forall x, tcons Δ x A ⊢ subst ⟦ · \ x ⟧ S2 <: subst ⟦ · \ x ⟧ B).
Proof.
  intros H; revert A B; induction H as [|Δ Γ S1 b S2 _| |Δ Γ S1 b S2 Hb| |Δ Γ t T0 T _ IH HT]; intros X Y Hv HS; try contradiction.
  - destruct (sub_inv_arr HS) as [E|[A' [B' [E _] ] ] ]; discriminate.
  - destruct (sub_inv_all HS) as [E|[A' [B' [E [HA HB] ] ] ] ]; [discriminate|injection E as <- <-].
    exists S1, b, S2; split; [reflexivity|split; [exact HA|split; [exact Hb|exact HB] ] ].
  - exact (IH _ _ Hv (sub_trans HT HS)).
Qed.

(** ** Progress and preservation *)

Theorem progress {Δ t T} : Δ ;; ∅ ⊢ t ~ T -> value t \/ exists t', step t t'.
Proof.
  intros H; remember ∅%ctx as Γ eqn:EΓ.
  induction H as [Δ Γ v A Hv|Δ Γ A b B _|Δ Γ t u A B Ht IHt Hu IHu|Δ Γ A b B _|Δ Γ t A B C Ht IH HC|Δ Γ t A B _ IH _]; subst.
  - contradiction (has_empty v A Hv).
  - left; exact I.
  - right; destruct (IHt eq_refl) as [Hvt|[t' Hs] ]; [|exists (app t' u); apply E_App1, Hs].
    destruct (abs_inv Ht Hvt (sub_refl _ _)) as [S1 [b [S2 [-> _] ] ] ].
    exists (subst ⟦ · := u ⟧ b); apply E_AppAbs.
  - left; exact I.
  - right; destruct (IH eq_refl) as [Hvt|[t' Hs] ]; [|exists (tapp t' C); apply E_TApp, Hs].
    destruct (tabs_inv Ht Hvt (sub_refl _ _)) as [S1 [b [S2 [-> _] ] ] ].
    exists (tsubst ⟦ · := C ⟧ b); apply E_TAppTAbs.
  - exact (IH eq_refl).
Qed.

Theorem preservation {Δ Γ t T} : Δ ;; Γ ⊢ t ~ T -> forall t', step t t' -> Δ ;; Γ ⊢ t' ~ T.
Proof.
  induction 1 as [Δ Γ v A Hv|Δ Γ A b B _|Δ Γ t u A B Ht IHt Hu IHu|Δ Γ A b B _|Δ Γ t A B C Ht IH HC|Δ Γ t A B _ IH HB];
    intros t' Hs; [inversion Hs|inversion Hs| |inversion Hs| |exact (T_Sub _ _ _ _ _ (IH _ Hs) HB)].
  - inversion Hs as [A9 b9 u9| |t9 t9' u9 Hs'|v9 u9 u' Hvt Hs'|]; subst.
    + destruct (abs_inv Ht I (sub_refl _ _)) as [S1 [b' [S2 [E [HA [Hb HB] ] ] ] ] ]; injection E as -> ->.
      apply (T_Sub _ _ _ S2 _); [|exact HB].
      generalize (Hb "x"%string); generalize "x"%string; intros x Hx.
      refine (conv _ _ _ (substitution _ _ _ Hx ⟦ x := u ⟧ Γ _) eq_refl _ eq_refl);
        names; first [exact (T_Sub _ _ _ _ _ Hu HA)|same_form].
    + apply (T_App _ _ _ _ A); [apply IHt, Hs'|exact Hu].
    + apply (T_App _ _ _ _ A); [exact Ht|apply IHu, Hs'].
  - inversion Hs as [|A9 b9 C9| | |t9 t9' C9 Hs']; subst.
    + destruct (tabs_inv Ht I (sub_refl _ _)) as [S1 [b' [S2 [E [HA [Hb HB] ] ] ] ] ]; injection E as -> ->.
      generalize (Hb "x"%string) (HB "x"%string); generalize "x"%string; intros x Hx HxB.
      apply (T_Sub _ _ _ (subst ⟦ · := C ⟧ S2) _).
      * refine (conv _ _ _ (tsubstitution _ _ _ Hx ⟦ x := C ⟧ Δ _) _ _ _); names; first [exact (sub_trans HC HA)|same_form].
      * refine (sconv _ _ (sub_subst HxB ⟦ x := C ⟧ Δ _) _ _); names; first [exact HC|same_form].
    + apply (T_TApp _ _ _ A); [apply IH, Hs'|exact HC].
Qed.
