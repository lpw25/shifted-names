(** * Quantitative type theory: a second judgement at usage 0

    A small λΠ-calculus with usages (Atkey's QTT), over [{0, 1, ω}]: a
    function type [pi r A B] records how its argument is used.  Two
    judgements on the same telescopes ([Tele.v]):

    - [types0 Γ t A], typing at usage [0]: the dependent calculus of
      [LambdaPi.v], where every variable is available;
    - [types Γ u t A], typing at the usages [u] ([Usage.v]), whose types
      are checked by [types0]: a type mentions its variables at usage
      [0].  Its application rule states its usages as a rule
      description ([psem], [u ≤ u₁ + r · u₂]).

    Typing at usages implies typing at [0] ([erase]).  The traversal is
    proved once for any judgement with a kit, over environments on
    telescopes whose look-up is at related usages ([tenv]); it gives
    renaming, weakening, the substitution lemma, instantiation and the
    β-rule preserving types.  In the traversal, a rule's usages are
    pushed through the environment's linear map by [psem_lin], and the
    binder's type substituted by the environment at usage [0], which
    exists by the fifth law ([tenv_erase]). *)

From Stdlib Require Import List String StrictProp.
From ShiftedNames.Core Require Import Label Var Adjustment Scoped Indexed Syntax Names GPMap NamesLaws Tele
  Context Single SingleLaws SingleSubst SingleNamesLaws SingleNames Renaming TeleRel Usage.
From ShiftedNames.Core Require TeleNorm UsageNorm.
From ShiftedNames.Tests Require Import SameForm.
Import ListNotations.

Inductive tm (N : nat) : Type :=
| tvar (v : var N)
| star
| pi (r : lin3) (A : tm N) (B : tm (S N))
| lam (A : tm N) (b : tm (S N))
| app (t s : tm N).

Arguments tvar {N} v.
Arguments star {N}.
Arguments pi {N} r A B.
Arguments lam {N} A b.
Arguments app {N} t s.

Definition tm_s : fam 1 := Fam [0] tm.
Definition q_sig : syntax 1 := [tm_s].

Fixpoint kl [g K L] (f : sub q_sig 0 g K L) (t : tm @ K) : tm (first L) :=
  match t with
  | tvar v => at_var 0 f tvar v
  | star => star
  | pi r A B => pi r (kl f A) (kl (up 0 f) B)
  | lam A b => lam (kl f A) (kl (up 0 f) b)
  | app t s => app (kl f t) (kl f s)
  end.

Definition qS := Syn q_sig kl (@tvar).

Lemma q_laws : Lawful qS.
Proof. lawful. Qed.

Abbreviation sub N M := (adj tm N M).

#[export] Instance tm_subst : Subst tm _ := lawful_subst q_laws.

Abbreviation qtele := (tele (T := tm)).
Abbreviation quse := (use (R := lin3)).

(** ** Typing at usage [0] *)

Inductive types0 (Γ : qtele) : tm 0 -> tm 0 -> Prop :=
| Z_VAR (v : var 0) A : thas Γ v A -> types0 Γ (tvar v) A
| Z_STAR : types0 Γ star star
| Z_PI r A B : types0 Γ A star -> (forall x, types0 (tcons Γ x A) (subst ⟦ · \ x ⟧ B) star) -> types0 Γ (pi r A B) star
| Z_LAM A b r B : types0 Γ A star -> (forall x, types0 (tcons Γ x A) (subst ⟦ · \ x ⟧ b) (subst ⟦ · \ x ⟧ B)) ->
    types0 Γ (lam A b) (pi r A B)
| Z_APP t s r A B : types0 Γ t (pi r A B) -> types0 Γ s A -> types0 Γ (app t s) (subst ⟦ · := s ⟧ B).

Lemma conv0 {Γ t A} t' A' : types0 Γ t A -> t = t' -> A = A' -> types0 Γ t' A'.
Proof. intros H <- <-; exact H. Qed.

(** As in [LambdaPi.v]: along a [P]-substitution, for a kit whose terms
    are typed. *)
Theorem typing0_along P {K : TKit P} : (forall Δ t A, P Δ t A -> types0 Δ t A) -> tstable_along types0 P types0.
Proof.
  intros HP Γ t A H.
  induction H as [Γ v A Hv|Γ|Γ r A B _ IHA _ IH|Γ A b r B _ IHA _ IH|Γ t s r A B _ IHt _ IHs]; intros σ Δ Hσ.
  - exact (HP _ _ _ (Hσ v A Hv)).
  - cbn; constructor.
  - cbn; constructor; [apply (IHA _ _ Hσ)|intros x].
    refine (conv0 _ _ (IH x ⟦ x | R \ x | R[σ] ⟧ (tcons Δ x (subst σ A)) _) _ _); cbn; names; first [assumption|same_form].
  - cbn; constructor; [apply (IHA _ _ Hσ)|intros x].
    refine (conv0 _ _ (IH x ⟦ x | R \ x | R[σ] ⟧ (tcons Δ x (subst σ A)) _) _ _); names; first [assumption|same_form].
  - pose proof (IHt _ _ Hσ) as Ht; cbn in Ht.
    refine (conv0 _ _ (Z_APP _ _ _ _ _ _ Ht (IHs _ _ Hσ)) _ _); cbn; names; same_form.
Qed.

Theorem renaming0 {Γ t A} :
  types0 Γ t A -> forall (σ : sub 0 0) Δ, trel tis_var σ Γ Δ -> types0 Δ (subst σ t) (subst σ A).
Proof. apply typing0_along; [exact _|intros D t' B [w [-> Hw] ]; constructor; exact Hw]. Qed.

#[local] Instance types0_kit : TKit types0 := tkit_of_ren types0 Z_VAR (@renaming0).

Theorem substitution0 {Γ t A} :
  types0 Γ t A -> forall (σ : sub 0 0) Δ, trel types0 σ Γ Δ -> types0 Δ (subst σ t) (subst σ A).
Proof. apply typing0_along; [exact _|exact (fun _ _ _ H => H)]. Qed.

(** ** Typing at usages

    The types are checked at usage [0]; the application's usages are
    described as [u ≤ u₁ + r · u₂]. *)

Abbreviation app_usage r := (pstar (pv 0) (pscale r (pv 1))).

Inductive types (Γ : qtele) : quse -> tm 0 -> tm 0 -> Prop :=
| VAR u (v : var 0) A : thas Γ v A -> ule u (udelta v) -> types Γ u (tvar v) A
| LAM u A b r B : types0 Γ A star ->
    (forall x, types (tcons Γ x A) (ucons u x r) (subst ⟦ · \ x ⟧ b) (subst ⟦ · \ x ⟧ B)) ->
    types Γ u (lam A b) (pi r A B)
| APP u u1 u2 t s r A B : psem (app_usage r) [u1; u2] u -> types Γ u1 t (pi r A B) -> types Γ u2 s A ->
    types Γ u (app t s) (subst ⟦ · := s ⟧ B).

Lemma conv {Γ u t A} t' A' : types Γ u t A -> t = t' -> A = A' -> types Γ u t' A'.
Proof. intros H <- <-; exact H. Qed.

(** Typing at usages is typing at [0], the usages forgotten. *)
Theorem erase {Γ u t A} : types Γ u t A -> types0 Γ t A.
Proof.
  induction 1 as [Γ u v A Hv _|Γ u A b r B HA _ IH|Γ u u1 u2 t s r A B _ _ IHt _ IHs].
  - apply Z_VAR, Hv.
  - apply Z_LAM; [exact HA|exact IH].
  - eapply Z_APP; [exact IHt|exact IHs].
Qed.

Theorem subusage {Γ u' t A} : types Γ u' t A -> forall u, ule u u' -> types Γ u t A.
Proof.
  induction 1 as [Γ u' v A Hv Hu|Γ u' A b r B HA _ IH|Γ u' u1 u2 t s r A B Hu Ht _ Hs _]; intros u Hle.
  - apply VAR; [exact Hv|eapply ule_trans; eassumption].
  - apply LAM; [exact HA|intros x; apply IH, ule_ucons; [exact Hle|apply rle_refl]].
  - apply (APP _ u u1 u2 t s r A B); [exact (psem_sub _ _ _ _ Hle Hu)|exact Ht|exact Hs].
Qed.

(** ** Environments on telescopes, with usages

    As [Usage.env], on a telescope: the look-up at every pair the
    linear map relates, the entry's value substituted too.  A judgement's
    kit asks, besides [Usage.kit]'s, that its terms be typed at [0]. *)

Definition tenv (P : qtele -> quse -> tm 0 -> tm 0 -> Prop) (σ : sub 0 0) (Ψ : lin (R := lin3)) (Γ Δ : qtele) : Prop :=
  forall v A, thas Γ v A -> forall u w, lrel Ψ u w -> ule u (udelta v) -> P Δ w (subst σ (tvar v)) (subst σ A).

Record ukit (P : qtele -> quse -> tm 0 -> tm 0 -> Prop) : Prop := {
  uk_psh : forall Δ w w' t A, ule w w' -> P Δ w' t A -> P Δ w t A;
  uk_vr : forall Δ v A, thas Δ v A -> P Δ (udelta v) (tvar v) A;
  uk_wk : forall Δ w t A y B, P Δ w t A -> P (tcons Δ y B) (ucons w y rzero) (subst ⟦ \ y as _ ⟧ t) (subst ⟦ \ y as _ ⟧ A);
  uk_erase : forall Δ w t A, P Δ w t A -> types0 Δ t A }.

Lemma pconv {P : qtele -> quse -> tm 0 -> tm 0 -> Prop} {Δ w t A} t' A' : P Δ w t A -> t = t' -> A = A' -> P Δ w t' A'.
Proof. intros H <- <-; exact H. Qed.

(** At usage [0]: each variable's substitute at the greatest usage
    related to its basis vector, its usage forgotten. *)
Lemma tenv_erase P σ Ψ Γ Δ : ukit P -> lgreatest Ψ -> tenv P σ Ψ Γ Δ -> trel types0 σ Γ Δ.
Proof.
  intros K HΨ H v A Hv; destruct (HΨ (udelta v)) as [w [Hw _]].
  exact (uk_erase _ K _ _ _ _ (H v A Hv _ w Hw (ule_refl _))).
Qed.

Lemma tenv_under P σ Ψ Γ Δ x y A :
  ukit P -> tenv P σ Ψ Γ Δ -> tenv P ⟦ x | Γ \ y | Γ[σ] ⟧ (lunder x y Ψ) (tcons Γ x A) (tcons Δ y (subst σ A)).
Proof.
  intros K H v B Hv u w [H1 H2] Hu.
  destruct (thas_cons_cases _ _ _ _ _ Hv) as [[-> ->]|[v' [B' [-> [Hv' ->]]]]].
  - refine (pconv _ _ (uk_psh _ K _ w (udelta (fvar y 0)) _ _ _ (uk_vr _ K _ _ _ (thas_here Δ y (subst σ A)))) _ _);
      [|names; same_form..].
    rewrite udelta_here; apply (ule_ucons_iff _ _ y); rewrite utail_ucons, uhead_ucons; split.
    + eapply lin_zero; [|exact H1]; rewrite <- (utail_udelta_here x); apply ule_utail, Hu.
    + eapply rle_trans; [exact H2|]; rewrite <- (uhead_udelta_here x); apply Hu.
  - assert (Hw : ule (utail x u) (udelta v')) by (rewrite <- (utail_udelta_shift x v'); apply ule_utail, Hu).
    rewrite <- (sub_tv_rename _ _ _ (apply_var_weaken x v')).
    refine (pconv _ _ (uk_psh _ K _ w (ucons (utail y w) y rzero) _ _ _ (uk_wk _ K _ _ _ _ y (subst σ A) (H v' B' Hv' _ _ H1 Hw))) _ _);
      [|names; same_form..].
    apply (ule_ucons_iff _ _ y); rewrite utail_ucons, uhead_ucons; split; [apply ule_refl|].
    eapply rle_trans; [exact H2|]; rewrite <- (uhead_udelta_shift x v'); apply Hu.
Qed.

Lemma tenv_single P Γ x A p s : ukit P -> P Γ p s A -> tenv P ⟦ x := s ⟧ (lsingle x p) (tcons Γ x A) Γ.
Proof.
  intros K Hs v B Hv u w Hw Hu.
  destruct (thas_cons_cases _ _ _ _ _ Hv) as [[-> ->]|[v' [B' [-> [Hv' ->]]]]].
  - refine (pconv _ _ (uk_psh _ K _ w p _ _ _ Hs) _ _); [|names; same_form..].
    eapply ule_trans; [exact Hw|].
    apply (ule_trans _ (uadd uzero (uscale rone p))); [|rewrite uadd_zero_l, uscale_one; apply ule_refl].
    apply ule_add; [rewrite <- (utail_udelta_here x); apply ule_utail, Hu|].
    apply ule_scale; [rewrite <- (uhead_udelta_here x); apply Hu|apply ule_refl].
  - rewrite <- (sub_tv_rename _ _ _ (apply_var_weaken x v')).
    refine (pconv _ _ (uk_psh _ K _ w (udelta v') _ _ _ (uk_vr _ K _ _ _ Hv')) _ _); [|names; same_form..].
    eapply ule_trans; [exact Hw|].
    apply (ule_trans _ (uadd (udelta v') (uscale rzero p))); [|rewrite uscale_zero, uadd_zero_r; apply ule_refl].
    apply ule_add; [rewrite <- (utail_udelta_shift x v'); apply ule_utail, Hu|].
    apply ule_scale; [rewrite <- (uhead_udelta_shift x v'); apply Hu|apply ule_refl].
Qed.

(** ** The traversal *)

Section Traverse.

Variable P : qtele -> quse -> tm 0 -> tm 0 -> Prop.
Hypothesis K : ukit P.
Hypothesis HP : forall Δ w t A, P Δ w t A -> types Δ w t A.

Theorem traverse {Γ u t A} :
  types Γ u t A -> forall (σ : sub 0 0) Ψ Δ w, lgreatest Ψ -> tenv P σ Ψ Γ Δ -> lrel Ψ u w ->
  types Δ w (subst σ t) (subst σ A).
Proof.
  induction 1 as [Γ u v A Hv Hu|Γ u A b r B HA _ IH|Γ u u1 u2 t s r A B Hu _ IHt _ IHs];
    intros σ Ψ Δ w HΨ Hσ Hw.
  - apply HP, (Hσ v A Hv u w Hw Hu).
  - cbn; constructor; [exact (substitution0 HA σ Δ (tenv_erase P σ Ψ Γ Δ K HΨ Hσ))|intros x].
    refine (conv _ _ (IH x ⟦ x | R \ x | R[σ] ⟧ (lunder x x Ψ) (tcons Δ x (subst σ A)) (ucons w x r)
                       (lgreatest_lunder x x Ψ HΨ) (tenv_under P σ Ψ Γ Δ x x A K Hσ) _) _ _);
      [names; exact Hw|names; same_form..].
  - destruct (psem_lin Ψ _ _ _ _ HΨ Hu Hw) as [b [Hb Hu']].
    inversion Hb as [|? w1 ? b1 H1 Hb1]; subst; inversion Hb1 as [|? w2 ? b2 H2 Hb2]; subst; inversion Hb2; subst.
    pose proof (IHt σ Ψ Δ w1 HΨ Hσ H1) as Ht; cbn in Ht.
    refine (conv _ _ (APP _ _ _ _ _ _ _ _ _ Hu' Ht (IHs σ Ψ Δ w2 HΨ Hσ H2)) _ _); cbn; names; same_form.
Qed.

End Traverse.

(** ** Renaming, weakening, substitution *)

(** A variable of [Δ] with the value, used at most once. *)
Definition uvar (Δ : qtele) (w : quse) (t : tm 0) (A : tm 0) : Prop :=
  exists y, t = tvar y /\ thas Δ y A /\ ule w (udelta y).

Lemma uvar_kit : ukit uvar.
Proof.
  constructor.
  - intros Δ w w' t A Hw [y [-> [Hy Hr]]]; exists y; split; [reflexivity|split; [exact Hy|eapply ule_trans; eassumption]].
  - intros Δ v A Hv; exists v; split; [reflexivity|split; [exact Hv|apply ule_refl]].
  - intros Δ w t A y B [z [-> [Hz Hr]]]; exists (vshift_free y z); split; [apply sub_tv_rename, apply_var_weaken|].
    split; [apply thas_shift, Hz|rewrite udelta_shift; apply ule_ucons; [exact Hr|apply rle_refl]].
  - intros Δ w t A [y [-> [Hy _]]]; apply Z_VAR, Hy.
Qed.

Corollary renaming {Γ u t A} :
  types Γ u t A -> forall (σ : sub 0 0) Ψ Δ w, lgreatest Ψ -> tenv uvar σ Ψ Γ Δ -> lrel Ψ u w ->
  types Δ w (subst σ t) (subst σ A).
Proof.
  apply traverse; [apply uvar_kit|].
  intros Δ' w' t' C [y [-> [Hy Hw]]]; apply VAR; assumption.
Qed.

(** Weakening, by a [y] used [0]. *)
Lemma tenv_weaken Γ y B : tenv uvar ⟦ \ y as _ ⟧ (lwk y) Γ (tcons Γ y B).
Proof.
  intros v A Hv u w Hw Hu; exists (vshift_free y v); split; [apply sub_tv_rename, apply_var_weaken|split; [apply thas_shift, Hv|]].
  eapply ule_trans; [exact Hw|]; rewrite udelta_shift; apply ule_ucons; [exact Hu|apply rle_refl].
Qed.

Corollary weakening {Γ u t A} y B :
  types Γ u t A -> types (tcons Γ y B) (ucons u y rzero) (subst ⟦ \ y as _ ⟧ t) (subst ⟦ \ y as _ ⟧ A).
Proof. intros H; apply (renaming H _ (lwk y)); [apply lgreatest_lwk|apply tenv_weaken|names]. Qed.

Lemma types_kit : ukit types.
Proof.
  constructor.
  - intros Δ w w' t A Hw H; exact (subusage H w Hw).
  - intros Δ v A Hv; apply VAR; [exact Hv|apply ule_refl].
  - intros Δ w t A y B H; exact (weakening y B H).
  - intros Δ w t A H; exact (erase H).
Qed.

Corollary substitution {Γ u t A} :
  types Γ u t A -> forall (σ : sub 0 0) Ψ Δ w, lgreatest Ψ -> tenv types σ Ψ Γ Δ -> lrel Ψ u w ->
  types Δ w (subst σ t) (subst σ A).
Proof. apply traverse; [apply types_kit|intros; assumption]. Qed.

(** Instantiating [x], used [r], by a term used [p]: [u + r · p]. *)
Corollary instantiate {Γ u p b s A B} x r :
  types (tcons Γ x A) (ucons u x r) b B -> types Γ p s A ->
  types Γ (uadd u (uscale r p)) (subst ⟦ x := s ⟧ b) (subst ⟦ x := s ⟧ B).
Proof.
  intros Hb Hs; apply (substitution Hb _ (lsingle x p) Γ);
    [apply lgreatest_lsingle|exact (tenv_single types Γ x A p s types_kit Hs)|names].
Qed.

(** ** Reduction preserves typing *)

Theorem beta_preserve {Γ u A b s C} : types Γ u (app (lam A b) s) C -> types Γ u (subst ⟦ · := s ⟧ b) C.
Proof.
  intros H; inversion H as [|? ? ? ? ? ? Hl|? u1 u2 ? ? r A' B Hu Hl Hs]; subst.
  inversion Hl as [|? ? ? ? ? _ Hb|]; subst.
  destruct Hu as [u1' [u2' [Hu [H1 [u2'' [H2 H3]]]]]]; cbn [nth] in H1, H3.
  apply (subusage (u' := uadd u1 (uscale r u2))).
  - refine (conv _ _ (instantiate "x"%string r (Hb "x"%string) Hs) _ _); names; same_form.
  - eapply ule_trans; [exact Hu|apply ule_add; [exact H1|eapply ule_trans; [exact H2|apply ule_scale; [apply rle_refl|exact H3]]]].
Qed.

(** ** Concrete derivations

    As in [Graded.v]: each rule at the greatest usage its premises allow
    (a variable at its basis vector, a binder at its body's usage less
    the bound variable's), a binder opened with one name (the others by
    renaming), and one [subusage] at the root. *)

Lemma subst_id {N} (t : tm N) : subst identity t = t.
Proof. exact (sl_id _ _ _ (@NamesLaws.subst_law tm _ tm_subst) _ t). Qed.

Lemma tenv_id Γ : tenv uvar identity lid Γ Γ.
Proof.
  intros v A Hv u w Hw Hu; exists v; rewrite !subst_id; split; [reflexivity|split; [exact Hv|]].
  eapply ule_trans; [exact Hw|exact Hu].
Qed.

Lemma open_any {Γ u A b r B} x :
  types (tcons Γ x A) (ucons u x r) (subst ⟦ · \ x ⟧ b) (subst ⟦ · \ x ⟧ B) ->
  forall y, types (tcons Γ y A) (ucons u y r) (subst ⟦ · \ y ⟧ b) (subst ⟦ · \ y ⟧ B).
Proof.
  intros H y.
  pose proof (renaming H _ _ (tcons Γ y (subst identity A)) (ucons u y r) (lgreatest_lunder x y lid lgreatest_lid)
                (tenv_under uvar identity lid Γ Γ x y A uvar_kit (tenv_id Γ))) as H'.
  rewrite subst_id in H'; refine (conv _ _ (H' _) _ _); names; same_form.
Qed.

Lemma gVAR {Γ} v A : thas Γ v A -> types Γ (udelta v) (tvar v) A.
Proof. intros H; apply VAR; [exact H|apply ule_refl]. Qed.

Lemma gLAM {Γ w A b r B} x :
  types0 Γ A star -> types (tcons Γ x A) w (subst ⟦ · \ x ⟧ b) (subst ⟦ · \ x ⟧ B) -> rle r (uhead x w) ->
  types Γ (utail x w) (lam A b) (pi r A B).
Proof.
  intros HA H Hr; apply LAM; [exact HA|apply (open_any x), (subusage H)].
  apply (ule_ucons_iff _ _ x); rewrite utail_ucons, uhead_ucons; split; [apply ule_refl|exact Hr].
Qed.

Lemma gAPP {Γ u1 u2 t s r A B} :
  types Γ u1 t (pi r A B) -> types Γ u2 s A -> types Γ (uadd u1 (uscale r u2)) (app t s) (subst ⟦ · := s ⟧ B).
Proof.
  intros Ht Hs; eapply APP; [|exact Ht|exact Hs].
  cbn [psem nth]; exists u1, (uscale r u2); split; [apply ule_refl|split; [apply ule_refl|exists u2; split; apply ule_refl]].
Qed.

Section Derivations.

Open Scope string_scope.

(** The polymorphic identity [λ (A :0 ★). λ (x :1 A). x]: [A] is used
    [0], though [x]'s type mentions it, since types are checked at usage
    [0]. *)
Example poly_id :
  types tempty uzero (lam star (lam (tvar bvar0) (tvar bvar0))) (pi L0 star (pi L1 (tvar bvar0) (tvar (@bvar 2 1 stt)))).
Proof.
  eapply subusage.
  - eapply (gLAM "A").
    + apply Z_STAR.
    + cbn; names; eapply (gLAM "x").
      * apply Z_VAR; names; reflexivity.
      * cbn; names; apply gVAR; names; reflexivity.
      * names.
    + names.
  - names.
Qed.

(** Not at [λ (A :1 ★). λ (x :1 A). x]: [A] is not used, and [names] leaves
    what fails, [1 ≤ 0]. *)
Example poly_id_1 :
  types tempty uzero (lam star (lam (tvar bvar0) (tvar bvar0))) (pi L1 star (pi L1 (tvar bvar0) (tvar (@bvar 2 1 stt)))).
Proof.
  eapply subusage.
  - eapply (gLAM "A").
    + apply Z_STAR.
    + cbn; names; eapply (gLAM "x").
      * apply Z_VAR; names; reflexivity.
      * cbn; names; apply gVAR; names; reflexivity.
      * names.
    + names.
      lazymatch goal with |- rle L1 rzero => idtac end.
Abort.

End Derivations.
