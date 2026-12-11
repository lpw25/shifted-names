(** * A dependent type theory with conversion

    [LambdaPi.v]'s λΠ-calculus with [star : star] and a conversion rule,
    for the metatheory that needs [⊢ Γ]:
    - parallel reduction on terms of any scope, its substitution lemma
      along two substitutions related pointwise ([ScopedRel]), the
      complete development, confluence, Church–Rosser and Π-injectivity;
    - typing on telescopes, with renaming, weakening, substitution and
      instantiation as in [LambdaPi.v], and context conversion;
    - [wf Γ], well-formed telescopes ([TeleRel.twf]), validity and
      subject reduction. *)

From Stdlib Require Import Arith List Lia Bool StrictProp String Relations.
From ShiftedNames.Core Require Import Label Var Adjustment Scoped Indexed Syntax Names GPMap NamesLaws Tele
  Single SingleLaws SingleSubst SingleNamesLaws SingleNames TeleRel Renaming ScopedRel.
From ShiftedNames.Core Require TeleNorm.
From ShiftedNames.Tests Require Import SameForm.
Import ListNotations.

Inductive tm (N : nat) : Type :=
| tvar (v : var N)
| star
| pi (A : tm N) (B : tm (S N))
| lam (A : tm N) (b : tm (S N))
| app (t u : tm N).

Arguments tvar {N} v.
Arguments star {N}.
Arguments pi {N} A B.
Arguments lam {N} A b.
Arguments app {N} t u.

Definition tm_s : fam 1 := Fam [0] tm.
Definition dtt_sig : syntax 1 := [tm_s].

Fixpoint kl [g K L] (f : sub dtt_sig 0 g K L) (t : tm @ K) : tm (first L) :=
  match t with
  | tvar v => at_var 0 f tvar v
  | star => star
  | pi A B => pi (kl f A) (kl (up 0 f) B)
  | lam A b => lam (kl f A) (kl (up 0 f) b)
  | app t u => app (kl f t) (kl f u)
  end.

Definition dttS := Syn dtt_sig kl (@tvar).

Lemma dtt_laws : Lawful dttS.
Proof. lawful. Qed.

Abbreviation sub N M := (adj tm N M).

#[export] Instance tm_subst : Subst tm _ := lawful_subst dtt_laws.

(** ** Parallel reduction *)

Inductive par (N : nat) : tm N -> tm N -> Prop :=
| par_var v : par N (tvar v) (tvar v)
| par_star : par N star star
| par_pi A A' B B' : par N A A' -> par (S N) B B' -> par N (pi A B) (pi A' B')
| par_lam A A' b b' : par N A A' -> par (S N) b b' -> par N (lam A b) (lam A' b')
| par_app t t' u u' : par N t t' -> par N u u' -> par N (app t u) (app t' u')
| par_beta A b b' u u' : par (S N) b b' -> par N u u' -> par N (app (lam A b) u) (subst ⟦ · := u' ⟧ b').

Arguments par {N} t u.

Lemma par_refl {N} (t : tm N) : par t t.
Proof. induction t; constructor; assumption. Qed.

Lemma par_eq {N} {t u : tm N} u' : par t u -> u = u' -> par t u'.
Proof. intros H <-; exact H. Qed.

Lemma par_rename {N} {t t' : tm N} : par t t' -> forall M (r : renaming N M), par (subst (to_adj r) t) (subst (to_adj r) t').
Proof.
  induction 1 as [N v|N|N A A' B B' _ IHA _ IHB|N A A' b b' _ IHA _ IHb|N t t' u u' _ IHt _ IHu|N A b b' u u' _ IHb _ IHu];
    intros M r.
  - rewrite <- !rename_def, rename_var; constructor.
  - cbn; constructor.
  - pose proof (IHB _ (rn_lift r)) as H; rewrite to_adj_lift in H.
    cbn; names; apply par_pi; [apply IHA|exact H].
  - pose proof (IHb _ (rn_lift r)) as H; rewrite to_adj_lift in H.
    cbn; names; apply par_lam; [apply IHA|exact H].
  - cbn; names; apply par_app; [apply IHt|apply IHu].
  - pose proof (IHb _ (rn_lift r)) as H; rewrite to_adj_lift in H.
    cbn; names; refine (par_eq _ (par_beta _ _ _ _ _ _ H (IHu _ r)) _); names; same_form.
Qed.

(** Substitutions related pointwise by parallel reduction ([ScopedRel]). *)
Abbreviation spar := (@srel tm _ tm_subst (@par)).

Lemma par_var_refl : rvar_refl (tv := @tvar) (@par).
Proof. intros K v; apply par_refl. Qed.

Lemma par_wk : rwk_stable (Sb := tm_subst) (@par).
Proof. intros K t u H; pose proof (par_rename H _ rn_weaken_bound) as H'; rewrite to_adj_weaken_bound in H'; exact H'. Qed.

Lemma spar_lift {N M} (σ τ : sub N M) : spar σ τ -> spar (lift σ) (lift τ).
Proof. apply srel_lift; [apply par_var_refl|apply par_wk]. Qed.

Lemma spar_refl {N M} (σ : sub N M) : spar σ σ.
Proof. apply srel_refl, par_refl. Qed.

Theorem par_subst {N} {t t' : tm N} : par t t' -> forall M (σ τ : sub N M), spar σ τ -> par (subst σ t) (subst τ t').
Proof.
  induction 1 as [N v|N|N A A' B B' _ IHA _ IHB|N A A' b b' _ IHA _ IHb|N t t' u u' _ IHt _ IHu|N A b b' u u' _ IHb _ IHu];
    intros M σ τ H.
  - apply H.
  - cbn; constructor.
  - cbn; names; apply par_pi; [apply IHA, H|apply IHB, spar_lift, H].
  - cbn; names; apply par_lam; [apply IHA, H|apply IHb, spar_lift, H].
  - cbn; names; apply par_app; [apply IHt, H|apply IHu, H].
  - pose proof (IHb _ _ _ (spar_lift _ _ H)) as Hb.
    cbn; names; refine (par_eq _ (par_beta _ _ _ _ _ _ Hb (IHu _ _ _ H)) _); names; same_form.
Qed.

Corollary par_inst {N} {b b' : tm (S N)} {u u'} : par b b' -> par u u' -> par (subst ⟦ · := u ⟧ b) (subst ⟦ · := u' ⟧ b').
Proof. intros Hb Hu; apply (par_subst Hb), srel_single; [apply par_var_refl|exact Hu]. Qed.

(** ** Confluence, by the complete development *)

Fixpoint rho {N} (t : tm N) : tm N :=
  match t with
  | tvar v => tvar v
  | star => star
  | pi A B => pi (rho A) (rho B)
  | lam A b => lam (rho A) (rho b)
  | app (lam A b) u => subst ⟦ · := (rho u) ⟧ (rho b)
  | app t u => app (rho t) (rho u)
  end.

Lemma par_lam_inv {N} {A : tm N} {b t} : par (lam A b) t -> exists A' b', t = lam A' b' /\ par A A' /\ par b b'.
Proof. intros H; inversion H; subst; eauto. Qed.

Lemma par_pi_inv {N} {A : tm N} {B t} : par (pi A B) t -> exists A' B', t = pi A' B' /\ par A A' /\ par B B'.
Proof. intros H; inversion H; subst; eauto. Qed.

Theorem par_triangle {N} {t t' : tm N} : par t t' -> par t' (rho t).
Proof.
  induction 1 as [N v|N|N A A' B B' _ IHA _ IHB|N A A' b b' _ IHA _ IHb|N t t' u u' Ht IHt _ IHu|N A b b' u u' _ IHb _ IHu].
  - constructor.
  - constructor.
  - constructor; assumption.
  - constructor; assumption.
  - destruct t; cbn [rho] in *; try (constructor; assumption).
    destruct (par_lam_inv Ht) as [A' [b' [-> [_ _]]]].
    destruct (par_lam_inv IHt) as [A'' [b'' [E [_ Hb]]]]; injection E as <- <-.
    constructor; assumption.
  - cbn [rho]; apply par_inst; assumption.
Qed.

Inductive red {N} : tm N -> tm N -> Prop :=
| red_refl t : red t t
| red_step t u w : par t u -> red u w -> red t w.

Lemma red_trans {N} {t u w : tm N} : red t u -> red u w -> red t w.
Proof. induction 1; intros; [assumption|econstructor; eauto]. Qed.

Lemma red_one {N} {t u : tm N} : par t u -> red t u.
Proof. intros H; econstructor; [exact H|constructor]. Qed.

Lemma strip {N} {u v : tm N} : red u v -> forall t, par u t -> exists z, par v z /\ red t z.
Proof.
  induction 1 as [u|u u1 v H1 _ IH]; intros t Ht.
  - exists t; split; [exact Ht|constructor].
  - destruct (IH (rho u) (par_triangle H1)) as [z [Hz Hr]].
    exists z; split; [exact Hz|econstructor; [exact (par_triangle Ht)|exact Hr]].
Qed.

Theorem confluence {N} {t u v : tm N} : red t u -> red t v -> exists w, red u w /\ red v w.
Proof.
  intros Hu; revert v; induction Hu as [t|t t1 u H1 _ IH]; intros v Hv.
  - exists v; split; [exact Hv|constructor].
  - destruct (strip Hv t1 H1) as [z [Hz Hr]].
    destruct (IH z Hr) as [w [Hw1 Hw2]].
    exists w; split; [exact Hw1|econstructor; [exact Hz|exact Hw2]].
Qed.

(** ** Conversion *)

Inductive conv {N} : tm N -> tm N -> Prop :=
| conv_refl t : conv t t
| conv_fwd t u w : par t u -> conv u w -> conv t w
| conv_bwd t u w : par u t -> conv u w -> conv t w.

Lemma conv_trans {N} {t u w : tm N} : conv t u -> conv u w -> conv t w.
Proof. induction 1; intros; [assumption|eapply conv_fwd; eauto|eapply conv_bwd; eauto]. Qed.

Lemma conv_sym {N} {t u : tm N} : conv t u -> conv u t.
Proof.
  induction 1 as [t|t u w H _ IH|t u w H _ IH]; [constructor| |].
  - apply (conv_trans IH); eapply conv_bwd; [exact H|constructor].
  - apply (conv_trans IH); eapply conv_fwd; [exact H|constructor].
Qed.

Lemma red_conv {N} {t u : tm N} : red t u -> conv t u.
Proof. induction 1; [constructor|eapply conv_fwd; eauto]. Qed.

Lemma par_conv {N} {t u : tm N} : par t u -> conv t u.
Proof. intros H; apply red_conv, red_one, H. Qed.

Theorem church_rosser {N} {t u : tm N} : conv t u -> exists w, red t w /\ red u w.
Proof.
  induction 1 as [t|t u w H _ [v [H1 H2]]|t u w H _ [v [H1 H2]]].
  - exists t; split; constructor.
  - exists v; split; [econstructor; eauto|exact H2].
  - destruct (strip H1 t H) as [z [Hz Hr]].
    exists z; split; [exact Hr|apply (red_trans H2), red_one, Hz].
Qed.

(** A function preserving parallel reduction preserves conversion. *)
Lemma conv_map {N M} (f : tm N -> tm M) : (forall t u, par t u -> par (f t) (f u)) ->
  forall t u, conv t u -> conv (f t) (f u).
Proof.
  intros Hf t u; induction 1; [constructor|eapply conv_fwd; eauto|eapply conv_bwd; eauto].
Qed.

Lemma conv_subst {N M} (σ : sub N M) {t u} : conv t u -> conv (subst σ t) (subst σ u).
Proof. apply conv_map; intros; apply (par_subst H), spar_refl. Qed.

Lemma conv_pi {N} {A A' : tm N} {B B'} : conv A A' -> conv B B' -> conv (pi A B) (pi A' B').
Proof.
  intros HA HB; apply (conv_trans (u := pi A' B)).
  - apply (conv_map (fun A => pi A B)); [intros; constructor; [assumption|apply par_refl]|exact HA].
  - apply (conv_map (fun B => pi A' B)); [intros; constructor; [apply par_refl|assumption]|exact HB].
Qed.

Lemma red_pi_inv {N} {A : tm N} {B w} : red (pi A B) w -> exists A' B', w = pi A' B' /\ red A A' /\ red B B'.
Proof.
  intros H; remember (pi A B) as t eqn:E; revert A B E.
  induction H as [t|t u w H _ IH]; intros A B ->.
  - exists A, B; repeat split; constructor.
  - destruct (par_pi_inv H) as [A1 [B1 [-> [HA HB]]]].
    destruct (IH A1 B1 eq_refl) as [A2 [B2 [-> [HA' HB']]]].
    exists A2, B2; repeat split; econstructor; eauto.
Qed.

Theorem pi_inj {N} {A A' : tm N} {B B'} : conv (pi A B) (pi A' B') -> conv A A' /\ conv B B'.
Proof.
  intros H; destruct (church_rosser H) as [w [H1 H2]].
  destruct (red_pi_inv H1) as [A1 [B1 [-> [HA HB]]]].
  destruct (red_pi_inv H2) as [A2 [B2 [E [HA' HB']]]]; injection E as <- <-.
  split; eapply conv_trans; [apply red_conv, HA|apply conv_sym, red_conv, HA'|apply red_conv, HB|apply conv_sym, red_conv, HB'].
Qed.

(** ** Typing

    The context is a telescope ([Tele.v]): an entry's type is in the
    scope of the entries before it.  Rules do not ask [⊢ Γ]; theorems
    that need it take it ([wf]). *)

Reserved Notation "Γ ⊢ t ~ A" (at level 70, t at next level).

Inductive types (Γ : tele (T := tm)) : tm 0 -> tm 0 -> Prop :=
| VAR (v : var 0) A : thas Γ v A -> Γ ⊢ tvar v ~ A
| STAR : Γ ⊢ star ~ star
| PI A B : Γ ⊢ A ~ star -> (forall x, tcons Γ x A ⊢ subst ⟦ · \ x ⟧ B ~ star) -> Γ ⊢ pi A B ~ star
| LAM A b B : Γ ⊢ A ~ star -> (forall x, tcons Γ x A ⊢ subst ⟦ · \ x ⟧ b ~ subst ⟦ · \ x ⟧ B) -> Γ ⊢ lam A b ~ pi A B
| APP t u A B : Γ ⊢ t ~ pi A B -> Γ ⊢ u ~ A -> Γ ⊢ app t u ~ (subst ⟦ · := u ⟧ B)
| CONV t A B : Γ ⊢ t ~ A -> conv A B -> Γ ⊢ B ~ star -> Γ ⊢ t ~ B
where "Γ ⊢ t ~ A" := (types Γ t A).

Lemma retype {Γ t A} t' A' : Γ ⊢ t ~ A -> t = t' -> A = A' -> Γ ⊢ t' ~ A'.
Proof. intros H <- <-; exact H. Qed.

Theorem typing_along P {K : TKit P} : (forall Δ t A, P Δ t A -> Δ ⊢ t ~ A) -> tstable_along types P types.
Proof.
  intros HP Γ t A H.
  induction H as [Γ v A Hv|Γ|Γ A B _ IHA _ IH|Γ A b B _ IHA _ IH|Γ t u A B _ IHt _ IHu|Γ t A B _ IHt Hc _ IHB];
    intros σ Δ Hσ.
  - exact (HP _ _ _ (Hσ v A Hv)).
  - cbn; constructor.
  - cbn; constructor; [apply (IHA _ _ Hσ)|intros x].
    refine (retype _ _ (IH x ⟦ x | R \ x | R[σ] ⟧ (tcons Δ x (subst σ A)) _) _ _); cbn; names; first [assumption|same_form].
  - cbn; constructor; [apply (IHA _ _ Hσ)|intros x].
    refine (retype _ _ (IH x ⟦ x | R \ x | R[σ] ⟧ (tcons Δ x (subst σ A)) _) _ _); names; first [assumption|same_form].
  - pose proof (IHt _ _ Hσ) as Ht; cbn in Ht.
    refine (retype _ _ (APP _ _ _ _ _ Ht (IHu _ _ Hσ)) _ _); cbn; names; same_form.
  - apply (CONV _ _ (subst σ A)); [apply (IHt _ _ Hσ)|apply conv_subst, Hc|apply (IHB _ _ Hσ)].
Qed.

Theorem renaming {Γ t A} :
  Γ ⊢ t ~ A -> forall (σ : sub 0 0) Δ, trel tis_var σ Γ Δ -> Δ ⊢ subst σ t ~ subst σ A.
Proof. apply typing_along; [exact _|intros D t' B [w [-> Hw] ]; constructor; exact Hw]. Qed.

Corollary weakening {Γ t A} y B : Γ ⊢ t ~ A -> tcons Γ y B ⊢ subst ⟦ \ y as _ ⟧ t ~ subst ⟦ \ y as _ ⟧ A.
Proof.
  intros H; refine (retype _ _ (renaming H ⟦ \ y as _ ⟧ (tcons Γ y B) _) _ _); names; same_form.
Qed.

#[local] Instance types_kit : TKit types := tkit_of_ren types VAR (@renaming).

Theorem substitution {Γ t A} :
  Γ ⊢ t ~ A -> forall (σ : sub 0 0) Δ, trel types σ Γ Δ -> Δ ⊢ subst σ t ~ subst σ A.
Proof. apply typing_along; [exact _|exact (fun _ _ _ H => H)]. Qed.

Corollary instantiate {Γ t B} x u A :
  tcons Γ x A ⊢ t ~ B -> Γ ⊢ u ~ A -> Γ ⊢ subst ⟦ x := u ⟧ t ~ subst ⟦ x := u ⟧ B.
Proof. intros H Hu; apply (substitution H); names; exact Hu. Qed.

(** Changing an entry's type to a convertible one. *)
Lemma ctx_conv {Γ x A A' t C} :
  tcons Γ x A ⊢ t ~ C -> conv A A' -> Γ ⊢ A ~ star -> tcons Γ x A' ⊢ t ~ C.
Proof.
  intros H Hc HA; refine (retype _ _ (substitution H identity (tcons Γ x A') _) _ _); [names|names; same_form..].
  apply (CONV _ _ (subst ⟦ \ x as _ ⟧ A')).
  - constructor; apply thas_here.
  - apply conv_subst, conv_sym, Hc.
  - apply (weakening x A' HA).
Qed.

(** *** Well-formed contexts: [⊢ Γ] *)

Abbreviation wf := (twf (fun Γ A => Γ ⊢ A ~ star)).

Lemma wf_ren : tren_stable (fun Γ A => Γ ⊢ A ~ star).
Proof. apply (tren_stable_kit types); intros r; reflexivity. Qed.

(** *** Generation *)

Lemma gen_pi {Γ A B C} : Γ ⊢ pi A B ~ C -> Γ ⊢ A ~ star /\ forall x, tcons Γ x A ⊢ subst ⟦ · \ x ⟧ B ~ star.
Proof.
  intros H; remember (pi A B) as t eqn:E; revert A B E.
  induction H; intros; try discriminate; [injection E as -> ->; split; assumption|eauto].
Qed.

Lemma gen_lam {Γ A b C} : Γ ⊢ lam A b ~ C -> exists B, Γ ⊢ A ~ star /\
  (forall x, tcons Γ x A ⊢ subst ⟦ · \ x ⟧ b ~ subst ⟦ · \ x ⟧ B) /\ conv (pi A B) C.
Proof.
  intros H; remember (lam A b) as t eqn:E; revert A b E.
  induction H as [| | |Γ A0 b0 B HA _ Hb _|
                  |Γ t A0 B0 _ IH Hc _ _]; intros; try discriminate.
  - injection E as -> ->; exists B; repeat split; [assumption|assumption|constructor].
  - destruct (IH _ _ E) as [B1 [HA [Hb Hc1]]]; exists B1; repeat split; [assumption|assumption|].
    apply (conv_trans Hc1 Hc).
Qed.

(** *** Validity *)

Theorem validity {Γ t A} : wf Γ -> Γ ⊢ t ~ A -> Γ ⊢ A ~ star.
Proof.
  intros W H; revert W.
  induction H as [Γ v A Hv|Γ|Γ A B _ _ _ _|Γ A b B HA _ _ IH|Γ t u A B _ IHt Hu _|Γ t A B _ _ _ HB _]; intros W.
  - apply (twf_thas _ wf_ren Γ W v A Hv).
  - constructor.
  - constructor.
  - constructor; [exact HA|intros x].
    refine (retype _ _ (IH x (twf_cons _ _ _ _ W HA)) eq_refl _); reflexivity.
  - destruct (gen_pi (IHt W)) as [_ HB].
    refine (retype _ _ (instantiate "x"%string u A (HB "x"%string) Hu) _ _); cbn; names; same_form.
  - exact HB.
Qed.

(** *** Subject reduction *)

Theorem subject_reduction {Γ t A} : Γ ⊢ t ~ A -> wf Γ -> forall t', par t t' -> Γ ⊢ t' ~ A.
Proof.
  intros H; induction H as [Γ v A Hv|Γ|Γ A B HA IHA HB IHB|Γ A b B HA IHA Hb IHb|Γ t u A B Ht IHt Hu IHu|Γ t A B Ht IHt Hc HB _];
    intros W t' Hp.
  - inversion Hp; subst; constructor; exact Hv.
  - inversion Hp; subst; constructor.
  - destruct (par_pi_inv Hp) as [A' [B' [-> [HpA HpB]]]].
    constructor; [apply (IHA W _ HpA)|intros x].
    apply (ctx_conv (A := A)); [|apply par_conv, HpA|exact HA].
    apply (IHB x (twf_cons _ _ _ _ W HA)), (par_subst HpB), spar_refl.
  - destruct (par_lam_inv Hp) as [A' [b' [-> [HpA Hpb]]]].
    apply (CONV _ _ (pi A' B)).
    + constructor; [apply (IHA W _ HpA)|intros x].
      apply (ctx_conv (A := A)); [|apply par_conv, HpA|exact HA].
      apply (IHb x (twf_cons _ _ _ _ W HA)), (par_subst Hpb), spar_refl.
    + apply conv_pi; [apply conv_sym, par_conv, HpA|constructor].
    + apply (validity W (LAM _ _ _ _ HA Hb)).
  - assert (Hs : Γ ⊢ subst ⟦ · := u ⟧ B ~ star) by apply (validity W (APP _ _ _ _ _ Ht Hu)).
    inversion Hp as [| | | |? t1 ? u1 Hpt Hpu|A0 b b' ? u' Hpb Hpu]; subst.
    + apply (CONV _ _ (subst ⟦ · := u1 ⟧ B)); [apply (APP _ _ _ _ _ (IHt W _ Hpt) (IHu W _ Hpu))| |exact Hs].
      apply conv_sym, par_conv, par_inst; [apply par_refl|exact Hpu].
    + pose proof (IHt W _ (par_lam _ _ _ _ _ (par_refl A0) Hpb)) as Hl.
      destruct (gen_lam Hl) as [B0 [HA0 [Hb0 Hc0]]].
      destruct (pi_inj Hc0) as [HcA HcB].
      assert (Hu' : Γ ⊢ u' ~ A0) by (apply (CONV _ _ A); [apply (IHu W _ Hpu)|apply conv_sym, HcA|exact HA0]).
      pose proof (instantiate "x"%string u' A0 (Hb0 "x"%string) Hu') as Hi.
      apply (CONV _ _ (subst ⟦ · := u' ⟧ B0)); [refine (retype _ _ Hi _ _); names; same_form| |exact Hs].
      apply (conv_trans (u := subst ⟦ · := u' ⟧ B)); [apply conv_subst, HcB|].
      apply conv_sym, par_conv, par_inst; [apply par_refl|exact Hpu].
  - apply (CONV _ _ A); [apply (IHt W _ Hp)|exact Hc|exact HB].
Qed.
