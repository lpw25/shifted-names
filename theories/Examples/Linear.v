(** * A linear λ-calculus

    The λ-calculus of [Lambda.v] with usages from a partially ordered
    semiring [R] (Wood and Atkey): a function type records how its
    argument is used.  Subusaging, renaming, weakening and the
    substitution lemma, by environments ([Usage.v]); contraction, by
    the image of usages along a renaming ([UsageRen.v]); over the
    one-element semiring, the system is STLC. *)

From Stdlib Require Import String StrictProp.
From ShiftedNames.Core Require Import Label Var Adjustment Indexed Syntax Names VMap Context Usage Single SingleSubst SingleNames.
From ShiftedNames.Core Require UsageNorm.
From ShiftedNames.Core Require Import Renaming UsageRen.
From ShiftedNames.Tests Require Import SameForm.
From ShiftedNames.Examples Require Import Lambda.
From ShiftedNames.Examples Require STLC.
Open Scope ctx_scope.

Reserved Notation "Γ ; u ⊢ e ~ A" (at level 70, u at next level, e at next level).

Section Linear.

Context {R : Type} {RS : PoSemiring R} {RL : PoSemiringLaws R}.

Inductive lty : Type := LBase | LFn (r : R) (A B : lty).

Inductive types (Γ : ctx lty) : use -> tm 0 -> lty -> Prop :=
| VAR u (v : var 0) A : Γ ∋ v ~ A -> ule u (udelta v) -> Γ ; u ⊢ tvar v ~ A
| CONST u k : ule u uzero -> Γ ; u ⊢ tconst k ~ LBase
| LAM u body r A B : (forall x, Γ & x ~ A ; ucons u x r ⊢ subst ⟦ · \ x ⟧ body ~ B) -> Γ ; u ⊢ tlam body ~ LFn r A B
| APP u u1 u2 f e r A B : ule u (uadd u1 (uscale r u2)) -> Γ ; u1 ⊢ f ~ LFn r A B -> Γ ; u2 ⊢ e ~ A ->
    Γ ; u ⊢ tapp f e ~ B
where "Γ ; u ⊢ e ~ A" := (types Γ u e A).

Lemma conv {Γ u} e {e' A} : Γ ; u ⊢ e ~ A -> e = e' -> Γ ; u ⊢ e' ~ A.
Proof. intros H <-; exact H. Qed.

(** ** Subusaging: a term can be given more than it uses *)

Theorem subusage {Γ u' e A} : Γ ; u' ⊢ e ~ A -> forall u, ule u u' -> Γ ; u ⊢ e ~ A.
Proof.
  induction 1 as [Γ u' v A Hv Hu|Γ u' k Hu|Γ u' body r A B _ IH|Γ u' u1 u2 f e r A B Hu Hf _ He _]; intros u Hle.
  - apply VAR; [exact Hv|eapply ule_trans; eassumption].
  - apply CONST; eapply ule_trans; eassumption.
  - apply LAM; intros x; apply IH; apply ule_ucons; [exact Hle|apply rle_refl].
  - apply (APP _ u u1 u2 f e r A B); [eapply ule_trans; eassumption|exact Hf|exact He].
Qed.

(** ** The traversal, for renamings and substitutions alike

    A judgement [P] with a kit; the term's usage [u] related to the
    result's [w] by the environment's linear map. *)

Section Traverse.

Variable P : ctx lty -> use -> tm 0 -> lty -> Prop.
Hypothesis K : kit P.
Hypothesis HP : forall Δ w t A, P Δ w t A -> Δ ; w ⊢ t ~ A.

Theorem traverse {Γ u e A} :
  Γ ; u ⊢ e ~ A -> forall (σ : sub 0 0) Ψ Δ w, env P σ Ψ Γ Δ -> lrel Ψ u w -> Δ ; w ⊢ subst σ e ~ A.
Proof.
  induction 1 as [Γ u v A Hv Hu|Γ u k Hu|Γ u body r A B _ IH|Γ u u1 u2 f e r A B Hu _ IHf _ IHe];
    intros σ Ψ Δ w Hσ Hw.
  - apply HP, (Hσ v A Hv u w Hw Hu).
  - apply CONST, (lin_zero Ψ u w Hu Hw).
  - cbn; constructor; intros x.
    refine (conv _ (IH x ⟦ x | R \ x | R[σ] ⟧ (lunder x x Ψ) (Δ & x ~ A) (ucons w x r) (env_under P σ Ψ Γ Δ x x A K Hσ) _) _).
    + names; exact Hw.
    + names; same_form.
  - destruct (lin_add Ψ u u1 (uscale r u2) w Hu Hw) as [w1 [w2' [H1 [H2 H3]]]].
    destruct (lin_scale Ψ (uscale r u2) r u2 w2' (ule_refl _) H2) as [w2 [H4 H5]].
    cbn; eapply APP; [|apply (IHf σ Ψ Δ w1 Hσ H1)|apply (IHe σ Ψ Δ w2 Hσ H4)].
    eapply ule_trans; [exact H3|apply ule_add; [apply ule_refl|exact H5]].
Qed.

End Traverse.

(** ** Renaming and weakening *)

Corollary renaming {Γ u e A} :
  Γ ; u ⊢ e ~ A -> forall (σ : sub 0 0) Ψ Δ w, env uis_var σ Ψ Γ Δ -> lrel Ψ u w -> Δ ; w ⊢ subst σ e ~ A.
Proof.
  apply traverse; [apply uis_var_kit|].
  intros Δ' w' t C [y [-> [Hy Hw]]]; apply VAR; assumption.
Qed.

Corollary weakening {Γ u e A} y B : Γ ; u ⊢ e ~ A -> Γ & y ~ B ; ucons u y rzero ⊢ subst ⟦ \ y as _ ⟧ e ~ A.
Proof.
  intros H.
  refine (conv _ (renaming H _ _ _ _ (env_weaken uis_var identity lid Γ Γ y B uis_var_kit (env_id uis_var Γ uis_var_kit)) _) _).
  - exists u; split; [apply ule_refl|apply ule_refl].
  - names; same_form.
Qed.

(** Contraction: [x¹] and [x⁰], of the same type, made one ([⟦ x as x⁰ ⟧])
    by a renaming whose linear map adds their usages ([lren]). *)
Corollary contraction {Γ u b A B} x p q :
  Γ & x ~ A & x ~ A ; ucons (ucons u x p) x q ⊢ b ~ B ->
  Γ & x ~ A ; ucons u x (radd p q) ⊢ rename ⟦ x as (fvar x 0) ⟧ b ~ B.
Proof.
  intros H; refine (renaming H _ _ _ _ (env_ren uis_var _ _ _ uis_var_kit _) (lrel_contract x u p q)); names.
Qed.

(** ** The substitution lemma *)

Lemma types_kit : kit types.
Proof.
  constructor.
  - intros Δ w w' t A Hw H; exact (subusage H w Hw).
  - intros Δ v A Hv; apply VAR; [exact Hv|apply ule_refl].
  - intros Δ w t A y B H; exact (weakening y B H).
Qed.

Corollary substitution {Γ u e A} :
  Γ ; u ⊢ e ~ A -> forall (σ : sub 0 0) Ψ Δ w, env types σ Ψ Γ Δ -> lrel Ψ u w -> Δ ; w ⊢ subst σ e ~ A.
Proof. apply traverse; [apply types_kit|intros; assumption]. Qed.

(** Instantiating [x], used [r], by a term used [p]: [u + r · p]. *)
Corollary instantiate {Γ u p b e A B} x r :
  Γ & x ~ A ; ucons u x r ⊢ b ~ B -> Γ ; p ⊢ e ~ A -> Γ ; uadd u (uscale r p) ⊢ subst ⟦ x := e ⟧ b ~ B.
Proof.
  intros Hb He; apply (substitution Hb _ (lsingle x p) Γ); [exact (env_single types Γ x A p e types_kit He)|names].
Qed.

(** ** Reduction preserves typing *)

Theorem beta_preserve {Γ u b e B} : Γ ; u ⊢ tapp (tlam b) e ~ B -> Γ ; u ⊢ subst ⟦ · := e ⟧ b ~ B.
Proof.
  intros H; inversion H as [| |u' ? ? ? ? Hl|? u1 u2 ? ? r A ? Hu Hl He]; subst.
  inversion Hl as [| |? ? ? ? ? Hb|]; subst.
  apply (subusage (u' := uadd u1 (uscale r u2))); [|exact Hu].
  apply (conv _ (instantiate "x"%string r (Hb "x"%string) He)); names; same_form.
Qed.

End Linear.

Notation "Γ ; u ⊢ e ~ A" := (types Γ u e A).

(** ** Over the one-element semiring: STLC *)

Fixpoint erase (A : @lty unit) : STLC.ty :=
  match A with LBase => STLC.Base | LFn _ A B => STLC.Fn (erase A) (erase B) end.

Fixpoint lift (A : STLC.ty) : @lty unit :=
  match A with STLC.Base => LBase | STLC.Fn A B => LFn tt (lift A) (lift B) end.

Lemma erase_lift A : erase (lift A) = A.
Proof. induction A; cbn; congruence. Qed.

Lemma ule_unit (u w : @use unit _) : ule u w.
Proof. intros x i; exact I. Qed.

Theorem linear_stlc {Γ u e A} : Γ ; u ⊢ e ~ A -> STLC.types (cmap erase Γ) e (erase A).
Proof.
  induction 1 as [Γ u v A Hv _|Γ u k _|Γ u body r A B _ IH|Γ u u1 u2 f e r A B _ _ IHf _ IHe].
  - apply STLC.VAR, has_cmap, Hv.
  - apply STLC.BASE.
  - apply STLC.LAM; intros x; rewrite <- cmap_cons; apply IH.
  - eapply STLC.APP; [exact IHf|exact IHe].
Qed.

Theorem stlc_linear {Γ e A} : STLC.types Γ e A -> forall u, cmap lift Γ ; u ⊢ e ~ lift A.
Proof.
  induction 1 as [Γ v A Hv|Γ k|Γ body A B _ IH|Γ f e A B _ IHf _ IHe]; intros u.
  - apply VAR; [apply has_cmap, Hv|apply ule_unit].
  - apply CONST, ule_unit.
  - apply LAM; intros x; rewrite <- cmap_cons; apply IH.
  - apply (APP _ u u u f e tt (lift A)); [apply ule_unit|apply IHf|apply IHe].
Qed.

(** Typing over the one-element semiring is STLC's, usages and all. *)
Corollary linear_iff_stlc Γ e A u : cmap lift Γ ; u ⊢ e ~ lift A <-> STLC.types Γ e A.
Proof.
  split; [|intros H; apply stlc_linear, H].
  intros H; apply linear_stlc in H; rewrite cmap_cmap, erase_lift in H.
  rewrite (cmap_ext _ (fun A => A) Γ erase_lift), cmap_id in H; exact H.
Qed.
