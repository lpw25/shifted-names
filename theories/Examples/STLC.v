(** * The simply typed λ-calculus

    Typing for the λ-calculus of [Lambda.v], with contexts and their
    relations from the library, and the usual metatheory: weakening (along
    any context morphism), the substitution lemma, and their corollaries.
    Binders are typed in the locally nameless style, by opening with any
    name. *)

From Stdlib Require Import String StrictProp.
From ShiftedNames.Core Require Import Label Var Adjustment Indexed Syntax Names Context Single SingleSubst SingleNames.
From ShiftedNames.Tests Require Import SameForm.
From ShiftedNames.Examples Require Import Lambda.
Open Scope ctx_scope.

Inductive ty : Type := Base | Fn (A B : ty).

Reserved Notation "Γ ⊢ e ~ A" (at level 70, e at next level).

Inductive types (Γ : ctx ty) : tm 0 -> ty -> Prop :=
| VAR (v : var 0) A : Γ ∋ v ~ A -> Γ ⊢ tvar v ~ A
| BASE k : Γ ⊢ tconst k ~ Base
| LAM body A B : (forall x, Γ & x ~ A ⊢ body [⟦ · \ x ⟧] ~ B) -> Γ ⊢ tlam body ~ Fn A B
| APP f e A B : Γ ⊢ f ~ Fn A B -> Γ ⊢ e ~ A -> Γ ⊢ tapp f e ~ B
where "Γ ⊢ e ~ A" := (types Γ e A).

(** Typing is up to equal terms; [names] shows the terms equal. *)
Lemma conv {Γ} e {e' A} : Γ ⊢ e ~ A -> e = e' -> Γ ⊢ e' ~ A.
Proof. intros H <-; exact H. Qed.

(** ** Weakening, along any renaming of contexts *)

Theorem weakening {Γ e A} :
  Γ ⊢ e ~ A -> forall (σ : sub 0 0) Δ, σ ∷ Γ ⇒[ren] Δ -> Δ ⊢ e [σ] ~ A.
Proof.
  induction 1 as [Γ v A Hv|Γ k|Γ body A B _ IH|Γ f e A B _ IHf _ IHe]; intros σ Δ Hσ.
  - destruct (Hσ v A Hv) as [w [Ew Hw]]; rewrite subst_tvar_eval, (eval_rename _ _ _ _ _ Ew); constructor; exact Hw.
  - constructor.
  - cbn; constructor; intros x.
    apply (conv _ (IH x _ _ (ren_under σ Γ Δ x x A Hσ))); names; same_form.
  - cbn; econstructor; [apply IHf|apply IHe]; exact Hσ.
Qed.

Corollary weakening1 {Γ e A} x B : Γ ⊢ e ~ A -> Γ & x ~ B ⊢ e [⟦ \ x as _ ⟧] ~ A.
Proof.
  intros H; apply (conv _ (weakening H _ _ (ren_weaken _ _ _ x B (ren_id Γ)))); names; same_form.
Qed.

(** ** The substitution lemma *)

(** Where a substitution sends a variable, as a term. *)
Definition tterm (t : target tm 0) : tm 0 := match t with Rename w => tvar w | Bind u ρ => u [ρ] end.

Lemma subst_tvar_tterm (σ : sub 0 0) v : (tvar v) [σ] = tterm (apply_var σ v).
Proof. rewrite subst_tvar_eval; reflexivity. Qed.

(** Typing, on where a substitution sends a variable. *)
Definition typed (Δ : ctx ty) (t : target tm 0) (A : ty) : Prop := Δ ⊢ tterm t ~ A.

Lemma typed_wk : wk_stable typed.
Proof.
  intros Δ [w|K u ρ] A y B H; apply (conv _ (weakening1 y B H)); cbn [tterm tout].
  - rewrite subst_tvar_tterm, apply_var_weaken; reflexivity.
  - names; same_form.
Qed.

Theorem substitution {Γ e A} :
  Γ ⊢ e ~ A -> forall (σ : sub 0 0) Δ, σ ∷ Γ ⇒[typed] Δ -> Δ ⊢ e [σ] ~ A.
Proof.
  induction 1 as [Γ v A Hv|Γ k|Γ body A B _ IH|Γ f e A B _ IHf _ IHe]; intros σ Δ Hσ.
  - rewrite subst_tvar_tterm; apply Hσ, Hv.
  - constructor.
  - cbn; constructor; intros x.
    refine (conv _ (IH x ⟦ x | R \ x | R[σ] ⟧ (Δ & x ~ A) _) _); [|names; same_form].
    apply crel_under; [apply VAR, has_here|apply typed_wk|exact Hσ].
  - cbn; econstructor; [apply IHf|apply IHe]; exact Hσ.
Qed.

(** ** Corollaries *)

Corollary renaming1 {Γ e A} x y B : Γ & x ~ B ⊢ e ~ A -> Γ & y ~ B ⊢ e [⟦ x \ y ⟧] ~ A.
Proof.
  intros H; apply (conv _ (weakening H _ _ (ren_under _ _ _ x y B (ren_id Γ)))); names; same_form.
Qed.

Corollary renaming1' {Γ e A} x y B : Γ & y ~ B ⊢ e [⟦ x \ y ⟧] ~ A -> Γ & x ~ B ⊢ e ~ A.
Proof.
  intros H; apply (conv _ (renaming1 y x _ H)).
  names; same_form.
Qed.

Corollary substitution1 {Γ e e' A} x B : Γ & x ~ B ⊢ e ~ A -> Γ ⊢ e' ~ B -> Γ ⊢ e [⟦ x := e' ⟧] ~ A.
Proof.
  intros He He'; apply (substitution He), crel_single.
  - apply (conv _ He'); cbn [tterm]; names; same_form.
  - intros v C Hv; apply VAR, Hv.
Qed.

(** A binder can be typed by opening with one chosen name. *)
Lemma LAM' x {Γ body A B} : Γ & x ~ A ⊢ body [⟦ · \ x ⟧] ~ B -> Γ ⊢ tlam body ~ Fn A B.
Proof.
  intros H; apply LAM; intros y; apply (renaming1' y x).
  apply (conv _ H); names; same_form.
Qed.
