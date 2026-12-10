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
| LAM body A B : (forall x, Γ & x ~ A ⊢ subst ⟦ · \ x ⟧ body ~ B) -> Γ ⊢ tlam body ~ Fn A B
| APP f e A B : Γ ⊢ f ~ Fn A B -> Γ ⊢ e ~ A -> Γ ⊢ tapp f e ~ B
where "Γ ⊢ e ~ A" := (types Γ e A).

(** Typing is up to equal terms; [names] shows the terms equal. *)
Lemma conv {Γ} e {e' A} : Γ ⊢ e ~ A -> e = e' -> Γ ⊢ e' ~ A.
Proof. intros H <-; exact H. Qed.

(** ** Weakening, along any renaming of contexts *)

Theorem weakening {Γ e A} :
  Γ ⊢ e ~ A -> forall (σ : sub 0 0) Δ, σ ∷ Γ ⇒[ren] Δ -> Δ ⊢ subst σ e ~ A.
Proof.
  induction 1 as [Γ v A Hv|Γ k|Γ body A B _ IH|Γ f e A B _ IHf _ IHe]; intros σ Δ Hσ.
  - destruct (Hσ v A Hv) as [w [-> Hw]]; constructor; exact Hw.
  - constructor.
  - cbn; constructor; intros x.
    refine (conv _ (IH x ⟦ x | R \ x | R[σ] ⟧ (Δ & x ~ A) _) _); names; same_form.
  - cbn; econstructor; [apply IHf|apply IHe]; exact Hσ.
Qed.

Corollary weakening1 {Γ e A} x B : Γ ⊢ e ~ A -> Γ & x ~ B ⊢ subst ⟦ \ x as _ ⟧ e ~ A.
Proof.
  intros H; refine (conv _ (weakening H ⟦ \ x as _ ⟧ (Γ & x ~ B) _) _); names; same_form.
Qed.

(** ** The substitution lemma *)

Lemma types_wk : wk_stable types.
Proof. intros Δ t A y B H; exact (weakening1 y B H). Qed.

(** The judgement's kit: [names] then closes relation goals that follow
    from the hypotheses by the variable rule and weakening. *)
#[local] Instance types_kit : Kit types := {| kit_var := VAR; kit_wk := types_wk |}.

Theorem substitution {Γ e A} :
  Γ ⊢ e ~ A -> forall (σ : sub 0 0) Δ, σ ∷ Γ ⇒[types] Δ -> Δ ⊢ subst σ e ~ A.
Proof.
  induction 1 as [Γ v A Hv|Γ k|Γ body A B _ IH|Γ f e A B _ IHf _ IHe]; intros σ Δ Hσ.
  - apply Hσ, Hv.
  - constructor.
  - cbn; constructor; intros x.
    refine (conv _ (IH x ⟦ x | R \ x | R[σ] ⟧ (Δ & x ~ A) _) _); names; same_form.
  - cbn; econstructor; [apply IHf|apply IHe]; exact Hσ.
Qed.

(** ** Corollaries *)

Corollary renaming1 {Γ e A} x y B : Γ & x ~ B ⊢ e ~ A -> Γ & y ~ B ⊢ subst ⟦ x \ y ⟧ e ~ A.
Proof.
  intros H; refine (conv _ (weakening H ⟦ x \ y ⟧ (Γ & y ~ B) _) _); names; same_form.
Qed.

Corollary renaming1' {Γ e A} x y B : Γ & y ~ B ⊢ subst ⟦ x \ y ⟧ e ~ A -> Γ & x ~ B ⊢ e ~ A.
Proof.
  intros H; apply (conv _ (renaming1 y x _ H)).
  names; same_form.
Qed.

Corollary substitution1 {Γ e e' A} x B : Γ & x ~ B ⊢ e ~ A -> Γ ⊢ e' ~ B -> Γ ⊢ subst ⟦ x := e' ⟧ e ~ A.
Proof.
  intros He He'; apply (substitution He); names.
Qed.

(** A binder can be typed by opening with one chosen name. *)
Lemma LAM' x {Γ body A B} : Γ & x ~ A ⊢ subst ⟦ · \ x ⟧ body ~ B -> Γ ⊢ tlam body ~ Fn A B.
Proof.
  intros H; apply LAM; intros y; apply (renaming1' y x).
  apply (conv _ H); names; same_form.
Qed.
