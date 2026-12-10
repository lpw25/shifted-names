(** * The simply typed λ-calculus

    Typing for the λ-calculus of [Lambda.v], with contexts and their
    relations from the library, and the usual metatheory: weakening (along
    any context morphism), the substitution lemma, and their corollaries.
    Binders are typed in the locally nameless style, by opening with any
    name. *)

From Stdlib Require Import String StrictProp.
From ShiftedNames.Core Require Import Label Var Adjustment Indexed Syntax Names Context Single SingleSubst SingleNames Renaming.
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

(** ** Typing along substitutions

    Typing is kept along a [P]-substitution for any judgement [P] with a
    kit whose terms are typed (typing's variable rule, for [P]'s
    terms).  Renaming and the substitution lemma are this one proof at
    two judgements, renaming first: with the variable rule it is
    typing's kit, and then the substitution lemma is this proof again. *)
Theorem typing_along P {K : Kit P} : (forall Δ t A, P Δ t A -> Δ ⊢ t ~ A) -> stable_along types P types.
Proof.
  intros HP Γ e A H; induction H as [Γ v A Hv|Γ k|Γ body A B _ IH|Γ f e A B _ IHf _ IHe]; intros σ Δ Hσ.
  - apply HP, Hσ, Hv.
  - constructor.
  - cbn; constructor; intros x.
    refine (conv _ (IH x ⟦ x | R \ x | R[σ] ⟧ (Δ & x ~ A) _) _); names; first [assumption|same_form].
  - cbn; econstructor; [apply IHf|apply IHe]; exact Hσ.
Qed.

Theorem weakening {Γ e A} :
  Γ ⊢ e ~ A -> forall (σ : sub 0 0) Δ, σ ∷ Γ ⇒[is_var] Δ -> Δ ⊢ subst σ e ~ A.
Proof. apply typing_along; [exact _|intros D t B [w [-> Hw]]; constructor; exact Hw]. Qed.

Corollary weakening1 {Γ e A} x B : Γ ⊢ e ~ A -> Γ & x ~ B ⊢ subst ⟦ \ x as _ ⟧ e ~ A.
Proof.
  intros H; refine (conv _ (weakening H ⟦ \ x as _ ⟧ (Γ & x ~ B) _) _); names; same_form.
Qed.

(** The judgement's kit: [names] then rewrites relation goals on
    [types] by the variable rule and renaming. *)
#[local] Instance types_kit : Kit types := kit_of_ren types VAR (@weakening).

Theorem substitution {Γ e A} :
  Γ ⊢ e ~ A -> forall (σ : sub 0 0) Δ, σ ∷ Γ ⇒[types] Δ -> Δ ⊢ subst σ e ~ A.
Proof. apply typing_along; [exact _|exact (fun _ _ _ H => H)]. Qed.

(** Typed substitutions compose. *)
Corollary substitution_comp σ τ Γ Δ Θ :
  σ ∷ Γ ⇒[types] Δ -> τ ∷ Δ ⇒[types] Θ -> compose τ σ ∷ Γ ⇒[types] Θ.
Proof. apply crel_comp; exact @substitution. Qed.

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
  intros He He'; apply (substitution He); names; exact He'.
Qed.

(** A binder can be typed by opening with one chosen name. *)
Lemma LAM' x {Γ body A B} : Γ & x ~ A ⊢ subst ⟦ · \ x ⟧ body ~ B -> Γ ⊢ tlam body ~ Fn A B.
Proof.
  intros H; apply LAM; intros y; apply (renaming1' y x).
  apply (conv _ H); names; same_form.
Qed.
