(** * A dependent calculus on telescopes

    A small λΠ-calculus with one universe ([star : star]): its syntax and
    laws as for [Lambda.v], typing on telescopes ([Tele.v]), whose values
    are terms of the telescope itself, and the usual metatheory with the
    relation on telescopes ([TeleRel.v]): renaming, weakening, the
    substitution lemma, instantiation and the β-rule preserving types.
    A binder's type is weakened past the binder by the telescope itself
    (its delayed weakenings), and [names] shows every equation between
    terms and adjustments. *)

From Stdlib Require Import Arith List Lia Bool StrictProp String.
From ShiftedNames.Core Require Import Label Var Adjustment Scoped Indexed Syntax Names GPMap NamesLaws Tele
  Single SingleLaws SingleSubst SingleNamesLaws SingleNames TeleRel.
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
Definition lp_sig : syntax 1 := [tm_s].

Fixpoint kl [g K L] (f : sub lp_sig 0 g K L) (t : tm @ K) : tm (first L) :=
  match t with
  | tvar v => at_var 0 f tvar v
  | star => star
  | pi A B => pi (kl f A) (kl (up 0 f) B)
  | lam A b => lam (kl f A) (kl (up 0 f) b)
  | app t u => app (kl f t) (kl f u)
  end.

Definition lpS := Syn lp_sig kl (@tvar).

Lemma lp_laws : Lawful lpS.
Proof. lawful. Qed.

Notation sub N M := (adj tm N M).

Declare Scope tm_scope.
#[export] Instance tm_subst : Subst tm _ := lawful_subst lp_laws.
Notation "t [ a ]" := (@subst tm _ _ _ _ a t)
  (at level 1, left associativity, format "t  [ a ]") : tm_scope.
Open Scope tm_scope.
Notation "t [ s ]" := (kl s t)
  (at level 1, left associativity, format "t  [ s ]", only printing).
Notation "⇑ s" := (up 0 s) (at level 9, s at level 9, format "⇑ s", only printing).
Notation "⇑ a" := (up 0 (asub a)) (at level 9, a at level 9, format "⇑ a", only printing).
Notation "⇑ a" := (up 0 (asub (a : _))) (at level 9, a at level 9, format "⇑ a", only printing).
Notation "t [ a ]" := (kl (asub a) t)
  (at level 1, left associativity, format "t  [ a ]", only printing).
Notation "t [ a ]" := (kl (asub (a : _)) t)
  (at level 1, left associativity, format "t  [ a ]", only printing).
Notation "v .[ s ]" := (var_at s v)
  (at level 1, left associativity, format "v .[ s ]", only printing).
Notation "v .[ a ]" := (var_at (asub a) v)
  (at level 1, left associativity, format "v .[ a ]", only printing).
Notation "v .[ a ]" := (var_at (asub (a : _)) v)
  (at level 1, left associativity, format "v .[ a ]", only printing).

(** ** Typing *)

Reserved Notation "Γ ⊢ t ~ A" (at level 70, t at next level).

Inductive types (Γ : tele (T := tm)) : tm 0 -> tm 0 -> Prop :=
| VAR (v : var 0) A : thas Γ v A -> Γ ⊢ tvar v ~ A
| STAR : Γ ⊢ star ~ star
| PI A B : Γ ⊢ A ~ star -> (forall x, tcons Γ x A ⊢ B [⟦ · \ x ⟧] ~ star) -> Γ ⊢ pi A B ~ star
| LAM A b B : Γ ⊢ A ~ star -> (forall x, tcons Γ x A ⊢ b [⟦ · \ x ⟧] ~ B [⟦ · \ x ⟧]) -> Γ ⊢ lam A b ~ pi A B
| APP t u A B : Γ ⊢ t ~ pi A B -> Γ ⊢ u ~ A -> Γ ⊢ app t u ~ B [⟦ · := u ⟧]
where "Γ ⊢ t ~ A" := (types Γ t A).

Lemma conv {Γ t A} t' A' : Γ ⊢ t ~ A -> t = t' -> A = A' -> Γ ⊢ t' ~ A'.
Proof. intros H <- <-; exact H. Qed.

Theorem renaming {Γ t A} :
  Γ ⊢ t ~ A -> forall (σ : sub 0 0) Δ, trel tren σ Γ Δ -> Δ ⊢ t [σ] ~ A [σ].
Proof.
  induction 1 as [Γ v A Hv|Γ|Γ A B _ IHA _ IH|Γ A b B _ IHA _ IH|Γ t u A B _ IHt _ IHu]; intros σ Δ Hσ.
  - destruct (Hσ v A Hv) as [w [E Hw] ]; rewrite E; constructor; exact Hw.
  - cbn; constructor.
  - cbn; constructor; [apply (IHA _ _ Hσ)|intros x].
    refine (conv _ _ (IH x ⟦ x | R \ x | R[σ] ⟧ (tcons Δ x (subst σ A)) _) _ _); cbn; names; same_form.
  - cbn; constructor; [apply (IHA _ _ Hσ)|intros x].
    refine (conv _ _ (IH x ⟦ x | R \ x | R[σ] ⟧ (tcons Δ x (subst σ A)) _) _ _); names; same_form.
  - pose proof (IHt _ _ Hσ) as Ht; cbn in Ht.
    refine (conv _ _ (APP _ _ _ _ _ Ht (IHu _ _ Hσ)) _ _); cbn; names; same_form.
Qed.

Corollary weakening {Γ t A} y B : Γ ⊢ t ~ A -> tcons Γ y B ⊢ t [⟦ \ y as _ ⟧] ~ A [⟦ \ y as _ ⟧].
Proof.
  intros H; refine (conv _ _ (renaming H ⟦ \ y as _ ⟧ (tcons Γ y B) _) _ _); names; same_form.
Qed.

Lemma types_wk : twk_stable types.
Proof. intros Δ t A y B H; exact (weakening y B H). Qed.

#[local] Instance types_kit : TKit types := {| tkit_var := VAR; tkit_wk := types_wk |}.

Theorem substitution {Γ t A} :
  Γ ⊢ t ~ A -> forall (σ : sub 0 0) Δ, trel types σ Γ Δ -> Δ ⊢ t [σ] ~ A [σ].
Proof.
  induction 1 as [Γ v A Hv|Γ|Γ A B _ IHA _ IH|Γ A b B _ IHA _ IH|Γ t u A B _ IHt _ IHu]; intros σ Δ Hσ.
  - exact (Hσ v A Hv).
  - cbn; constructor.
  - cbn; constructor; [apply (IHA _ _ Hσ)|intros x].
    refine (conv _ _ (IH x ⟦ x | R \ x | R[σ] ⟧ (tcons Δ x (subst σ A)) _) _ _); cbn; names; same_form.
  - cbn; constructor; [apply (IHA _ _ Hσ)|intros x].
    refine (conv _ _ (IH x ⟦ x | R \ x | R[σ] ⟧ (tcons Δ x (subst σ A)) _) _ _); names; same_form.
  - pose proof (IHt _ _ Hσ) as Ht; cbn in Ht.
    refine (conv _ _ (APP _ _ _ _ _ Ht (IHu _ _ Hσ)) _ _); cbn; names; same_form.
Qed.

Corollary instantiate {Γ t B} x u A :
  tcons Γ x A ⊢ t ~ B -> Γ ⊢ u ~ A -> Γ ⊢ t [⟦ x := u ⟧] ~ B [⟦ x := u ⟧].
Proof.
  intros H Hu; apply (substitution H); names.
Qed.

Theorem beta_preserve {Γ A b u C} : Γ ⊢ app (lam A b) u ~ C -> Γ ⊢ b [⟦ · := u ⟧] ~ C.
Proof.
  intros H; inversion H as [| | | |t u' A' B' Hl Hu]; subst.
  inversion Hl as [| | |? ? ? _ Hb|]; subst.
  refine (conv _ _ (instantiate "x"%string u A' (Hb "x"%string) Hu) _ _); names; same_form.
Qed.
