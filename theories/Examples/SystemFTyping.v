(** * System F typing

    Typing for System F ([SystemF.v]) with two unordered contexts: [Δ],
    the type variables (no information: [ctx unit]), and [Γ], the term
    variables with their types.  The types in [Γ] mention the type
    variables, so a type substitution [ρ] maps them too: [ctx_subst ρ Γ].
    Going under a type binder [x] weakens them past it: [ctx_subst ⟦ \ x as _ ⟧ Γ].

    The metatheory: well-formedness of types under renaming and
    substitution; the type substitution lemma for typing, with its
    corollaries (weakening by a type variable, instantiation, one name
    suffices for a type binder, and the type β-rule preserving types);
    then renaming and substitution of terms, with weakening by a term
    variable, instantiation and the β-rule.  Under a type binder, a
    relation on term contexts is carried across the type weakening
    ([crel_tsub]): the substitution's payloads are weakened too,
    [pmap_tsubst ⟦ \ x as _ ⟧ σ].  [names] shows every equation between
    terms, types, adjustments and contexts. *)

From Stdlib Require Import String StrictProp.
From ShiftedNames.Core Require Import Label Var Adjustment Indexed Syntax Names NamesLaws Context
  Single SingleSubst SingleNames Renaming.
From ShiftedNames.Tests Require Import SameForm.
From ShiftedNames.Examples Require Import SystemF.

(** ** Well-formed types *)

Inductive wf (Δ : ctx unit) : ty 0 -> Prop :=
| WVAR (v : var 0) : Δ ∋ v ~ tt -> wf Δ (tyvar v)
| WARR A B : wf Δ A -> wf Δ B -> wf Δ (tyarr A B)
| WALL B : (forall x, wf (Δ & x ~ tt) (subst ⟦ · \ x ⟧ B)) -> wf Δ (tyall B).

(** As a judgement on the type context's entries, for [⇒[ wfk ]]. *)
Definition wfk (Δ : ctx unit) (A : ty 0) (_ : unit) : Prop := wf Δ A.

Lemma wconv {Δ} A {A'} : wf Δ A -> A = A' -> wf Δ A'.
Proof. intros H <-; exact H. Qed.

Lemma wfk_var Δ (v : var 0) k : Δ ∋ v ~ k -> wfk Δ (tyvar v) k.
Proof. destruct k; apply WVAR. Qed.

(** Well-formedness is kept along a [P]-substitution for any judgement
    [P] with a kit whose terms are well formed: at [is_var] (the
    renaming lemma, so [wfk] has a kit), then at [wfk]. *)
Theorem wf_along (P : ctx unit -> ty 0 -> unit -> Prop) {K : Kit P} :
  (forall Δ A k, P Δ A k -> wfk Δ A k) -> stable_along wfk P wfk.
Proof.
  intros HP Δ0 A0 [] H; induction H as [Δ v Hv|Δ A B _ IHA _ IHB|Δ B _ IH]; intros ρ Δ' Hρ.
  - exact (HP _ _ _ (Hρ v tt Hv)).
  - cbn; constructor; [apply IHA|apply IHB]; exact Hρ.
  - cbn; constructor; intros x.
    refine (wconv _ (IH x ⟦ x | R \ x | R[ρ] ⟧ (Δ' & x ~ tt)%ctx _) _); names; first [assumption|same_form].
Qed.

Lemma wfk_ren : stable_along wfk is_var wfk.
Proof. apply wf_along; [exact _|intros D B k [w [-> Hw] ]; apply wfk_var, Hw]. Qed.

Theorem wf_ren {Δ A} : wf Δ A -> forall (ρ : tsub 0 0) Δ', ρ ∷ Δ ⇒[is_var] Δ' -> wf Δ' (subst ρ A).
Proof. exact (wfk_ren Δ A tt). Qed.

#[local] Instance wfk_kit : Kit wfk := kit_of_ren wfk wfk_var wfk_ren.

Theorem wf_subst {Δ A} : wf Δ A -> forall (ρ : tsub 0 0) Δ', ρ ∷ Δ ⇒[wfk] Δ' -> wf Δ' (subst ρ A).
Proof. exact (wf_along wfk (fun _ _ _ H => H) Δ A tt). Qed.

(** ** Typing *)

Reserved Notation "Δ ;; Γ ⊢ t ~ A" (at level 70, Γ at next level, t at next level).

Inductive types (Δ : ctx unit) (Γ : ctx (ty 0)) : tm 0 0 -> ty 0 -> Prop :=
| VAR (v : var 0) A : Γ ∋ v ~ A -> Δ ;; Γ ⊢ tmvar v ~ A
| LAM A b B : wf Δ A -> (forall x, Δ ;; Γ & x ~ A ⊢ subst ⟦ · \ x ⟧ b ~ B) -> Δ ;; Γ ⊢ lam A b ~ tyarr A B
| APP t u A B : Δ ;; Γ ⊢ t ~ tyarr A B -> Δ ;; Γ ⊢ u ~ A -> Δ ;; Γ ⊢ app t u ~ B
| TLAM b B :
    (forall x, Δ & x ~ tt ;; ctx_subst ⟦ \ x as _ ⟧ Γ ⊢ tsubst ⟦ · \ x ⟧ b ~ subst ⟦ · \ x ⟧ B) ->
    Δ ;; Γ ⊢ tlam b ~ tyall B
| TAPP t B A : Δ ;; Γ ⊢ t ~ tyall B -> wf Δ A -> Δ ;; Γ ⊢ tapp t A ~ (subst ⟦ · := A ⟧ B)
where "Δ ;; Γ ⊢ t ~ A" := (types Δ Γ t A).

(** Typing is up to equal contexts, terms and types. *)
Lemma conv {Δ Γ t A} Γ' t' A' : Δ ;; Γ ⊢ t ~ A -> Γ = Γ' -> t = t' -> A = A' -> Δ ;; Γ' ⊢ t' ~ A'.
Proof. intros H <- <- <-; exact H. Qed.

(** ** The type substitution lemma *)

Theorem tsubstitution {Δ Γ t A} :
  Δ ;; Γ ⊢ t ~ A -> forall (ρ : tsub 0 0) Δ', ρ ∷ Δ ⇒[wfk] Δ' -> Δ' ;; ctx_subst ρ Γ ⊢ tsubst ρ t ~ subst ρ A.
Proof.
  induction 1 as [Δ Γ v A Hv|Δ Γ A b B HA _ IH|Δ Γ t u A B _ IHt _ IHu|Δ Γ b B _ IH|Δ Γ t B A _ IH HA];
    intros ρ Δ' Hρ.
  - refine (conv _ _ _ (VAR _ _ v _ (has_ctx_subst ρ _ _ _ Hv)) eq_refl _ eq_refl); names; same_form.
  - refine (conv _ _ _ (LAM _ _ (subst ρ A) (tsubst ρ b) (subst ρ B) (wf_subst HA _ _ Hρ) _) eq_refl _ _);
      [|cbn; names; same_form..].
    intros x; refine (conv _ _ _ (IH x ρ Δ' Hρ) _ _ eq_refl); names; same_form.
  - refine (conv _ _ _ (APP _ _ _ _ (subst ρ A) _ (IHt _ _ Hρ) (IHu _ _ Hρ)) eq_refl _ eq_refl); cbn; names; same_form.
  - refine (conv _ _ _ (TLAM _ _ (tsubst (lift ρ) b) (subst (lift ρ) B) _) eq_refl _ _); [|cbn; names; same_form..].
    intros x; refine (conv _ _ _ (IH x ⟦ x | R \ x | R[ρ] ⟧ (Δ' & x ~ tt)%ctx _) _ _ _); names; first [assumption|same_form].
  - refine (conv _ _ _ (TAPP _ _ _ _ (subst ρ A) (IH _ _ Hρ) (wf_subst HA _ _ Hρ)) eq_refl _ _);
      cbn; names; same_form.
Qed.

(** ** Corollaries *)

(** Weakening by a type variable [y]. *)
Corollary tweakening {Δ Γ t A} y :
  Δ ;; Γ ⊢ t ~ A -> Δ & y ~ tt ;; ctx_subst ⟦ \ y as _ ⟧ Γ ⊢ tsubst ⟦ \ y as _ ⟧ t ~ subst ⟦ \ y as _ ⟧ A.
Proof.
  intros H; refine (conv _ _ _ (tsubstitution H ⟦ \ y as _ ⟧ (Δ & y ~ tt)%ctx _) _ _ _); names; same_form.
Qed.

(** Instantiating a type variable [x]. *)
Corollary tinstantiate {Δ Γ t B} x A :
  Δ & x ~ tt ;; ctx_subst ⟦ \ x as _ ⟧ Γ ⊢ t ~ B -> wf Δ A -> Δ ;; Γ ⊢ tsubst ⟦ x := A ⟧ t ~ subst ⟦ x := A ⟧ B.
Proof.
  intros H HA; refine (conv _ _ _ (tsubstitution H ⟦ x := A ⟧ Δ _) _ eq_refl eq_refl); names; first [assumption|same_form].
Qed.

(** A type binder can be typed by opening with one chosen name. *)
Lemma TLAM' x {Δ Γ b B} :
  Δ & x ~ tt ;; ctx_subst ⟦ \ x as _ ⟧ Γ ⊢ tsubst ⟦ · \ x ⟧ b ~ subst ⟦ · \ x ⟧ B -> Δ ;; Γ ⊢ tlam b ~ tyall B.
Proof.
  intros H; apply TLAM; intros y.
  refine (conv _ _ _ (tsubstitution H ⟦ x \ y ⟧ (Δ & y ~ tt)%ctx _) _ _ _); names; same_form.
Qed.

(** The type β-rule preserves types. *)
Theorem tbeta_preserve {Δ Γ b A C} : Δ ;; Γ ⊢ tapp (tlam b) A ~ C -> Δ ;; Γ ⊢ tsubst ⟦ · := A ⟧ b ~ C.
Proof.
  intros H; inversion H as [| | | |t B A' Hb HA]; subst.
  inversion Hb as [| | |b' B' Hb'|]; subst.
  refine (conv _ _ _ (tinstantiate "x" A (Hb' "x") HA) eq_refl _ _); names; same_form.
Qed.

(** ** Renaming and substituting terms *)

(** The term judgement at fixed type variables, for [⇒[ ]]. *)
Definition typesk Δ (Γ : ctx (ty 0)) (t : tm 0 0) (A : ty 0) : Prop := Δ ;; Γ ⊢ t ~ A.

(** A relation on term contexts carried under a type substitution [w]:
    the contexts' types and the payloads' types substituted. *)
Lemma crel_tsub (P Q : ctx (ty 0) -> tm 0 0 -> ty 0 -> Prop) (σ : sub 0 0 0) Γ Γ' (w : tsub 0 0) :
  (forall t A, P Γ' t A -> Q (ctx_subst w Γ') (tsubst w t) (subst w A)) ->
  σ ∷ Γ ⇒[P] Γ' -> pmap_tsubst w σ ∷ (ctx_subst w Γ) ⇒[Q] (ctx_subst w Γ').
Proof.
  intros Hf Hσ; refine (crel_cmap (T := tm 0) P Q (subst w) (fun t => tsubst w t) σ (pmap_tsubst w σ) Γ Γ' Hf _ Hσ).
  intros v; names; same_form.
Qed.

Theorem trenaming {Δ Γ t A} :
  Δ ;; Γ ⊢ t ~ A -> forall (σ : sub 0 0 0) Γ', σ ∷ Γ ⇒[is_var] Γ' -> Δ ;; Γ' ⊢ subst σ t ~ A.
Proof.
  induction 1 as [Δ Γ v A Hv|Δ Γ A b B HA _ IH|Δ Γ t u A B _ IHt _ IHu|Δ Γ b B _ IH|Δ Γ t B A _ IH HA];
    intros σ Γ' Hσ.
  - destruct (Hσ v A Hv) as [w [E Hw] ]; rewrite E; constructor; exact Hw.
  - cbn; constructor; [exact HA|intros x].
    refine (conv _ _ _ (IH x ⟦ x | R \ x | R[σ] ⟧ (Γ' & x ~ A)%ctx _) eq_refl _ eq_refl); names; first [assumption|same_form].
  - cbn; econstructor; [apply IHt|apply IHu]; exact Hσ.
  - cbn; constructor; intros x.
    refine (conv _ _ _ (IH x _ _ (crel_tsub is_var is_var σ Γ Γ' ⟦ \ x as _ ⟧ _ Hσ)) eq_refl _ eq_refl);
      [intros t A [u [-> Hu] ]; exists u; split; [names; same_form|apply has_cmap, Hu]|names; same_form].
  - cbn; constructor; [apply IH, Hσ|exact HA].
Qed.

(** Weakening by a term variable [y]. *)
Corollary weakening {Δ Γ t A} y B : Δ ;; Γ ⊢ t ~ A -> Δ ;; Γ & y ~ B ⊢ subst ⟦ \ y as _ ⟧ t ~ A.
Proof.
  intros H; refine (conv _ _ _ (trenaming H ⟦ \ y as _ ⟧ (Γ & y ~ B)%ctx _) eq_refl _ eq_refl); names; same_form.
Qed.

#[local] Instance typesk_kit Δ : Kit (typesk Δ) := kit_of_ren (typesk Δ) (VAR Δ) (fun Γ t A H => trenaming H).

(** ** The substitution lemma *)

Theorem substitution {Δ Γ t A} :
  Δ ;; Γ ⊢ t ~ A -> forall (σ : sub 0 0 0) Γ', σ ∷ Γ ⇒[typesk Δ] Γ' -> Δ ;; Γ' ⊢ subst σ t ~ A.
Proof.
  induction 1 as [Δ Γ v A Hv|Δ Γ A b B HA _ IH|Δ Γ t u A B _ IHt _ IHu|Δ Γ b B _ IH|Δ Γ t B A _ IH HA];
    intros σ Γ' Hσ.
  - exact (Hσ v A Hv).
  - cbn; constructor; [exact HA|intros x].
    refine (conv _ _ _ (IH x ⟦ x | R \ x | R[σ] ⟧ (Γ' & x ~ A)%ctx _) eq_refl _ eq_refl); names; first [assumption|same_form].
  - cbn; econstructor; [apply IHt|apply IHu]; exact Hσ.
  - cbn; constructor; intros x.
    refine (conv _ _ _ (IH x _ _ (crel_tsub (typesk Δ) (typesk (Δ & x ~ tt)) σ Γ Γ' ⟦ \ x as _ ⟧ _ Hσ)) eq_refl _ eq_refl).
    + intros t A H; exact (tweakening x H).
    + names; same_form.
  - cbn; constructor; [apply IH, Hσ|exact HA].
Qed.

(** Instantiating a term variable [x]. *)
Corollary instantiate {Δ Γ t B} x u A :
  Δ ;; Γ & x ~ A ⊢ t ~ B -> Δ ;; Γ ⊢ u ~ A -> Δ ;; Γ ⊢ subst ⟦ x := u ⟧ t ~ B.
Proof.
  intros H Hu; apply (substitution H); names; exact Hu.
Qed.

(** The β-rule preserves types. *)
Theorem beta_preserve {Δ Γ A b u C} : Δ ;; Γ ⊢ app (lam A b) u ~ C -> Δ ;; Γ ⊢ subst ⟦ · := u ⟧ b ~ C.
Proof.
  intros H; inversion H as [| |t u' A' C' Hl Hu| |]; subst.
  inversion Hl as [|? ? ? _ Hb| | |]; subst.
  refine (conv _ _ _ (instantiate "x" u A' (Hb "x") Hu) eq_refl _ eq_refl); names; same_form.
Qed.
