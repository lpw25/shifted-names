(** * System F typing

    Typing for System F ([SystemF.v]) with two unordered contexts: [Δ],
    the type variables (no information: [ctx unit]), and [Γ], the term
    variables with their types.  The types in [Γ] mention the type
    variables, so a type substitution [ρ] maps them too: [Γ {{ ρ }}].
    Going under a type binder [x] weakens them past it: [Γ {{ ⟦ \ x as _ ⟧ }}].

    The metatheory: well-formedness of types under renaming and
    substitution; the type substitution lemma for typing, with its
    corollaries (weakening by a type variable, instantiation, one name
    suffices for a type binder, and the type β-rule preserving types);
    then renaming and substitution of terms, with weakening by a term
    variable, instantiation and the β-rule.  Under a type binder, a
    relation on term contexts is carried across the type weakening
    ([crel_tsub]): the substitution's payloads are weakened too,
    [σ <&> {{ ⟦ \ x as _ ⟧ }}].  [names] shows every equation between
    terms, types, adjustments and contexts. *)

From Stdlib Require Import String StrictProp.
From ShiftedNames.Core Require Import Label Var Adjustment Indexed Syntax Names NamesLaws Context
  Single SingleSubst SingleNames.
From ShiftedNames.Tests Require Import SameForm.
From ShiftedNames.Examples Require Import SystemF.

(** ** Well-formed types *)

Inductive wf (Δ : ctx unit) : ty 0 -> Prop :=
| WVAR (v : var 0) : Δ ∋ v ~ tt -> wf Δ (tyvar v)
| WARR A B : wf Δ A -> wf Δ B -> wf Δ (tyarr A B)
| WALL B : (forall x, wf (Δ & x ~ tt) (B [⟦ · \ x ⟧])) -> wf Δ (tyall B).

(** As a judgement on the type context's entries, for [⇒[ wfk ]]. *)
Definition wfk (Δ : ctx unit) (A : ty 0) (_ : unit) : Prop := wf Δ A.

Lemma wconv {Δ} A {A'} : wf Δ A -> A = A' -> wf Δ A'.
Proof. intros H <-; exact H. Qed.

Theorem wf_ren {Δ A} : wf Δ A -> forall (ρ : tsub 0 0) Δ', ρ ∷ Δ ⇒[ren] Δ' -> wf Δ' (A [ρ]).
Proof.
  induction 1 as [Δ v Hv|Δ A B _ IHA _ IHB|Δ B _ IH]; intros ρ Δ' Hρ.
  - destruct (Hρ v tt Hv) as [w [-> Hw] ]; constructor; exact Hw.
  - cbn; constructor; [apply IHA|apply IHB]; exact Hρ.
  - cbn; constructor; intros x.
    apply (wconv _ (IH x _ _ (ren_under ρ Δ Δ' x x tt Hρ))); names; same_form.
Qed.

Lemma wfk_wk : wk_stable wfk.
Proof. intros Δ A [] y [] H; exact (wf_ren H _ _ (ren_weaken _ _ _ y tt (ren_id Δ))). Qed.

Lemma wfk_var Δ (v : var 0) k : Δ ∋ v ~ k -> wfk Δ (tyvar v) k.
Proof. destruct k; apply WVAR. Qed.

Theorem wf_subst {Δ A} : wf Δ A -> forall (ρ : tsub 0 0) Δ', ρ ∷ Δ ⇒[wfk] Δ' -> wf Δ' (A [ρ]).
Proof.
  induction 1 as [Δ v Hv|Δ A B _ IHA _ IHB|Δ B _ IH]; intros ρ Δ' Hρ.
  - exact (Hρ v tt Hv).
  - cbn; constructor; [apply IHA|apply IHB]; exact Hρ.
  - cbn; constructor; intros x.
    refine (wconv _ (IH x ⟦ x | R \ x | R[ρ] ⟧ (Δ' & x ~ tt)%ctx _) _); [|names; same_form].
    apply crel_under; [apply WVAR, has_here|apply wfk_wk|exact Hρ].
Qed.

(** ** Typing *)

Reserved Notation "Δ ;; Γ ⊢ t ~ A" (at level 70, Γ at next level, t at next level).

Inductive types (Δ : ctx unit) (Γ : ctx (ty 0)) : tm 0 0 -> ty 0 -> Prop :=
| VAR (v : var 0) A : Γ ∋ v ~ A -> Δ ;; Γ ⊢ tmvar v ~ A
| LAM A b B : wf Δ A -> (forall x, Δ ;; Γ & x ~ A ⊢ b [[⟦ · \ x ⟧]] ~ B) -> Δ ;; Γ ⊢ lam A b ~ tyarr A B
| APP t u A B : Δ ;; Γ ⊢ t ~ tyarr A B -> Δ ;; Γ ⊢ u ~ A -> Δ ;; Γ ⊢ app t u ~ B
| TLAM b B :
    (forall x, Δ & x ~ tt ;; Γ {{ ⟦ \ x as _ ⟧ }} ⊢ b {{ ⟦ · \ x ⟧ }} ~ B [⟦ · \ x ⟧]) ->
    Δ ;; Γ ⊢ tlam b ~ tyall B
| TAPP t B A : Δ ;; Γ ⊢ t ~ tyall B -> wf Δ A -> Δ ;; Γ ⊢ tapp t A ~ B [⟦ · := A ⟧]
where "Δ ;; Γ ⊢ t ~ A" := (types Δ Γ t A).

(** Typing is up to equal contexts, terms and types. *)
Lemma conv {Δ Γ t A} Γ' t' A' : Δ ;; Γ ⊢ t ~ A -> Γ = Γ' -> t = t' -> A = A' -> Δ ;; Γ' ⊢ t' ~ A'.
Proof. intros H <- <- <-; exact H. Qed.

(** ** The type substitution lemma *)

Theorem tsubstitution {Δ Γ t A} :
  Δ ;; Γ ⊢ t ~ A -> forall (ρ : tsub 0 0) Δ', ρ ∷ Δ ⇒[wfk] Δ' -> Δ' ;; Γ {{ ρ }} ⊢ t {{ ρ }} ~ A [ρ].
Proof.
  induction 1 as [Δ Γ v A Hv|Δ Γ A b B HA _ IH|Δ Γ t u A B _ IHt _ IHu|Δ Γ b B _ IH|Δ Γ t B A _ IH HA];
    intros ρ Δ' Hρ.
  - refine (conv _ _ _ (VAR _ _ v _ (has_ctx_subst ρ _ _ _ Hv)) eq_refl _ eq_refl); names; same_form.
  - refine (conv _ _ _ (LAM _ _ (A [ρ]) (b {{ ρ }}) (B [ρ]) (wf_subst HA _ _ Hρ) _) eq_refl _ _);
      [|cbn; names; same_form..].
    intros x; refine (conv _ _ _ (IH x ρ Δ' Hρ) _ _ eq_refl); names; same_form.
  - refine (conv _ _ _ (APP _ _ _ _ (A [ρ]) _ (IHt _ _ Hρ) (IHu _ _ Hρ)) eq_refl _ eq_refl); cbn; names; same_form.
  - refine (conv _ _ _ (TLAM _ _ (b {{ lift ρ }}) (B [lift ρ]) _) eq_refl _ _); [|cbn; names; same_form..].
    intros x; refine (conv _ _ _ (IH x ⟦ x | R \ x | R[ρ] ⟧ (Δ' & x ~ tt)%ctx _) _ _ _).
    + apply crel_under; [apply WVAR, has_here|apply wfk_wk|exact Hρ].
    + names; same_form.
    + names; same_form.
    + names; same_form.
  - refine (conv _ _ _ (TAPP _ _ _ _ (A [ρ]) (IH _ _ Hρ) (wf_subst HA _ _ Hρ)) eq_refl _ _);
      cbn; names; same_form.
Qed.

(** ** Corollaries *)

(** Weakening by a type variable [y]. *)
Corollary tweakening {Δ Γ t A} y :
  Δ ;; Γ ⊢ t ~ A -> Δ & y ~ tt ;; Γ {{ ⟦ \ y as _ ⟧ }} ⊢ t {{ ⟦ \ y as _ ⟧ }} ~ A [⟦ \ y as _ ⟧].
Proof.
  intros H; refine (conv _ _ _ (tsubstitution H ⟦ | R \ y as _ | R[⟦⟧] ⟧ (Δ & y ~ tt)%ctx _) _ _ _).
  - apply crel_weaken; [apply wfk_wk|apply crel_id; intros v k Hv; apply wfk_var, Hv].
  - names; same_form.
  - names; same_form.
  - names; same_form.
Qed.

(** Instantiating a type variable [x]. *)
Corollary tinstantiate {Δ Γ t B} x A :
  Δ & x ~ tt ;; Γ {{ ⟦ \ x as _ ⟧ }} ⊢ t ~ B -> wf Δ A -> Δ ;; Γ ⊢ t {{ ⟦ x := A ⟧ }} ~ B [⟦ x := A ⟧].
Proof.
  intros H HA; refine (conv _ _ _ (tsubstitution H ⟦ x := A ⟧ Δ _) _ eq_refl eq_refl).
  - names; [exact HA|intros v k Hv; apply wfk_var, Hv].
  - names; same_form.
Qed.

(** A type binder can be typed by opening with one chosen name. *)
Lemma TLAM' x {Δ Γ b B} :
  Δ & x ~ tt ;; Γ {{ ⟦ \ x as _ ⟧ }} ⊢ b {{ ⟦ · \ x ⟧ }} ~ B [⟦ · \ x ⟧] -> Δ ;; Γ ⊢ tlam b ~ tyall B.
Proof.
  intros H; apply TLAM; intros y.
  refine (conv _ _ _ (tsubstitution H ⟦ x | R \ y | R[⟦⟧] ⟧ (Δ & y ~ tt)%ctx _) _ _ _).
  - apply (crel_impl ren); [apply ren_under, ren_id|intros C [] [w [-> Hw] ]; apply WVAR, Hw].
  - names; same_form.
  - names; same_form.
  - names; same_form.
Qed.

(** The type β-rule preserves types. *)
Theorem tbeta_preserve {Δ Γ b A C} : Δ ;; Γ ⊢ tapp (tlam b) A ~ C -> Δ ;; Γ ⊢ b {{ ⟦ · := A ⟧ }} ~ C.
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
  (forall t A, P Γ' t A -> Q (Γ' {{ w }})%ctx (t {{ w }}) (A [w])) ->
  σ ∷ Γ ⇒[P] Γ' -> (σ <&> {{ w }}) ∷ (Γ {{ w }})%ctx ⇒[Q] (Γ' {{ w }})%ctx.
Proof.
  intros Hf Hσ; refine (crel_cmap (T := tm 0) P Q (subst w) (fun t => t {{ w }}) σ (σ <&> {{ w }}) Γ Γ' Hf _ Hσ).
  intros v; names; same_form.
Qed.

Theorem trenaming {Δ Γ t A} :
  Δ ;; Γ ⊢ t ~ A -> forall (σ : sub 0 0 0) Γ', σ ∷ Γ ⇒[ren] Γ' -> Δ ;; Γ' ⊢ t [[σ]] ~ A.
Proof.
  induction 1 as [Δ Γ v A Hv|Δ Γ A b B HA _ IH|Δ Γ t u A B _ IHt _ IHu|Δ Γ b B _ IH|Δ Γ t B A _ IH HA];
    intros σ Γ' Hσ.
  - destruct (Hσ v A Hv) as [w [E Hw] ]; rewrite E; constructor; exact Hw.
  - cbn; constructor; [exact HA|intros x].
    refine (conv _ _ _ (IH x _ _ (ren_under σ Γ Γ' x x A Hσ)) eq_refl _ eq_refl); names; same_form.
  - cbn; econstructor; [apply IHt|apply IHu]; exact Hσ.
  - cbn; constructor; intros x.
    refine (conv _ _ _ (IH x _ _ (crel_tsub ren ren σ Γ Γ' ⟦ \ x as _ ⟧ _ Hσ)) eq_refl _ eq_refl);
      [intros t A [u [-> Hu] ]; exists u; split; [names; same_form|apply has_cmap, Hu]|names; same_form].
  - cbn; constructor; [apply IH, Hσ|exact HA].
Qed.

(** Weakening by a term variable [y]. *)
Corollary weakening {Δ Γ t A} y B : Δ ;; Γ ⊢ t ~ A -> Δ ;; Γ & y ~ B ⊢ t [[⟦ \ y as _ ⟧]] ~ A.
Proof.
  intros H; refine (conv _ _ _ (trenaming H _ _ (ren_weaken _ _ _ y B (ren_id Γ))) eq_refl _ eq_refl).
  names; same_form.
Qed.

Lemma typesk_wk Δ : wk_stable (typesk Δ).
Proof. intros Γ t A y B H; exact (weakening y B H). Qed.

(** ** The substitution lemma *)

Theorem substitution {Δ Γ t A} :
  Δ ;; Γ ⊢ t ~ A -> forall (σ : sub 0 0 0) Γ', σ ∷ Γ ⇒[typesk Δ] Γ' -> Δ ;; Γ' ⊢ t [[σ]] ~ A.
Proof.
  induction 1 as [Δ Γ v A Hv|Δ Γ A b B HA _ IH|Δ Γ t u A B _ IHt _ IHu|Δ Γ b B _ IH|Δ Γ t B A _ IH HA];
    intros σ Γ' Hσ.
  - exact (Hσ v A Hv).
  - cbn; constructor; [exact HA|intros x].
    refine (conv _ _ _ (IH x _ _ (crel_under (T := tm 0) (typesk Δ) σ Γ Γ' x x A _ (typesk_wk Δ) Hσ)) eq_refl _ eq_refl).
    + apply VAR, has_here.
    + names; same_form.
  - cbn; econstructor; [apply IHt|apply IHu]; exact Hσ.
  - cbn; constructor; intros x.
    refine (conv _ _ _ (IH x _ _ (crel_tsub (typesk Δ) (typesk (Δ & x ~ tt)) σ Γ Γ' ⟦ \ x as _ ⟧ _ Hσ)) eq_refl _ eq_refl).
    + intros t A H; exact (tweakening x H).
    + names; same_form.
  - cbn; constructor; [apply IH, Hσ|exact HA].
Qed.

(** Instantiating a term variable [x]. *)
Corollary instantiate {Δ Γ t B} x u A :
  Δ ;; Γ & x ~ A ⊢ t ~ B -> Δ ;; Γ ⊢ u ~ A -> Δ ;; Γ ⊢ t [[⟦ x := u ⟧]] ~ B.
Proof.
  intros H Hu; apply (substitution H); names; [exact Hu|intros v C Hv; apply VAR, Hv].
Qed.

(** The β-rule preserves types. *)
Theorem beta_preserve {Δ Γ A b u C} : Δ ;; Γ ⊢ app (lam A b) u ~ C -> Δ ;; Γ ⊢ b [[ ⟦ · := u ⟧ ]] ~ C.
Proof.
  intros H; inversion H as [| |t u' A' C' Hl Hu| |]; subst.
  inversion Hl as [|? ? ? _ Hb| | |]; subst.
  refine (conv _ _ _ (instantiate "x" u A' (Hb "x") Hu) eq_refl _ eq_refl); names; same_form.
Qed.
