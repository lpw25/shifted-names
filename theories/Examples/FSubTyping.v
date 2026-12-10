(** * System F<: with records and patterns: typing and type safety

    POPLmark parts 2A and 2B, for the language of [FSub.v] with the
    subtyping of [FSubSub.v].  Typing has the type variables' bounds in
    a telescope [Δ] and the term variables' types in an unordered
    context [Γ], as in [SystemFTyping.v]: [Δ ;; Γ ⊢ t ~ A].

    A pattern [k] is typed against a stack of types, as it is matched
    against a stack of values: [pty Δ Γ k As B] says that [k] takes a
    stack of values of types [As] to a body of type [B].  [pvar A k]
    takes a value of type [A], exactly, and [prcd ls k] a record of type
    exactly [{ls : As}], its labels distinct, as in POPLmark; the value
    matched may have any subtype, by subsumption.  A pattern is matched
    by [pm], which substitutes each value as it is bound.

    The metatheory: renaming, substitution of terms and substitution of
    types along the relation [subk] of [FSubSub.v] (an entry goes to a
    type below its bound), for terms and patterns together; inversion
    of values; then progress and preservation.  Progress for a [plet]
    goes by induction on the size of the stack's types, as the pattern
    shrinks only after a substitution. *)

From Stdlib Require Import Arith List StrictProp Lia String.
From ShiftedNames.Core Require Import Label Var Adjustment Scoped Indexed Syntax Names GPMap NamesLaws Tele
  Context Single SingleSubst SingleNames TeleRel Renaming.
From ShiftedNames.Core Require TeleNorm.
From ShiftedNames.Tests Require Import SameForm.
From ShiftedNames.Examples Require Import FSub FSubSub.
Import ListNotations.

(** The record type of fields [fs], in order. *)
Fixpoint mk_rcd (fs : list (string * ty 0)) : ty 0 :=
  match fs with
  | [] => trnil
  | f :: fs' => trcons (fst f) (snd f) (mk_rcd fs')
  end.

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
| T_RNil : Δ ;; Γ ⊢ rnil ~ trnil
| T_RCons l t r A R : Δ ;; Γ ⊢ t ~ A -> Δ ;; Γ ⊢ r ~ R -> Δ ;; Γ ⊢ rcons l t r ~ trcons l A R
| T_Proj t l R A : Δ ;; Γ ⊢ t ~ R -> rlook l R = Some A -> Δ ;; Γ ⊢ proj t l ~ A
| T_Let t k A B : Δ ;; Γ ⊢ t ~ A -> pty Δ Γ k (A :: nil) B -> Δ ;; Γ ⊢ plet t k ~ B
| T_Sub t A B : Δ ;; Γ ⊢ t ~ A -> Δ ⊢ A <: B -> Δ ;; Γ ⊢ t ~ B
with pty (Δ : tctx) (Γ : ctx (ty 0)) : tm 0 0 -> list (ty 0) -> ty 0 -> Prop :=
| P_Body k B : Δ ;; Γ ⊢ k ~ B -> pty Δ Γ k nil B
| P_Var A k As B : (forall x, pty Δ (Γ & x ~ A) (subst ⟦ · \ x ⟧ k) As B) -> pty Δ Γ (pvar A k) (A :: As) B
| P_Rcd fs k As B :
    NoDup (map fst fs) -> pty Δ Γ k (map snd fs ++ As) B -> pty Δ Γ (prcd (map fst fs) k) (mk_rcd fs :: As) B
where "Δ ;; Γ ⊢ t ~ A" := (types Δ Γ t A).

Scheme types_mut := Induction for types Sort Prop
  with pty_mut := Induction for pty Sort Prop.
Combined Scheme typing_mut from types_mut, pty_mut.

(** Typing is up to equal contexts, terms and types. *)
Lemma conv {Δ Γ t A} Γ' t' A' : Δ ;; Γ ⊢ t ~ A -> Γ = Γ' -> t = t' -> A = A' -> Δ ;; Γ' ⊢ t' ~ A'.
Proof. intros H <- <- <-; exact H. Qed.

Lemma pconv {Δ Γ k As B} Γ' k' As' B' : pty Δ Γ k As B -> Γ = Γ' -> k = k' -> As = As' -> B = B' -> pty Δ Γ' k' As' B'.
Proof. intros H <- <- <- <-; exact H. Qed.

(** ** Renaming terms *)

(** A relation on term contexts carried under a type substitution [w]. *)
Lemma crel_tsub (P Q : ctx (ty 0) -> tm 0 0 -> ty 0 -> Prop) (σ : sub 0 0 0) Γ Γ' (w : tsub 0 0) :
  (forall t A, P Γ' t A -> Q (ctx_subst w Γ') (tsubst w t) (subst w A)) ->
  σ ∷ Γ ⇒[P] Γ' -> pmap_tsubst w σ ∷ (ctx_subst w Γ) ⇒[Q] (ctx_subst w Γ').
Proof.
  intros Hf Hσ; refine (crel_cmap (T := tm 0) P Q (subst w) (fun t => tsubst w t) σ (pmap_tsubst w σ) Γ Γ' Hf _ Hσ).
  intros v; names; same_form.
Qed.

Theorem trenaming Δ Γ :
  (forall t A, Δ ;; Γ ⊢ t ~ A -> forall (σ : sub 0 0 0) Γ', σ ∷ Γ ⇒[ren] Γ' -> Δ ;; Γ' ⊢ subst σ t ~ A) /\
  (forall k As B, pty Δ Γ k As B -> forall (σ : sub 0 0 0) Γ', σ ∷ Γ ⇒[ren] Γ' -> pty Δ Γ' (subst σ k) As B).
Proof.
  revert Δ Γ; apply typing_mut.
  - intros Δ Γ v A Hv σ Γ' Hσ; destruct (Hσ v A Hv) as [w [E Hw] ]; rewrite E; apply T_Var, Hw.
  - intros Δ Γ A b B _ IH σ Γ' Hσ; cbn; apply T_Abs; intros x.
    refine (conv _ _ _ (IH x ⟦ x | R \ x | R[σ] ⟧ (Γ' & x ~ A)%ctx _) eq_refl _ eq_refl); names; same_form.
  - intros Δ Γ t u A B _ IHt _ IHu σ Γ' Hσ; cbn; apply (T_App _ _ _ _ A); [apply IHt|apply IHu]; exact Hσ.
  - intros Δ Γ A b B _ IH σ Γ' Hσ; cbn; apply T_TAbs; intros x.
    refine (conv _ _ _ (IH x _ _ (crel_tsub ren ren σ Γ Γ' ⟦ \ x as _ ⟧ _ Hσ)) eq_refl _ eq_refl);
      [intros t A' [u [-> Hu] ]; exists u; split; [names; same_form|apply has_cmap, Hu]|names; same_form].
  - intros Δ Γ t A B C _ IH HC σ Γ' Hσ; cbn; apply (T_TApp _ _ _ A); [apply IH, Hσ|exact HC].
  - intros Δ Γ σ Γ' Hσ; apply T_RNil.
  - intros Δ Γ l t r A R _ IHt _ IHr σ Γ' Hσ; cbn; apply T_RCons; [apply IHt|apply IHr]; exact Hσ.
  - intros Δ Γ t l R A _ IH Hl σ Γ' Hσ; cbn; apply (T_Proj _ _ _ _ R); [apply IH, Hσ|exact Hl].
  - intros Δ Γ t k A B _ IHt _ IHk σ Γ' Hσ; cbn; apply (T_Let _ _ _ _ A); [apply IHt|apply IHk]; exact Hσ.
  - intros Δ Γ t A B _ IH HB σ Γ' Hσ; apply (T_Sub _ _ _ A); [apply IH, Hσ|exact HB].
  - intros Δ Γ k B _ IH σ Γ' Hσ; apply P_Body, IH, Hσ.
  - intros Δ Γ A k As B _ IH σ Γ' Hσ; cbn; apply P_Var; intros x.
    refine (pconv _ _ _ _ (IH x ⟦ x | R \ x | R[σ] ⟧ (Γ' & x ~ A)%ctx _) eq_refl _ eq_refl eq_refl);
      names; same_form.
  - intros Δ Γ fs k As B Hd _ IH σ Γ' Hσ; cbn; apply P_Rcd; [exact Hd|apply IH, Hσ].
Qed.

(** Weakening by a term variable [y]. *)
Corollary weakening {Δ Γ t A} y B : Δ ;; Γ ⊢ t ~ A -> Δ ;; Γ & y ~ B ⊢ subst ⟦ \ y as _ ⟧ t ~ A.
Proof.
  intros H; refine (conv _ _ _ (proj1 (trenaming _ _) _ _ H ⟦ \ y as _ ⟧ (Γ & y ~ B)%ctx _) eq_refl _ eq_refl);
    names; same_form.
Qed.

(** The term judgement at fixed type variables, for [⇒[ ]]. *)
Definition typesk Δ (Γ : ctx (ty 0)) (t : tm 0 0) (A : ty 0) : Prop := Δ ;; Γ ⊢ t ~ A.

Lemma typesk_wk Δ : wk_stable (typesk Δ).
Proof. intros Γ t A y B H; exact (weakening y B H). Qed.

#[local] Instance typesk_kit Δ : Kit (typesk Δ) := {| kit_var := T_Var Δ; kit_wk := typesk_wk Δ |}.

(** ** Substituting types *)

Definition rsubst (ρ : tsub 0 0) (fs : list (string * ty 0)) : list (string * ty 0) :=
  map (fun f => (fst f, subst ρ (snd f))) fs.

Lemma mk_rcd_subst ρ fs : subst ρ (mk_rcd fs) = mk_rcd (rsubst ρ fs).
Proof.
  induction fs as [|f fs IH]; [reflexivity|].
  unfold rsubst; cbn [map mk_rcd fst snd]; fold (rsubst ρ fs); rewrite <- IH; reflexivity.
Qed.

Lemma map_fst_rsubst ρ fs : map fst (rsubst ρ fs) = map fst fs.
Proof. unfold rsubst; rewrite map_map; reflexivity. Qed.

Lemma map_snd_rsubst ρ fs : map snd (rsubst ρ fs) = map (subst ρ) (map snd fs).
Proof. unfold rsubst; rewrite !map_map; reflexivity. Qed.

Theorem tsubstitution Δ Γ :
  (forall t A, Δ ;; Γ ⊢ t ~ A ->
     forall (ρ : tsub 0 0) Δ', trel subk ρ Δ Δ' -> Δ' ;; ctx_subst ρ Γ ⊢ tsubst ρ t ~ subst ρ A) /\
  (forall k As B, pty Δ Γ k As B ->
     forall (ρ : tsub 0 0) Δ', trel subk ρ Δ Δ' -> pty Δ' (ctx_subst ρ Γ) (tsubst ρ k) (map (subst ρ) As) (subst ρ B)).
Proof.
  revert Δ Γ; apply typing_mut.
  - intros Δ Γ v A Hv ρ Δ' Hρ.
    refine (conv _ _ _ (T_Var _ _ v _ (has_ctx_subst ρ _ _ _ Hv)) eq_refl _ eq_refl); names; same_form.
  - intros Δ Γ A b B _ IH ρ Δ' Hρ.
    refine (conv _ _ _ (T_Abs _ _ (subst ρ A) (tsubst ρ b) (subst ρ B) _) eq_refl _ _); [|cbn; names; same_form..].
    intros x; refine (conv _ _ _ (IH x ρ Δ' Hρ) _ _ eq_refl); names; same_form.
  - intros Δ Γ t u A B _ IHt _ IHu ρ Δ' Hρ.
    refine (conv _ _ _ (T_App _ _ _ _ (subst ρ A) _ (IHt _ _ Hρ) (IHu _ _ Hρ)) eq_refl _ eq_refl); cbn; names; same_form.
  - intros Δ Γ A b B _ IH ρ Δ' Hρ.
    refine (conv _ _ _ (T_TAbs _ _ (subst ρ A) (tsubst (lift ρ) b) (subst (lift ρ) B) _) eq_refl _ _); [|cbn; names; same_form..].
    intros x; refine (conv _ _ _ (IH x ⟦ x | R \ x | R[ρ] ⟧ (tcons Δ' x (subst ρ A)) _) _ _ _); names; same_form.
  - intros Δ Γ t A B C _ IH HC ρ Δ' Hρ.
    refine (conv _ _ _ (T_TApp _ _ _ (subst ρ A) (subst (lift ρ) B) (subst ρ C) _ (sub_subst HC _ _ Hρ)) eq_refl _ _);
      [refine (conv _ _ _ (IH _ _ Hρ) eq_refl eq_refl _)|..]; cbn; names; same_form.
  - intros Δ Γ ρ Δ' Hρ; apply T_RNil.
  - intros Δ Γ l t r A R _ IHt _ IHr ρ Δ' Hρ; cbn; apply T_RCons; [apply IHt|apply IHr]; exact Hρ.
  - intros Δ Γ t l R A _ IH Hl ρ Δ' Hρ; cbn; apply (T_Proj _ _ _ _ (subst ρ R)); [apply IH, Hρ|apply rlook_subst, Hl].
  - intros Δ Γ t k A B _ IHt _ IHk ρ Δ' Hρ; cbn; apply (T_Let _ _ _ _ (subst ρ A)); [apply IHt|apply IHk]; exact Hρ.
  - intros Δ Γ t A B _ IH HB ρ Δ' Hρ; apply (T_Sub _ _ _ (subst ρ A)); [apply IH, Hρ|apply (sub_subst HB _ _ Hρ)].
  - intros Δ Γ k B _ IH ρ Δ' Hρ; apply P_Body, IH, Hρ.
  - intros Δ Γ A k As B _ IH ρ Δ' Hρ.
    refine (pconv _ _ _ _ (P_Var _ _ (subst ρ A) (tsubst ρ k) (map (subst ρ) As) (subst ρ B) _)
              eq_refl _ eq_refl eq_refl); [|cbn; names; same_form].
    intros x; refine (pconv _ _ _ _ (IH x ρ Δ' Hρ) _ _ eq_refl eq_refl); names; same_form.
  - intros Δ Γ fs k As B Hd _ IH ρ Δ' Hρ.
    refine (pconv _ _ _ _ (P_Rcd _ _ (rsubst ρ fs) (tsubst ρ k) (map (subst ρ) As) (subst ρ B) _ _)
              eq_refl _ _ eq_refl).
    + rewrite map_fst_rsubst; exact Hd.
    + rewrite map_snd_rsubst, <- map_app; apply IH, Hρ.
    + rewrite map_fst_rsubst; reflexivity.
    + exact (f_equal2 cons (eq_sym (mk_rcd_subst ρ fs)) eq_refl).
Qed.

(** Weakening by a type variable [y]. *)
Corollary tweakening {Δ Γ t A} y B :
  Δ ;; Γ ⊢ t ~ A -> tcons Δ y B ;; ctx_subst ⟦ \ y as _ ⟧ Γ ⊢ tsubst ⟦ \ y as _ ⟧ t ~ subst ⟦ \ y as _ ⟧ A.
Proof. intros H; apply (proj1 (tsubstitution _ _) _ _ H); names. Qed.

(** Instantiating a type variable [x] with a type [C] below its bound. *)
Corollary tinstantiate {Δ Γ t B x Q} C :
  tcons Δ x Q ;; ctx_subst ⟦ \ x as _ ⟧ Γ ⊢ t ~ B -> Δ ⊢ C <: Q -> Δ ;; Γ ⊢ tsubst ⟦ x := C ⟧ t ~ subst ⟦ x := C ⟧ B.
Proof.
  intros H HC; refine (conv _ _ _ (proj1 (tsubstitution _ _) _ _ H ⟦ x := C ⟧ Δ _) _ eq_refl eq_refl); names; same_form.
Qed.

(** ** Substituting terms *)

Theorem substitution Δ Γ :
  (forall t A, Δ ;; Γ ⊢ t ~ A -> forall (σ : sub 0 0 0) Γ', σ ∷ Γ ⇒[typesk Δ] Γ' -> Δ ;; Γ' ⊢ subst σ t ~ A) /\
  (forall k As B, pty Δ Γ k As B ->
     forall (σ : sub 0 0 0) Γ', σ ∷ Γ ⇒[typesk Δ] Γ' -> pty Δ Γ' (subst σ k) As B).
Proof.
  revert Δ Γ; apply typing_mut.
  - intros Δ Γ v A Hv σ Γ' Hσ; exact (Hσ v A Hv).
  - intros Δ Γ A b B _ IH σ Γ' Hσ; cbn; apply T_Abs; intros x.
    refine (conv _ _ _ (IH x ⟦ x | R \ x | R[σ] ⟧ (Γ' & x ~ A)%ctx _) eq_refl _ eq_refl); names; same_form.
  - intros Δ Γ t u A B _ IHt _ IHu σ Γ' Hσ; cbn; apply (T_App _ _ _ _ A); [apply IHt|apply IHu]; exact Hσ.
  - intros Δ Γ A b B _ IH σ Γ' Hσ; cbn; apply T_TAbs; intros x.
    refine (conv _ _ _ (IH x _ _ (crel_tsub (typesk Δ) (typesk (tcons Δ x A)) σ Γ Γ' ⟦ \ x as _ ⟧ _ Hσ))
              eq_refl _ eq_refl).
    + intros t A' H; exact (tweakening x A H).
    + names; same_form.
  - intros Δ Γ t A B C _ IH HC σ Γ' Hσ; cbn; apply (T_TApp _ _ _ A); [apply IH, Hσ|exact HC].
  - intros Δ Γ σ Γ' Hσ; apply T_RNil.
  - intros Δ Γ l t r A R _ IHt _ IHr σ Γ' Hσ; cbn; apply T_RCons; [apply IHt|apply IHr]; exact Hσ.
  - intros Δ Γ t l R A _ IH Hl σ Γ' Hσ; cbn; apply (T_Proj _ _ _ _ R); [apply IH, Hσ|exact Hl].
  - intros Δ Γ t k A B _ IHt _ IHk σ Γ' Hσ; cbn; apply (T_Let _ _ _ _ A); [apply IHt|apply IHk]; exact Hσ.
  - intros Δ Γ t A B _ IH HB σ Γ' Hσ; apply (T_Sub _ _ _ A); [apply IH, Hσ|exact HB].
  - intros Δ Γ k B _ IH σ Γ' Hσ; apply P_Body, IH, Hσ.
  - intros Δ Γ A k As B _ IH σ Γ' Hσ; cbn; apply P_Var; intros x.
    refine (pconv _ _ _ _ (IH x ⟦ x | R \ x | R[σ] ⟧ (Γ' & x ~ A)%ctx _) eq_refl _ eq_refl eq_refl);
      names; same_form.
  - intros Δ Γ fs k As B Hd _ IH σ Γ' Hσ; cbn; apply P_Rcd; [exact Hd|apply IH, Hσ].
Qed.

(** Instantiating a term variable [x], in a term and in a pattern. *)
Corollary instantiate {Δ Γ t B} x u A :
  Δ ;; Γ & x ~ A ⊢ t ~ B -> Δ ;; Γ ⊢ u ~ A -> Δ ;; Γ ⊢ subst ⟦ x := u ⟧ t ~ B.
Proof. intros H Hu; apply (proj1 (substitution _ _) _ _ H); names. Qed.

Corollary pinstantiate {Δ Γ k As B} x u A :
  pty Δ (Γ & x ~ A) k As B -> Δ ;; Γ ⊢ u ~ A -> pty Δ Γ (subst ⟦ x := u ⟧ k) As B.
Proof. intros H Hu; apply (proj2 (substitution _ _) _ _ _ H); names. Qed.

(** ** Evaluation *)

Fixpoint value {N K} (t : tm N K) : Prop :=
  match t with
  | abs _ _ | tabs _ _ | rnil => True
  | rcons _ t r => value t /\ value r
  | _ => False
  end.

(** The fields [ls] of a record, in order. *)
Fixpoint fields (ls : list string) (r : tm 0 0) : option (list (tm 0 0)) :=
  match ls with
  | [] => Some nil
  | l :: ls' =>
      match field l r, fields ls' r with
      | Some u, Some us => Some (u :: us)
      | _, _ => None
      end
  end.

(** Matching a pattern [k] against a stack of values [vs] gives [t]. *)
Inductive pm : list (tm 0 0) -> tm 0 0 -> tm 0 0 -> Prop :=
| PM_Nil k : pm nil k k
| PM_Var v vs A k t : pm vs (subst ⟦ · := v ⟧ k) t -> pm (v :: vs) (pvar A k) t
| PM_Rcd r vs ls k us t : fields ls r = Some us -> pm (us ++ vs) k t -> pm (r :: vs) (prcd ls k) t.

Inductive step : tm 0 0 -> tm 0 0 -> Prop :=
| E_AppAbs A b v : value v -> step (app (abs A b) v) (subst ⟦ · := v ⟧ b)
| E_App1 t t' u : step t t' -> step (app t u) (app t' u)
| E_App2 v u u' : value v -> step u u' -> step (app v u) (app v u')
| E_TAppTAbs A b C : step (tapp (tabs A b) C) (tsubst ⟦ · := C ⟧ b)
| E_TApp t t' C : step t t' -> step (tapp t C) (tapp t' C)
| E_RCons1 l t t' r : step t t' -> step (rcons l t r) (rcons l t' r)
| E_RCons2 l v r r' : value v -> step r r' -> step (rcons l v r) (rcons l v r')
| E_ProjRcd r l u : value r -> field l r = Some u -> step (proj r l) u
| E_Proj t t' l : step t t' -> step (proj t l) (proj t' l)
| E_LetV v k t : value v -> pm (v :: nil) k t -> step (plet v k) t
| E_Let t t' k : step t t' -> step (plet t k) (plet t' k).

(** ** Inversion *)

Lemma sub_arr_inv_r {Δ S A B} : Δ ⊢ S <: arr A B -> (exists v, S = tyvar v) \/ exists A' B', S = arr A' B'.
Proof.
  intros H; remember (arr A B) as T eqn:E; destruct H; try discriminate;
    [right; eexists _, _; exact E|left; eexists; reflexivity|right; eexists _, _; reflexivity].
Qed.

Lemma sub_all_inv_r {Δ S A B} : Δ ⊢ S <: all A B -> (exists v, S = tyvar v) \/ exists A' B', S = all A' B'.
Proof.
  intros H; remember (all A B) as T eqn:E; destruct H; try discriminate;
    [right; eexists _, _; exact E|left; eexists; reflexivity|right; eexists _, _; reflexivity].
Qed.

(** A value has no type variable as type. *)
Lemma value_not_tyvar {Δ Γ t T} : Δ ;; Γ ⊢ t ~ T -> value t -> forall w, T <> tyvar w.
Proof.
  induction 1 as [| | | | | | | | |Δ Γ t A B _ IH HB]; intros Hv w E; try discriminate; try contradiction.
  subst; destruct (sub_var_tail HB I) as [ [v ->]| ->]; exact (IH Hv _ eq_refl).
Qed.

Lemma abs_inv {Δ Γ t T A B} : Δ ;; Γ ⊢ t ~ T -> value t -> Δ ⊢ T <: arr A B ->
  exists S1 b S2, t = abs S1 b /\ Δ ⊢ A <: S1 /\ (forall x, Δ ;; Γ & x ~ S1 ⊢ subst ⟦ · \ x ⟧ b ~ S2) /\ Δ ⊢ S2 <: B.
Proof.
  intros H; revert A B; induction H as [|Δ Γ S1 b S2 Hb| |Δ Γ S1 b S2 _ _| | |Δ Γ l t r A0 R| | |Δ Γ t T0 T _ IH HT];
    intros X Y Hv HS; try contradiction.
  - destruct (sub_inv_arr HS) as [E|[A' [B' [E [HA HB] ] ] ] ]; [discriminate|injection E as <- <-].
    exists S1, b, S2; split; [reflexivity|split; [exact HA|split; [exact Hb|exact HB] ] ].
  - destruct (sub_arr_inv_r HS) as [ [w E]|[A' [B' E] ] ]; discriminate.
  - destruct (sub_arr_inv_r HS) as [ [w E]|[A' [B' E] ] ]; discriminate.
  - destruct (sub_arr_inv_r HS) as [ [w E]|[A' [B' E] ] ]; discriminate.
  - exact (IH _ _ Hv (sub_trans HT HS)).
Qed.

Lemma tabs_inv {Δ Γ t T A B} : Δ ;; Γ ⊢ t ~ T -> value t -> Δ ⊢ T <: all A B ->
  exists S1 b S2, t = tabs S1 b /\ Δ ⊢ A <: S1 /\
    (forall x, tcons Δ x S1 ;; ctx_subst ⟦ \ x as _ ⟧ Γ ⊢ tsubst ⟦ · \ x ⟧ b ~ subst ⟦ · \ x ⟧ S2) /\
    (forall x, tcons Δ x A ⊢ subst ⟦ · \ x ⟧ S2 <: subst ⟦ · \ x ⟧ B).
Proof.
  intros H; revert A B; induction H as [|Δ Γ S1 b S2 _| |Δ Γ S1 b S2 Hb| | |Δ Γ l t r A0 R| | |Δ Γ t T0 T _ IH HT];
    intros X Y Hv HS; try contradiction.
  - destruct (sub_all_inv_r HS) as [ [w E]|[A' [B' E] ] ]; discriminate.
  - destruct (sub_inv_all HS) as [E|[A' [B' [E [HA HB] ] ] ] ]; [discriminate|injection E as <- <-].
    exists S1, b, S2; split; [reflexivity|split; [exact HA|split; [exact Hb|exact HB] ] ].
  - destruct (sub_all_inv_r HS) as [ [w E]|[A' [B' E] ] ]; discriminate.
  - destruct (sub_all_inv_r HS) as [ [w E]|[A' [B' E] ] ]; discriminate.
  - exact (IH _ _ Hv (sub_trans HT HS)).
Qed.

Lemma value_field {N K} (r : tm N K) l u : value r -> field l r = Some u -> value u.
Proof.
  induction r as [| | | | | |? ? l' t _ r IH| | | |]; try discriminate; intros [Ht Hr]; cbn [field].
  destruct (String.eqb l l'); [intros E; injection E as <-; exact Ht|exact (IH u Hr)].
Qed.

(** The field [l] of a record value of a type with a field [l]. *)
Lemma rcd_field {Δ Γ t T l A} : Δ ;; Γ ⊢ t ~ T -> value t -> rlook l T = Some A ->
  exists u, field l t = Some u /\ Δ ;; Γ ⊢ u ~ A.
Proof.
  intros H; revert A; induction H as [| | | | | |Δ Γ l' t r A' R Ht _ _ IHr| | |Δ Γ t T0 T Ht IH HT];
    intros X Hv Hl; try discriminate; try contradiction.
  - cbn [field rlook] in *; destruct (String.eqb l l'); [injection Hl as <-; exists t; split; [reflexivity|exact Ht]|].
    exact (IHr _ (proj2 Hv) Hl).
  - destruct (sub_rlook HT l X Hl) as [ [w ->]|[W [HW HWA] ] ]; [contradiction (value_not_tyvar Ht Hv w eq_refl)|].
    destruct (IH _ Hv HW) as [u [Hu HuW] ]; exists u; split; [exact Hu|exact (T_Sub _ _ _ _ _ HuW HWA)].
Qed.

Lemma rlook_mk_rcd fs l A : NoDup (map fst fs) -> In (l, A) fs -> rlook l (mk_rcd fs) = Some A.
Proof.
  induction fs as [|[l' A'] fs IH]; intros Hd Hin; [destruct Hin|].
  inversion Hd as [|? ? Hn Hd']; subst; cbn [mk_rcd rlook fst snd].
  destruct Hin as [E|Hin]; [injection E as <- <-; rewrite String.eqb_refl; reflexivity|].
  destruct (String.eqb_spec l l') as [->|_]; [|exact (IH Hd' Hin)].
  contradiction (Hn (in_map fst _ _ Hin)).
Qed.

(** The fields of a record value of type [mk_rcd fs]. *)
Lemma rcd_fields {Δ Γ r T} fs : Δ ;; Γ ⊢ r ~ T -> value r -> (forall l A, In (l, A) fs -> rlook l T = Some A) ->
  exists us, fields (map fst fs) r = Some us /\ Forall2 (fun u A => value u /\ Δ ;; Γ ⊢ u ~ A) us (map snd fs).
Proof.
  intros H Hv; induction fs as [|[l A] fs IH]; intros Hfs; [exists []; split; [reflexivity|constructor]|].
  destruct (rcd_field H Hv (Hfs l A (or_introl eq_refl))) as [u [Hu HuA] ].
  destruct (IH (fun l' A' Hin => Hfs l' A' (or_intror Hin))) as [us [Hus Hall] ].
  exists (u :: us); cbn [map fields fst snd]; rewrite Hu, Hus; split; [reflexivity|].
  constructor; [split; [exact (value_field r l u Hv Hu)|exact HuA]|exact Hall].
Qed.

(** ** Matching *)

(** The size of the types on a stack: a pattern takes one of them apart. *)
Fixpoint tw (A : ty 0) : nat :=
  match A with
  | trcons _ A R => S (tw A + tw R)
  | _ => 1
  end.

Definition sw (As : list (ty 0)) : nat := fold_right (fun A n => tw A + n) 0 As.

Lemma tw_pos A : 0 < tw A.
Proof. destruct A; cbn [tw]; lia. Qed.

Lemma sw_app As As' : sw (As ++ As') = sw As + sw As'.
Proof. induction As as [|A As IH]; cbn [List.app sw fold_right]; [reflexivity|]; unfold sw in *; rewrite IH; lia. Qed.

Lemma sw_mk_rcd fs : sw (map snd fs) < tw (mk_rcd fs).
Proof. induction fs as [|f fs IH]; cbn [map mk_rcd tw]; unfold sw in *; cbn [fold_right]; lia. Qed.

Lemma pm_exists {Δ Γ B} n : forall As k vs, sw As <= n -> pty Δ Γ k As B ->
  Forall2 (fun v A => value v /\ Δ ;; Γ ⊢ v ~ A) vs As -> exists t, pm vs k t.
Proof.
  induction n as [|n IHn]; intros [|A As] k vs Hn Hk Hvs;
    try (inversion Hvs; subst; exists k; constructor);
    [pose proof (tw_pos A); cbn [sw fold_right] in Hn; lia|].
  inversion Hvs as [|v A' vs' As' [Hv HvA] Hvs']; subst.
  inversion Hk as [|A' k0 As' B' Hk0|fs k0 As' B' Hd Hk0]; subst; cbn [sw fold_right] in Hn; fold (sw As) in Hn.
  - destruct (IHn As (subst ⟦ · := v ⟧ k0) vs') as [t Ht];
      [pose proof (tw_pos A); lia|refine (pconv _ _ _ _ (pinstantiate "x"%string v _ (Hk0 "x"%string) HvA) _ _ eq_refl eq_refl); names; same_form|exact Hvs'|].
    exists t; apply PM_Var, Ht.
  - destruct (rcd_fields fs HvA Hv (fun l A' Hin => rlook_mk_rcd fs l A' Hd Hin)) as [us [Hus Hall] ].
    destruct (IHn (map snd fs ++ As) k0 (us ++ vs')) as [t Ht];
      [rewrite sw_app; pose proof (sw_mk_rcd fs); lia|exact Hk0|apply Forall2_app; assumption|].
    exists t; exact (PM_Rcd _ _ _ _ _ _ Hus Ht).
Qed.

Lemma pm_preserve {Δ Γ vs k t} : pm vs k t -> forall As B, pty Δ Γ k As B ->
  Forall2 (fun v A => value v /\ Δ ;; Γ ⊢ v ~ A) vs As -> Δ ;; Γ ⊢ t ~ B.
Proof.
  induction 1 as [k|v vs A k t _ IH|r vs ls k us t Hus _ IH]; intros As B Hk Hvs.
  - inversion Hvs; subst; inversion Hk; subst; assumption.
  - inversion Hvs as [|? A' ? As' [Hv HvA] Hvs']; subst.
    inversion Hk as [|? k0 ? ? Hk0|]; subst.
    apply (IH As'); [|exact Hvs'].
    refine (pconv _ _ _ _ (pinstantiate "x"%string v _ (Hk0 "x"%string) HvA) _ _ eq_refl eq_refl); names; same_form.
  - inversion Hvs as [|? A' ? As' [Hv HvA] Hvs']; subst.
    inversion Hk as [| |fs k0 ? ? Hd Hk0]; subst.
    destruct (rcd_fields fs HvA Hv (fun l A' Hin => rlook_mk_rcd fs l A' Hd Hin)) as [us' [Hus' Hall] ].
    rewrite Hus in Hus'; injection Hus' as <-.
    apply (IH _ _ Hk0), Forall2_app; assumption.
Qed.

(** ** Progress and preservation *)

Theorem progress {Δ t T} : Δ ;; ∅ ⊢ t ~ T -> value t \/ exists t', step t t'.
Proof.
  intros H; remember ∅%ctx as Γ eqn:EΓ.
  induction H as [Δ Γ v A Hv|Δ Γ A b B _|Δ Γ t u A B Ht IHt Hu IHu|Δ Γ A b B _|Δ Γ t A B C Ht IH HC|Δ Γ
                 |Δ Γ l t r A R _ IHt _ IHr|Δ Γ t l R A Ht IH Hl|Δ Γ t k A B Ht IH Hk|Δ Γ t A B _ IH _]; subst.
  - contradiction (has_empty v A Hv).
  - left; exact I.
  - right; destruct (IHt eq_refl) as [Hvt|[t' Hs] ]; [|exists (app t' u); apply E_App1, Hs].
    destruct (IHu eq_refl) as [Hvu|[u' Hs] ]; [|exists (app t u'); apply E_App2; assumption].
    destruct (abs_inv Ht Hvt (SA_Refl _ _)) as [S1 [b [S2 [-> _] ] ] ].
    exists (subst ⟦ · := u ⟧ b); apply E_AppAbs, Hvu.
  - left; exact I.
  - right; destruct (IH eq_refl) as [Hvt|[t' Hs] ]; [|exists (tapp t' C); apply E_TApp, Hs].
    destruct (tabs_inv Ht Hvt (SA_Refl _ _)) as [S1 [b [S2 [-> _] ] ] ].
    exists (tsubst ⟦ · := C ⟧ b); apply E_TAppTAbs.
  - left; exact I.
  - destruct (IHt eq_refl) as [Hvt|[t' Hs] ]; [|right; exists (rcons l t' r); apply E_RCons1, Hs].
    destruct (IHr eq_refl) as [Hvr|[r' Hs] ]; [left; split; assumption|].
    right; exists (rcons l t r'); apply E_RCons2; assumption.
  - right; destruct (IH eq_refl) as [Hvt|[t' Hs] ]; [|exists (proj t' l); apply E_Proj, Hs].
    destruct (rcd_field Ht Hvt Hl) as [u [Hu _] ]; exists u; apply E_ProjRcd; assumption.
  - right; destruct (IH eq_refl) as [Hvt|[t' Hs] ]; [|exists (plet t' k); apply E_Let, Hs].
    destruct (pm_exists (sw (A :: nil)) (A :: nil) k (t :: nil) (le_n _) Hk (Forall2_cons _ _ (conj Hvt Ht) (Forall2_nil _)))
      as [t' Hm].
    exists t'; apply E_LetV; assumption.
  - exact (IH eq_refl).
Qed.

Theorem preservation {Δ Γ t T} : Δ ;; Γ ⊢ t ~ T -> forall t', step t t' -> Δ ;; Γ ⊢ t' ~ T.
Proof.
  induction 1 as [Δ Γ v A Hv|Δ Γ A b B _|Δ Γ t u A B Ht IHt Hu IHu|Δ Γ A b B _|Δ Γ t A B C Ht IH HC|Δ Γ
                 |Δ Γ l t r A R Ht IHt Hr IHr|Δ Γ t l R A Ht IH Hl|Δ Γ t k A B Ht IH Hk|Δ Γ t A B _ IH HB];
    intros t' Hs; [inversion Hs|inversion Hs| |inversion Hs| |inversion Hs| | | |exact (T_Sub _ _ _ _ _ (IH _ Hs) HB)].
  - (* app *)
    inversion Hs as [A9 b9 v9 Hvu|t9 t9' u9 Hs'|v9 u9 u' Hvt Hs'| | | | | | | |]; subst.
    + destruct (abs_inv Ht I (SA_Refl _ _)) as [S1 [b' [S2 [E [HA [Hb HB] ] ] ] ] ]; injection E as -> ->.
      apply (T_Sub _ _ _ S2 _); [|exact HB].
      refine (conv _ _ _ (instantiate "x"%string u S1 (Hb "x"%string) (T_Sub _ _ _ _ _ Hu HA)) eq_refl _ eq_refl); names; same_form.
    + apply (T_App _ _ _ _ A); [apply IHt, Hs'|exact Hu].
    + apply (T_App _ _ _ _ A); [exact Ht|apply IHu, Hs'].
  - (* tapp *)
    inversion Hs as [| | |A9 b9 C9|t9 t9' C9 Hs'| | | | | |]; subst.
    + destruct (tabs_inv Ht I (SA_Refl _ _)) as [S1 [b' [S2 [E [HA [Hb HB] ] ] ] ] ]; injection E as -> ->.
      apply (T_Sub _ _ _ (subst ⟦ · := C ⟧ S2) _).
      * refine (conv _ _ _ (tinstantiate C (Hb "x"%string) (sub_trans HC HA)) _ _ _); names; same_form.
      * refine (sconv _ _ (sub_instantiate C (HB "x"%string) HC) _ _); names; same_form.
    + apply (T_TApp _ _ _ A); [apply IH, Hs'|exact HC].
  - (* rcons *)
    inversion Hs as [| | | | |l9 t9 t9' r9 Hs'|l9 v9 r9 r' Hv Hs'| | | |]; subst.
    + apply T_RCons; [apply IHt, Hs'|exact Hr].
    + apply T_RCons; [exact Ht|apply IHr, Hs'].
  - (* proj *)
    inversion Hs as [| | | | | | |r9 l9 u Hv Hu|t9 t9' l9 Hs'| |]; subst.
    + destruct (rcd_field Ht Hv Hl) as [u' [Hu' HuA] ]; rewrite Hu in Hu'; injection Hu' as <-; exact HuA.
    + apply (T_Proj _ _ _ _ R); [apply IH, Hs'|exact Hl].
  - (* plet *)
    inversion Hs as [| | | | | | | | |v9 k9 t9 Hv Hm|t9 t9' k9 Hs']; subst.
    + exact (pm_preserve Hm _ _ Hk (Forall2_cons _ _ (conj Hv Ht) (Forall2_nil _))).
    + apply (T_Let _ _ _ _ A); [apply IH, Hs'|exact Hk].
Qed.
