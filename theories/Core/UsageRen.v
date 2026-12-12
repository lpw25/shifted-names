(** * Usage vectors along renamings

    The linear map of a renaming [r] ([lren r]): the image of the
    term's usages along [r] ([Usage.uimg]), Wood and Atkey's [I_{f×id}].
    Contraction adds the usages of the variables it makes one
    ([lrel_contract]), weakening gives the new variable [0]
    ([lrel_weaken]), and a renaming between contexts is an environment
    for any judgement with a kit ([env_ren]). *)
From Stdlib Require Import String StrictProp.
From ShiftedNames.Core Require Import Label Var Adjustment Indexed NamesLaws VMap Context Usage Renaming.

(** The image along [r]. *)
Abbreviation lren r := (limg (rn_var r)).

Section Ren.

Context {R : Type} {RS : PoSemiring R} {RL : PoSemiringLaws R}.

Lemma rn_var_id (v : var 0) : rn_var (identity : renaming 0 0) v = v.
Proof. unfold rn_var; rewrite apply_var_identity; reflexivity. Qed.

Lemma rn_var_weaken x (v : var 0) : rn_var (⟦ \ x as _ ⟧ : renaming 0 0) v = vshift_free x v.
Proof. unfold rn_var; rewrite apply_var_weaken; reflexivity. Qed.

Lemma rn_var_contract_here x (w : var 0) : rn_var (⟦ x as w ⟧ : renaming 0 0) (fvar x 0) = w.
Proof. unfold rn_var; rewrite form_contract, apply_var_in_free_here; reflexivity. Qed.

Lemma rn_var_contract_shift x (w : var 0) v : rn_var (⟦ x as w ⟧ : renaming 0 0) (vshift_free x v) = v.
Proof. unfold rn_var; rewrite form_contract, apply_var_in_free_shift, apply_var_identity; reflexivity. Qed.

Lemma uimg_ren_id u : uimg (rn_var identity) u = u.
Proof. rewrite (uimg_ext _ (fun v => v)) by apply rn_var_id; apply uimg_id. Qed.

Lemma uimg_weaken x u : uimg (rn_var ⟦ \ x as _ ⟧) u = ucons u x rzero.
Proof. rewrite (uimg_ext _ (vshift_free x)) by apply rn_var_weaken; apply uimg_shift. Qed.

(** Contracting [x¹] into [x⁰]: their usages added. *)
Lemma uimg_contract x u p q : uimg (rn_var ⟦ x as (fvar x 0) ⟧) (ucons (ucons u x p) x q) = ucons u x (radd p q).
Proof.
  rewrite uimg_ucons, rn_var_contract_here, (uimg_ext _ (fun v => v)) by apply rn_var_contract_shift.
  rewrite uimg_id, udelta_here, uscale_ucons, uscale_uzero, rmul_one_r, uadd_ucons, uadd_zero_r; reflexivity.
Qed.

Lemma lrel_ren_id u : lrel (lren identity) u u.
Proof. change (ule u (uimg (rn_var identity) u)); rewrite uimg_ren_id; apply ule_refl. Qed.

Lemma lrel_weaken x u : lrel (lren ⟦ \ x as _ ⟧) u (ucons u x rzero).
Proof. change (ule (ucons u x rzero) (uimg (rn_var ⟦ \ x as _ ⟧) u)); rewrite uimg_weaken; apply ule_refl. Qed.

Lemma lrel_contract x u p q : lrel (lren ⟦ x as (fvar x 0) ⟧) (ucons (ucons u x p) x q) (ucons u x (radd p q)).
Proof.
  change (ule (ucons u x (radd p q)) (uimg (rn_var ⟦ x as (fvar x 0) ⟧) (ucons (ucons u x p) x q))).
  rewrite uimg_contract; apply ule_refl.
Qed.

Context {T : nat -> Type} {tv : forall K, var K -> T K} {Sb : Subst T tv} {V : Type}.

(** A renaming between contexts, with its image, is an environment. *)
Theorem env_ren P (r : renaming 0 0) (Γ Δ : ctx V) : kit P -> r ∷ Γ ⇒ Δ -> env P (to_adj r) (lren r) Γ Δ.
Proof.
  intros K H v A Hv u w Hw Hu; rewrite rename_var.
  apply (k_psh _ K _ w (udelta (rn_var r v))); [|apply (k_vr _ K), (proj1 (crel_renaming_iff r Γ Δ) H v A Hv)].
  eapply ule_trans; [exact Hw|]; rewrite <- uimg_udelta; apply uimg_mono, Hu.
Qed.

End Ren.
