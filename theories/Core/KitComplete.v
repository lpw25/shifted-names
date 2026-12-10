(** * Completeness of kits

    What follows from relation hypotheses by a judgement's kit
    ([Context.Kit]: the variable rule and stability under weakening) is
    exactly what holds in one model, the least judgement with a kit that
    satisfies the hypotheses ([P0], [P0_initial]).  In it a judgement
    [P0 Δ t A] holds exactly when [t] is a variable of [Δ] at [A], or the
    image of a variable [v] at [A] of a hypothesis' source under the
    hypothesis' adjustment weakened past entries the target adds to the
    hypothesis' target.  So a relation goal follows from the hypotheses
    in every model of the kit exactly when it holds in [P0]
    ([kit_complete]): every entry of the source is one of those, which is
    a look-up ([has]) and an equation of adjustments, both of which
    [names] decides.  The kit needs no other law.  Splitting the source
    over its entries loses nothing ([crel_cons_iff]).  The same holds for
    telescopes and [TKit] ([TP0], [tkit_complete]), the values moved by
    the adjustment too.

    [names] follows this: it splits the source over its entries, closes
    an entry by the variable rule, an assumption, or a hypothesis at the
    entry's variable, and closes what is left at an atom [Γ] by one
    hypothesis on [Γ] (or the identity) weakened past the target's new
    entries.  At an atom it needs one hypothesis to cover all of [Γ],
    where [P0] could take different variables of [Γ] from different
    hypotheses; with [Γ] arbitrary that cannot happen unless the
    hypotheses agree on [Γ], but this is not proved here. *)

From Stdlib Require Import List String.
From ShiftedNames.Core Require Import Label Var Adjustment Laws Indexed VMap NamesLaws Context Tele TeleRel.
Import ListNotations.

Section Initial.

Context {T : nat -> Type} {tv : forall K, var K -> T K} {Sb : Subst T tv} {V : Type}.

Local Notation L := (@subst_law T tv Sb).

(** Entries added to a context, innermost last, and the adjustment
    weakened past them. *)
Fixpoint exts (Δ : ctx V) (ys : list (label * V)) : ctx V :=
  match ys with [] => Δ | (y, B) :: ys' => exts (ctx_cons Δ y B) ys' end.

Fixpoint wks (ys : list (label * V)) (σ : adj T 0 0) : adj T 0 0 :=
  match ys with [] => σ | (y, _) :: ys' => wks ys' (compose ⟦ \ y as _ ⟧ σ) end.

Lemma exts_snoc Δ ys y B : exts Δ (ys ++ [(y, B)]) = ctx_cons (exts Δ ys) y B.
Proof. revert Δ; induction ys as [|[z C] ys IH]; intros Δ; [reflexivity|apply IH]. Qed.

Lemma wks_snoc ys y B σ : wks (ys ++ [(y, B)]) σ = compose ⟦ \ y as _ ⟧ (wks ys σ).
Proof. revert σ; induction ys as [|[z C] ys IH]; intros σ; [reflexivity|apply IH]. Qed.

(** The hypotheses: [σ ∷ Γ ⇒[ P ] Δ] for each [(σ, Γ, Δ)]. *)
Variable hyps : list (adj T 0 0 * ctx V * ctx V).

Definition holds (P : ctx V -> T 0 -> V -> Prop) : Prop :=
  forall σ Γ Δ, In (σ, Γ, Δ) hyps -> crel P σ Γ Δ.

(** The initial model. *)
Definition P0 (Δ : ctx V) (t : T 0) (A : V) : Prop :=
  ren Δ t A \/
  exists σ Γ Δ0 ys v, In (σ, Γ, Δ0) hyps /\ Δ = exts Δ0 ys /\ has Γ v A /\ t = subst (wks ys σ) (tv 0 v).

#[local] Transparent identity.

Theorem P0_kit : Kit (Sb := Sb) P0.
Proof.
  split.
  - intros Δ v A H; left; exists v; split; [reflexivity|exact H].
  - intros Δ t A y B [Hr|[σ [Γ [Δ0 [ys [v [Hi [-> [Hv ->]]]]]]]]].
    + left; exact (ren_wk Δ t A y B Hr).
    + right; exists σ, Γ, Δ0, (ys ++ [(y, B)]), v; split; [exact Hi|split; [symmetry; apply exts_snoc|split; [exact Hv|]]].
      rewrite wks_snoc, (sl_comp _ _ _ L); reflexivity.
Qed.

Theorem P0_holds : holds P0.
Proof.
  intros σ Γ Δ Hi v A Hv; right; exists σ, Γ, Δ, [], v; split; [exact Hi|split; [reflexivity|split; [exact Hv|reflexivity]]].
Qed.

Lemma crel_wks P {K : Kit (Sb := Sb) P} ys : forall σ Γ Δ, crel P σ Γ Δ -> crel P (wks ys σ) Γ (exts Δ ys).
Proof.
  induction ys as [|[y B] ys IH]; intros σ Γ Δ H; [exact H|].
  apply IH; exact (crel_wk_kit P σ Γ Δ y B H).
Qed.

(** Every judgement with a kit that satisfies the hypotheses contains
    [P0]. *)
Theorem P0_initial P {K : Kit (Sb := Sb) P} : holds P -> forall Δ t A, P0 Δ t A -> P Δ t A.
Proof.
  intros Hh Δ t A [[w [-> Hw]]|[σ [Γ [Δ0 [ys [v [Hi [-> [Hv ->]]]]]]]]].
  - apply kit_var, Hw.
  - exact (crel_wks P ys σ Γ Δ0 (Hh σ Γ Δ0 Hi) v A Hv).
Qed.

(** A judgement follows from the hypotheses by the kit exactly when it
    holds in [P0]; and so for a relation. *)
Theorem kit_complete_at Δ t A :
  (forall P, Kit (Sb := Sb) P -> holds P -> P Δ t A) <-> P0 Δ t A.
Proof.
  split; [intros H; exact (H P0 P0_kit P0_holds)|].
  intros H P K Hh; exact (P0_initial P Hh Δ t A H).
Qed.

Theorem kit_complete σ Γ Δ :
  (forall P, Kit (Sb := Sb) P -> holds P -> crel P σ Γ Δ) <-> crel P0 σ Γ Δ.
Proof.
  split; [intros H; exact (H P0 P0_kit P0_holds)|].
  intros H P K Hh; apply (crel_impl _ _ _ _ _ H); intros t A; apply (P0_initial P Hh).
Qed.

End Initial.

(** Splitting over an entry is an equivalence. *)
Theorem crel_cons_iff {T : nat -> Type} {tv : forall K, var K -> T K} {Sb : Subst T tv} {V : Type}
    (P : ctx V -> T 0 -> V -> Prop) σ Γ Δ x A :
  crel P σ (ctx_cons Γ x A) Δ <->
  P Δ (subst σ (tv 0 (fvar x 0))) A /\ crel P (compose σ ⟦ \ x as _ ⟧) Γ Δ.
Proof.
  split; [|intros [H0 H]; apply crel_cons_intro; assumption].
  intros H; split; [apply H, has_here|].
  intros v B Hv; rewrite <- (sub_tv_same σ (compose σ ⟦ \ x as _ ⟧) (vshift_free x v) v)
    by (symmetry; apply apply_var_compose_weaken).
  apply H, has_shift, Hv.
Qed.

(** ** Telescopes

    The same for [TKit]: the values are moved too, so [P0]'s value is the
    hypothesis' value under the weakened adjustment. *)

Section TInitial.

Context {T : nat -> Type} {tv : forall K, var K -> T K} {Sb : Subst T tv}.

Local Notation L := (@subst_law T tv Sb).
Local Abbreviation tele := (tele (T := T)).

Fixpoint texts (Δ : tele) (ys : list (label * T 0)) : tele :=
  match ys with [] => Δ | (y, B) :: ys' => texts (tcons Δ y B) ys' end.

Fixpoint twks (ys : list (label * T 0)) (σ : adj T 0 0) : adj T 0 0 :=
  match ys with [] => σ | (y, _) :: ys' => twks ys' (compose ⟦ \ y as _ ⟧ σ) end.

Lemma texts_snoc Δ ys y B : texts Δ (ys ++ [(y, B)]) = tcons (texts Δ ys) y B.
Proof. revert Δ; induction ys as [|[z C] ys IH]; intros Δ; [reflexivity|apply IH]. Qed.

Lemma twks_snoc ys y B σ : twks (ys ++ [(y, B)]) σ = compose ⟦ \ y as _ ⟧ (twks ys σ).
Proof. revert σ; induction ys as [|[z C] ys IH]; intros σ; [reflexivity|apply IH]. Qed.

Variable hyps : list (adj T 0 0 * tele * tele).

Definition tholds (P : tele -> T 0 -> T 0 -> Prop) : Prop :=
  forall σ Γ Δ, In (σ, Γ, Δ) hyps -> trel P σ Γ Δ.

Definition TP0 (Δ : tele) (t : T 0) (A : T 0) : Prop :=
  tren Δ t A \/
  exists σ Γ Δ0 ys v A', In (σ, Γ, Δ0) hyps /\ Δ = texts Δ0 ys /\ thas Γ v A' /\
    t = subst (twks ys σ) (tv 0 v) /\ A = subst (twks ys σ) A'.

Theorem TP0_kit : TKit (Sb := Sb) TP0.
Proof.
  split.
  - intros Δ v A H; left; exists v; split; [reflexivity|exact H].
  - intros Δ t A y B [Hr|[σ [Γ [Δ0 [ys [v [A' [Hi [-> [Hv [-> ->]]]]]]]]]]].
    + left; exact (tren_wk Δ t A y B Hr).
    + right; exists σ, Γ, Δ0, (ys ++ [(y, B)]), v, A'.
      split; [exact Hi|split; [symmetry; apply texts_snoc|split; [exact Hv|]]].
      rewrite twks_snoc, !(sl_comp _ _ _ L); split; reflexivity.
Qed.

Theorem TP0_holds : tholds TP0.
Proof.
  intros σ Γ Δ Hi v A Hv; right; exists σ, Γ, Δ, [], v, A.
  split; [exact Hi|split; [reflexivity|split; [exact Hv|split; reflexivity]]].
Qed.

Lemma trel_twks P {K : TKit (Sb := Sb) P} ys : forall σ Γ Δ, trel P σ Γ Δ -> trel P (twks ys σ) Γ (texts Δ ys).
Proof.
  induction ys as [|[y B] ys IH]; intros σ Γ Δ H; [exact H|].
  apply IH; exact (trel_wk_kit P σ Γ Δ y B H).
Qed.

Theorem TP0_initial P {K : TKit (Sb := Sb) P} : tholds P -> forall Δ t A, TP0 Δ t A -> P Δ t A.
Proof.
  intros Hh Δ t A [[w [-> Hw]]|[σ [Γ [Δ0 [ys [v [A' [Hi [-> [Hv [-> ->]]]]]]]]]]].
  - apply tkit_var, Hw.
  - exact (trel_twks P ys σ Γ Δ0 (Hh σ Γ Δ0 Hi) v A' Hv).
Qed.

Theorem tkit_complete σ Γ Δ :
  (forall P, TKit (Sb := Sb) P -> tholds P -> trel P σ Γ Δ) <-> trel TP0 σ Γ Δ.
Proof.
  split; [intros H; exact (H TP0 TP0_kit TP0_holds)|].
  intros H P K Hh; apply (trel_impl _ _ _ _ _ H); intros t A; apply (TP0_initial P Hh).
Qed.

End TInitial.
