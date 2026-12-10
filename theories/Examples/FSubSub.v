(** * System F<: with records: subtyping (POPLmark 1A and 1B)

    Subtyping on telescopes of bounds ([Tele.v]): each type variable has
    its bound, a type over the variables before it.  The rules are
    POPLmark's for full F<: with records, with two differences.  There
    are no well-formedness premises (of the context, and of types at
    [SA-Top]).  And reflexivity is a rule for every type, [SA_Refl], as
    in the declarative presentation, rather than [SA-Refl-TVar] and a
    lemma: without well-formedness the syntax has types that are not
    well formed (a chain of fields ending in a type variable), at which
    the lemma would fail.  Record types are chains of fields
    ([FSub.v]), the first field of a label the one there is;
    [S <: {l : U, R}] when [S] has a field [l] at a subtype of [U] and
    [S] is below [R] without its fields [l] ([rdrop]), and [S <: {}]
    when [S] is a record type: width, depth and permutation together.
    A binder takes every name ([forall x]), as in the other examples.

    The metatheory: subtyping is kept along a substitution related to
    the telescopes by any relation with a kit whose images are below
    what the entries' bounds are below ([sub_along]); renaming (so
    weakening), narrowing and substitution are instances.  Transitivity
    and narrowing are proved together, by induction on the middle type,
    the property carried being transitivity through every renaming of
    it ([trans_ren], as in Autosubst's solution): a quantifier's body is
    opened with a name, a renaming, and narrowing weakens the narrowed
    bound, another.  The induction gives transitivity through a type's
    parts ([parts_ok]), with which transitivity through the type is shown
    by induction on the derivation into it; records need their fields'
    parts, along the chain ([rdrop] keeps them).  Narrowing is a
    relation on telescopes ([TeleRel.v]) whose entries are variables with
    their bounds or, for the narrowed one, a variable whose new bound is
    below the old: so it goes under binders like the others, and no
    substitution in the middle of a telescope is needed. *)

From Stdlib Require Import List StrictProp String.
From ShiftedNames.Core Require Import Label Var Adjustment Scoped Indexed Syntax Names GPMap NamesLaws Tele
  Context Single SingleSubst SingleNames TeleRel Renaming.
From ShiftedNames.Core Require TeleNorm.
From ShiftedNames.Tests Require Import SameForm.
From ShiftedNames.Examples Require Import FSub.
Import ListNotations.

Abbreviation tctx := (tele (T := ty)).

(** ** Subtyping *)

Reserved Notation "Δ ⊢ S <: T" (at level 70, S at next level).

Inductive subty (Δ : tctx) : ty 0 -> ty 0 -> Prop :=
| SA_Top S : Δ ⊢ S <: top
| SA_Refl S : Δ ⊢ S <: S
| SA_Trans_TVar v U T : thas Δ v U -> Δ ⊢ U <: T -> Δ ⊢ tyvar v <: T
| SA_Arrow S1 S2 T1 T2 : Δ ⊢ T1 <: S1 -> Δ ⊢ S2 <: T2 -> Δ ⊢ arr S1 S2 <: arr T1 T2
| SA_All S1 S2 T1 T2 :
    Δ ⊢ T1 <: S1 -> (forall x, tcons Δ x T1 ⊢ subst ⟦ · \ x ⟧ S2 <: subst ⟦ · \ x ⟧ T2) -> Δ ⊢ all S1 S2 <: all T1 T2
| SA_RNil S : is_rcd S -> Δ ⊢ S <: trnil
| SA_RCons S l U R V : rlook l S = Some V -> Δ ⊢ V <: U -> Δ ⊢ S <: rdrop l R -> Δ ⊢ S <: trcons l U R
where "Δ ⊢ S <: T" := (subty Δ S T).

Lemma sconv {Δ S T} S' T' : Δ ⊢ S <: T -> S = S' -> T = T' -> Δ ⊢ S' <: T'.
Proof. intros H <- <-; exact H. Qed.

(** ** Record types *)

Lemma rlook_rdrop {N} l l' (R : ty N) : rlook l' (rdrop l R) = if String.eqb l' l then None else rlook l' R.
Proof.
  induction R as [? v|?|? A IA B IB|? A IA B IB|?|? l0 A IA R IH]; try (destruct (String.eqb l' l); reflexivity).
  cbn [rdrop rlook]; destruct (String.eqb_spec l l0) as [<-|Hne].
  - rewrite IH; destruct (String.eqb_spec l' l) as [->|]; [reflexivity|].
    destruct (String.eqb_spec l' l); [contradiction|reflexivity].
  - cbn [rlook]; rewrite IH; destruct (String.eqb_spec l' l0) as [->|]; [|reflexivity].
    destruct (String.eqb_spec l0 l); [congruence|reflexivity].
Qed.

Lemma rlook_rdrop_same {N} l (R : ty N) : rlook l (rdrop l R) = None.
Proof. rewrite rlook_rdrop, String.eqb_refl; reflexivity. Qed.

Lemma is_rcd_rdrop {N} l (R : ty N) : is_rcd R -> is_rcd (rdrop l R).
Proof.
  induction R as [? v|?|? A IA B IB|? A IA B IB|?|? l0 A IA R IH]; try (intros H; exact H).
  cbn [rdrop is_rcd]; intros H; destruct (String.eqb l l0); [exact (IH H)|exact (IH H)].
Qed.

Lemma var_tail_rdrop {N} l (R : ty N) : var_tail R -> var_tail (rdrop l R).
Proof.
  induction R as [? v|?|? A IA B IB|? A IA B IB|?|? l0 A IA R IH]; try (intros H; exact H).
  cbn [rdrop var_tail]; intros H; destruct (String.eqb l l0); [exact (IH H)|exact (IH H)].
Qed.


(** ** Types under substitutions and renamings *)

Lemma rlook_subst {N} l (R : ty N) : forall {M} (σ : tsub N M) A, rlook l R = Some A -> rlook l (subst σ R) = Some (subst σ A).
Proof.
  induction R as [? v|?|? A' IA B IB|? A' IA B IB|?|? l' A' IA' R IH]; intros M σ A; try discriminate.
  cbn [rlook]; intros E; change (rlook l (trcons l' (subst σ A') (subst σ R)) = Some (subst σ A)); cbn [rlook].
  destruct (String.eqb l l'); [injection E as <-; reflexivity|exact (IH _ _ _ E)].
Qed.

Lemma is_rcd_subst {N} (R : ty N) : forall {M} (σ : tsub N M), is_rcd R -> is_rcd (subst σ R).
Proof.
  induction R as [? v|?|? A IA B IB|? A IA B IB|?|? l' A IA R IH]; intros M σ; try contradiction; [intros _; exact I|].
  intros H; exact (IH _ σ H).
Qed.

Lemma rdrop_subst {N} l (R : ty N) : forall {M} (σ : tsub N M), ~ var_tail R -> rdrop l (subst σ R) = subst σ (rdrop l R).
Proof.
  induction R as [? v|?|? A IA B IB|? A IA B IB|?|? l' A IA R IH]; intros M σ Ht; try reflexivity.
  - contradiction Ht; exact I.
  - change (rdrop l (trcons l' (subst σ A) (subst σ R)) = subst σ (rdrop l (trcons l' A R))); cbn [rdrop var_tail] in *.
    destruct (String.eqb l l'); [exact (IH _ σ Ht)|].
    change (trcons l' (subst σ A) (rdrop l (subst σ R)) = trcons l' (subst σ A) (subst σ (rdrop l R))); rewrite (IH _ σ Ht); reflexivity.
Qed.


(** Renamings pushed through the constructors: [names] reads the
    renaming, [cbn] goes through the constructor. *)
Lemma ren_tyvar {N M} (r : renaming N M) v : rename r (tyvar v) = tyvar (rn_var r v).
Proof. apply rename_var. Qed.

Lemma ren_arr {N M} (r : renaming N M) (A B : ty N) : rename r (arr A B) = arr (rename r A) (rename r B).
Proof. names; cbn; names; reflexivity. Qed.

Lemma ren_all {N M} (r : renaming N M) (A : ty N) B : rename r (all A B) = all (rename r A) (rename (rn_lift r) B).
Proof. names; cbn; names; reflexivity. Qed.

Lemma ren_trcons {N M} (r : renaming N M) l (A R : ty N) : rename r (trcons l A R) = trcons l (rename r A) (rename r R).
Proof. names; cbn; names; reflexivity. Qed.


(** ** Subtyping at record types *)

(** Below a chain ending in a type variable is only a variable, or the
    chain itself. *)
Lemma sub_var_tail {Δ S T} : Δ ⊢ S <: T -> var_tail T -> (exists v, S = tyvar v) \/ S = T.
Proof.
  induction 1 as [Δ S|Δ S|Δ v U T _ _ _|Δ S1 S2 T1 T2|Δ S1 S2 T1 T2|Δ S _|Δ S l U R V Hl _ _ _ IH];
    cbn [var_tail]; try contradiction; [right; reflexivity|left; exists v; reflexivity|].
  intros Ht; destruct (IH (var_tail_rdrop l R Ht)) as [ [v ->]| ->]; [discriminate|].
  rewrite rlook_rdrop_same in Hl; discriminate.
Qed.

(** A field of a supertype is a field of the subtype, below it, unless
    the subtype is a variable. *)
Lemma sub_rlook {Δ S Q} : Δ ⊢ S <: Q -> forall l V, rlook l Q = Some V ->
  (exists v, S = tyvar v) \/ exists W, rlook l S = Some W /\ Δ ⊢ W <: V.
Proof.
  induction 1 as [Δ S|Δ S|Δ v U T _ _ _|Δ S1 S2 T1 T2|Δ S1 S2 T1 T2|Δ S _|Δ S l0 U R V0 Hl HV _ _ IH];
    intros l V E; try discriminate.
  - right; exists V; split; [exact E|apply SA_Refl].
  - left; exists v; reflexivity.
  - cbn [rlook] in E; destruct (String.eqb_spec l l0) as [<-|Hne].
    + injection E as <-; right; exists V0; split; [exact Hl|exact HV].
    + apply IH; rewrite rlook_rdrop; destruct (String.eqb_spec l l0); [contradiction|exact E].
Qed.

Lemma sub_is_rcd {Δ S Q} : Δ ⊢ S <: Q -> is_rcd Q -> (exists v, S = tyvar v) \/ is_rcd S.
Proof.
  induction 1 as [Δ S|Δ S|Δ v U T _ _ _|Δ S1 S2 T1 T2|Δ S1 S2 T1 T2|Δ S Hs|Δ S l U R V Hl _ _ _ IH];
    cbn [is_rcd]; try contradiction; [right; assumption|left; exists v; reflexivity|right; exact Hs|].
  intros H; exact (IH (is_rcd_rdrop l R H)).
Qed.

(** ** Subtyping along a relation *)

(** Subtyping is kept along a [P]-substitution for any judgement [P]
    with a kit whose terms satisfy subtyping's variable rule: an entry's
    image is below whatever the entry's bound is below.  Renaming,
    narrowing and substitution are this proof at three judgements. *)
Theorem sub_along (P : tctx -> ty 0 -> ty 0 -> Prop) {HK : TKit P} :
  (forall Δ t B T, P Δ t B -> Δ ⊢ B <: T -> Δ ⊢ t <: T) -> tstable_along subty P subty.
Proof.
  intros HP; red.
  induction 1 as [Δ S|Δ S|Δ v U T Hv _ IH|Δ S1 S2 T1 T2 _ IH1 _ IH2|Δ S1 S2 T1 T2 _ IH1 _ IH2|Δ S Hs
                 |Δ S l U R V Hl HV IHV HR IHR]; intros σ Δ' Hσ.
  - cbn; apply SA_Top.
  - apply SA_Refl.
  - exact (HP _ _ _ _ (Hσ v U Hv) (IH _ _ Hσ)).
  - cbn; apply SA_Arrow; [apply IH1|apply IH2]; exact Hσ.
  - cbn; apply SA_All; [apply (IH1 _ _ Hσ)|intros x].
    refine (sconv _ _ (IH2 x ⟦ x | R \ x | R[σ] ⟧ (tcons Δ' x (subst σ T1)) _) _ _); names; first [assumption|same_form].
  - apply SA_RNil, is_rcd_subst, Hs.
  - change (Δ' ⊢ subst σ S <: trcons l (subst σ U) (subst σ R)).
    apply (SA_RCons _ _ _ _ _ (subst σ V)); [apply rlook_subst, Hl|apply IHV, Hσ|].
    rewrite rdrop_subst; [apply IHR, Hσ|intros Ht].
    destruct (sub_var_tail HR (var_tail_rdrop l R Ht)) as [ [v ->]| ->]; [discriminate|].
    rewrite rlook_rdrop_same in Hl; discriminate.
Qed.

(** ** Renaming *)

Theorem sub_rename {Δ S T} : Δ ⊢ S <: T -> forall (σ : tsub 0 0) Δ', trel tis_var σ Δ Δ' -> Δ' ⊢ subst σ S <: subst σ T.
Proof. apply sub_along; [exact _|intros D t B T0 [w [-> Hw] ] HB; exact (SA_Trans_TVar _ _ _ _ Hw HB)]. Qed.

Corollary sub_weaken {Δ S T} y B : Δ ⊢ S <: T -> tcons Δ y B ⊢ subst ⟦ \ y as _ ⟧ S <: subst ⟦ \ y as _ ⟧ T.
Proof. intros H; apply (sub_rename H); names. Qed.

(** ** Narrowing and transitivity *)

(** Transitivity through [Q]. *)
Definition trans_at (Q : ty 0) : Prop := forall Δ S T, Δ ⊢ S <: Q -> Δ ⊢ Q <: T -> Δ ⊢ S <: T.

(** Transitivity through every renaming of [B]: what the induction on
    types carries, so that it goes under a binder (opened with a name, a
    renaming) and past the weakenings of narrowing. *)
Definition trans_ren {N} (B : ty N) : Prop := forall r : renaming N 0, trans_at (rename r B).

Lemma trans_ren_at (Q : ty 0) : trans_ren Q -> trans_at Q.
Proof. intros H; assert (E : rename rn_id Q = Q) by (names; reflexivity); rewrite <- E; apply H. Qed.

Lemma trans_ren_rename {N M} (B : ty N) (s : renaming N M) : trans_ren B -> trans_ren (rename s B).
Proof.
  intros H r; assert (E : rename r (rename s B) = rename (rn_compose r s) B) by (names; reflexivity).
  rewrite E; apply H.
Qed.

Lemma trans_ren_wk (A : ty 0) y : trans_ren A -> trans_ren (subst ⟦ \ y as _ ⟧ A).
Proof.
  intros H; assert (E : subst ⟦ \ y as _ ⟧ A = rename (rn_weaken y) A) by (names; reflexivity).
  rewrite E; apply trans_ren_rename, H.
Qed.

Lemma trans_ren_open (B : ty 1) x : trans_ren B -> trans_ren (subst ⟦ · \ x ⟧ B).
Proof.
  intros H; assert (E : subst ⟦ · \ x ⟧ B = rename (rn_open x) B) by (names; reflexivity).
  rewrite E; apply trans_ren_rename, H.
Qed.

(** The narrowing relation: an entry goes to a variable with its bound
    ([tis_var]), or to a variable whose bound is below the entry's, through
    which transitivity holds. *)
Definition nrel (Δ : tctx) (t B : ty 0) : Prop :=
  tis_var Δ t B \/ (trans_ren B /\ exists w P, t = tyvar w /\ thas Δ w P /\ Δ ⊢ P <: B).

Lemma nrel_var Δ v A : thas Δ v A -> nrel Δ (tyvar v) A.
Proof. intros H; left; exists v; split; [reflexivity|exact H]. Qed.

(** Along a renaming: a bound's renaming is still one transitivity goes
    through. *)
Lemma nrel_ren (r : renaming 0 0) Δ Δ' t A : trel tis_var (to_adj r) Δ Δ' -> nrel Δ t A -> nrel Δ' (rename r t) (rename r A).
Proof.
  intros Hc [H|[Hs [w [P [-> [Hw HP] ] ] ] ] ].
  - left; rewrite !rename_def; exact (tis_var_along tis_var _ _ _ H _ _ Hc).
  - right; split; [apply trans_ren_rename, Hs|rewrite !rename_def].
    destruct (Hc w P Hw) as [w' [E Hw'] ].
    exists w', (subst (to_adj r) P); split; [exact E|split; [exact Hw'|exact (sub_rename HP _ _ Hc)] ].
Qed.

#[local] Instance nrel_kit : TKit nrel := {| tkit_var := nrel_var; tkit_ren := nrel_ren |}.

Theorem sub_narrow {Δ S T} : Δ ⊢ S <: T -> forall (σ : tsub 0 0) Δ', trel nrel σ Δ Δ' -> Δ' ⊢ subst σ S <: subst σ T.
Proof.
  apply sub_along; [exact _|intros D t B T0 [ [w [-> Hw] ]|[Hs [w [P [-> [Hw HP] ] ] ] ] ] HB].
  - exact (SA_Trans_TVar _ _ _ _ Hw HB).
  - exact (SA_Trans_TVar _ _ _ _ Hw (trans_ren_at _ Hs _ _ _ HP HB)).
Qed.

(** Narrowing the last entry, through a [Q] transitivity goes through. *)
Lemma narrow_last {Δ x Q P S T} : trans_ren Q -> tcons Δ x Q ⊢ S <: T -> Δ ⊢ P <: Q -> tcons Δ x P ⊢ S <: T.
Proof.
  intros HQ H HP; refine (sconv _ _ (sub_narrow H identity (tcons Δ x P) _) _ _); [|names; same_form..].
  names; right; split; [apply trans_ren_wk, HQ|].
  exists (fvar x 0), (subst ⟦ \ x as _ ⟧ P); split; [reflexivity|split; [apply thas_here|apply sub_weaken, HP] ].
Qed.

(** Inversion on the left. *)
Lemma sub_inv_top {Δ T} : Δ ⊢ top <: T -> T = top.
Proof. intros H; inversion H; subst; try reflexivity; [contradiction|discriminate]. Qed.

Lemma sub_inv_nil {Δ T} : Δ ⊢ trnil <: T -> T = top \/ T = trnil.
Proof. intros H; inversion H; subst; [left|right|right|discriminate]; reflexivity. Qed.

Lemma sub_inv_arr {Δ A B T} : Δ ⊢ arr A B <: T ->
  T = top \/ exists A' B', T = arr A' B' /\ Δ ⊢ A' <: A /\ Δ ⊢ B <: B'.
Proof.
  intros H; inversion H; subst; [left; reflexivity|right..|contradiction|discriminate].
  - exists A, B; split; [reflexivity|split; apply SA_Refl].
  - eexists _, _; split; [reflexivity|split; eassumption].
Qed.

Lemma sub_inv_all {Δ A B T} : Δ ⊢ all A B <: T ->
  T = top \/ exists A' B', T = all A' B' /\ Δ ⊢ A' <: A /\
                           forall x, tcons Δ x A' ⊢ subst ⟦ · \ x ⟧ B <: subst ⟦ · \ x ⟧ B'.
Proof.
  intros H; inversion H; subst; [left; reflexivity|right..|contradiction|discriminate].
  - exists A, B; split; [reflexivity|split; [apply SA_Refl|intros x; apply SA_Refl] ].
  - eexists _, _; split; [reflexivity|split; eassumption].
Qed.

(** What transitivity through [Q] needs of [Q]: transitivity through the
    parts of an arrow or a quantifier, and through the fields along a
    record's chain, under every renaming. *)
Fixpoint parts_ok {N} (Q : ty N) : Prop :=
  match Q with
  | arr A B => trans_ren A /\ trans_ren B
  | all A B => trans_ren A /\ trans_ren B
  | trcons _ U R => trans_ren U /\ parts_ok R
  | _ => True
  end.

Lemma parts_rdrop {N} l (R : ty N) : parts_ok R -> parts_ok (rdrop l R).
Proof.
  induction R as [? v|?|? A _ B _|? A _ B _|?|? l' U _ R IH]; cbn [rdrop parts_ok]; try tauto.
  destruct (String.eqb l l'); cbn [parts_ok]; tauto.
Qed.

Lemma parts_rlook {N} l (R : ty N) V : parts_ok R -> rlook l R = Some V -> trans_ren V.
Proof.
  induction R as [? v|?|? A _ B _|? A _ B _|?|? l' U _ R IH]; cbn [rlook parts_ok]; intros HR HL; try discriminate HL.
  destruct HR as [HU HR]; destruct (String.eqb l l'); [injection HL as <-; exact HU|exact (IH V HR HL)].
Qed.

(** Transitivity, by induction on the derivation into [Q]; the
    derivations out of [Q] are taken apart, and transitivity through
    [Q]'s parts is what [parts_ok] gives.  Going down a record's chain
    the middle type becomes [rdrop l R], whose parts are [R]'s. *)
Theorem trans_parts (Q : ty 0) : parts_ok Q -> trans_at Q.
Proof.
  intros HQ Δ S T HSQ; revert HQ T.
  induction HSQ as [Δ S|Δ S|Δ v U Q Hv _ IH|Δ S1 S2 T1 T2 H1 _ H2 _|Δ S1 S2 T1 T2 H1 _ H2 _|Δ S Hs
                   |Δ S l U R V Hl HV _ HR IHR]; intros HQ T HQT; cbn [parts_ok] in HQ.
  - rewrite (sub_inv_top HQT); apply SA_Top.
  - exact HQT.
  - exact (SA_Trans_TVar _ _ _ _ Hv (IH HQ T HQT)).
  - destruct HQ as [HT1 HT2].
    destruct (sub_inv_arr HQT) as [->|[A' [B' [-> [HA HB] ] ] ] ]; [apply SA_Top|apply SA_Arrow].
    + exact (trans_ren_at _ HT1 _ _ _ HA H1).
    + exact (trans_ren_at _ HT2 _ _ _ H2 HB).
  - destruct HQ as [HT1 HT2].
    destruct (sub_inv_all HQT) as [->|[A' [B' [-> [HA HB] ] ] ] ]; [apply SA_Top|apply SA_All].
    + exact (trans_ren_at _ HT1 _ _ _ HA H1).
    + intros x; exact (trans_ren_at _ (trans_ren_open _ x HT2) _ _ _ (narrow_last HT1 (H2 x) HA) (HB x)).
  - destruct (sub_inv_nil HQT) as [->| ->]; [apply SA_Top|apply SA_RNil, Hs].
  - destruct HQ as [HU HPR]; pose proof (parts_rdrop l R HPR) as Hd.
    revert Hl HV HR IHR Hd; remember (trcons l U R) as Q eqn:EQ in HQT.
    induction HQT as [Δ' Q'|Δ' Q'|Δ' v U' T' _ _ _|Δ' S1 S2 T1 T2|Δ' S1 S2 T1 T2|Δ' Q' Hs
                     |Δ' Q' l' U' R' V' Hl' HV' _ HR' IHR']; intros Hl HV HR IHR Hd; subst;
      try discriminate.
    + apply SA_Top.
    + exact (SA_RCons _ _ _ _ _ _ Hl HV HR).
    + apply IHR; [exact Hd|apply SA_RNil, is_rcd_rdrop, Hs].
    + specialize (IHR' eq_refl Hl HV HR IHR Hd).
      cbn [rlook] in Hl'; revert Hl'; destruct (String.eqb_spec l' l) as [->|Hne]; intros Hl'.
      * injection Hl' as <-.
        apply (SA_RCons _ _ _ _ _ V Hl); [exact (trans_ren_at _ HU _ _ _ HV HV')|exact IHR'].
      * change (rlook l' R = Some V') in Hl'.
        destruct (sub_rlook HR l' V') as [ [w ->]|[W [HW HWV] ] ];
          [rewrite rlook_rdrop; apply String.eqb_neq in Hne; rewrite Hne; exact Hl'|discriminate|].
        apply (SA_RCons _ _ _ _ _ W HW); [|exact IHR'].
        exact (trans_ren_at _ (parts_rlook l' R V' HPR Hl') _ _ _ HWV HV').
Qed.

(** Every renaming of every type has its parts: by induction on the
    type, a quantifier's body under the lifted renaming. *)
Theorem parts_rename {N} (B : ty N) : forall r : renaming N 0, parts_ok (rename r B).
Proof.
  assert (Ht : forall {N} (B : ty N), (forall r : renaming N 0, parts_ok (rename r B)) -> trans_ren B)
    by (intros ? ? H r; apply trans_parts, H).
  induction B as [? v|?|? A IHA B IHB|? A IHA B IHB|?|? l A IHA R IHR]; intros r.
  - rewrite ren_tyvar; exact I.
  - exact I.
  - rewrite ren_arr; split; apply trans_ren_rename, Ht; assumption.
  - rewrite ren_all; split; apply trans_ren_rename, Ht; assumption.
  - exact I.
  - rewrite ren_trcons; split; [apply trans_ren_rename, Ht, IHA|apply IHR].
Qed.

Theorem trans_all {N} (B : ty N) : trans_ren B.
Proof. intros r; apply trans_parts, parts_rename. Qed.

Theorem sub_trans {Δ S Q T} : Δ ⊢ S <: Q -> Δ ⊢ Q <: T -> Δ ⊢ S <: T.
Proof. exact (trans_ren_at Q (trans_all Q) Δ S T). Qed.

Theorem sub_narrowing {Δ x Q P S T} : tcons Δ x Q ⊢ S <: T -> Δ ⊢ P <: Q -> tcons Δ x P ⊢ S <: T.
Proof. apply narrow_last, trans_all. Qed.

(** ** Substitution *)

(** The relation for substitutions: an entry goes to a type below its bound. *)
Definition subk (Δ : tctx) (t B : ty 0) : Prop := Δ ⊢ t <: B.

Lemma subk_var Δ v A : thas Δ v A -> subk Δ (tyvar v) A.
Proof. intros H; exact (SA_Trans_TVar _ _ _ _ H (SA_Refl _ _)). Qed.

#[export] Instance subk_kit : TKit subk := tkit_of_ren subk subk_var (fun Δ t A H => sub_rename H).

Theorem sub_subst {Δ S T} : Δ ⊢ S <: T -> forall (σ : tsub 0 0) Δ', trel subk σ Δ Δ' -> Δ' ⊢ subst σ S <: subst σ T.
Proof. apply sub_along; [exact _|intros D t B T0 H HB; exact (sub_trans H HB)]. Qed.

(** Instantiating the last entry [x] with a type [C] below its bound. *)
Corollary sub_instantiate {Δ x Q S T} C : tcons Δ x Q ⊢ S <: T -> Δ ⊢ C <: Q ->
  Δ ⊢ subst ⟦ x := C ⟧ S <: subst ⟦ x := C ⟧ T.
Proof. intros H HC; apply (sub_subst H); names; exact HC. Qed.
