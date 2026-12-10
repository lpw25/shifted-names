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
    what the entries' bounds are below ([sub_rel]); renaming (so
    weakening), narrowing and substitution are instances.  Transitivity
    and narrowing are proved together, by induction on the size of the
    middle type.  Narrowing is a relation on telescopes ([TeleRel.v])
    whose entries are variables with their bounds or, for the narrowed
    one, a variable whose new bound is below the old: so it goes under
    binders like the others, and no substitution in the middle of a
    telescope is needed.  Sizes of types are kept by renamings
    ([Renaming.v]): the induction goes under a binder by opening it with
    a name, a renaming. *)

From Stdlib Require Import Arith List StrictProp Lia String.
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

Lemma size_rdrop {N} l (R : ty N) : size (rdrop l R) <= size R.
Proof.
  induction R as [? v|?|? A IA B IB|? A IA B IB|?|? l0 A IA R IH]; cbn [rdrop size]; try lia.
  destruct (String.eqb l l0); cbn [size]; lia.
Qed.

Lemma rlook_size {N} l (R : ty N) A : rlook l R = Some A -> size A < size R.
Proof.
  induction R as [? v|?|? A' IA B IB|? A' IA B IB|?|? l' A' IA' R IH]; try discriminate.
  cbn [rlook size]; destruct (String.eqb l l'); [intros [=<-]; lia|intros E; specialize (IH _ E); lia].
Qed.

Lemma size_rdrop_lt {N} l (R : ty N) A : rlook l R = Some A -> size (rdrop l R) < size R.
Proof.
  induction R as [? v|?|? A' IA B IB|? A' IA B IB|?|? l' A' IA' R IH]; try discriminate.
  cbn [rlook rdrop size]; pose proof (size_rdrop l R).
  destruct (String.eqb l l'); [lia|intros E; specialize (IH _ E); cbn [size]; lia].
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

Theorem size_rename {N} (A : ty N) : forall {M} (r : renaming N M), size (rename r A) = size A.
Proof.
  induction A as [? v|?|? A IHA B IHB|? A IHA B IHB|?|? l A IHA R IHR]; intros M r.
  - rewrite ren_tyvar; reflexivity.
  - names; reflexivity.
  - rewrite ren_arr; cbn [size]; rewrite IHA, IHB; reflexivity.
  - rewrite ren_all; cbn [size]; rewrite IHA, IHB; reflexivity.
  - names; reflexivity.
  - rewrite ren_trcons; cbn [size]; rewrite IHA, IHR; reflexivity.
Qed.

(** Opening a binder with a name, and weakening, keep sizes. *)
Lemma size_open (B : ty 1) x : size (subst ⟦ · \ x ⟧ B) = size B.
Proof. rewrite <- (size_rename B (rn_open x)); f_equal; names; reflexivity. Qed.

Lemma size_weaken (A : ty 0) y : size (subst ⟦ \ y as _ ⟧ A) = size A.
Proof. rewrite <- (size_rename A (rn_weaken y)); f_equal; names; reflexivity. Qed.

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

(** Subtyping is kept by a substitution [σ] related to the contexts by a
    relation [P] with a kit, provided an entry's image is below whatever
    the entry's bound is below.  Renaming, narrowing and substitution are
    instances. *)
Section Rel.
Context (P : tctx -> ty 0 -> ty 0 -> Prop) {HK : TKit P}.
Hypothesis HP : forall Δ t B T, P Δ t B -> Δ ⊢ B <: T -> Δ ⊢ t <: T.

Theorem sub_rel {Δ S T} : Δ ⊢ S <: T -> forall (σ : tsub 0 0) Δ', trel P σ Δ Δ' -> Δ' ⊢ subst σ S <: subst σ T.
Proof.
  induction 1 as [Δ S|Δ S|Δ v U T Hv _ IH|Δ S1 S2 T1 T2 _ IH1 _ IH2|Δ S1 S2 T1 T2 _ IH1 _ IH2|Δ S Hs
                 |Δ S l U R V Hl HV IHV HR IHR]; intros σ Δ' Hσ.
  - cbn; apply SA_Top.
  - apply SA_Refl.
  - exact (HP _ _ _ _ (Hσ v U Hv) (IH _ _ Hσ)).
  - cbn; apply SA_Arrow; [apply IH1|apply IH2]; exact Hσ.
  - cbn; apply SA_All; [apply (IH1 _ _ Hσ)|intros x].
    refine (sconv _ _ (IH2 x ⟦ x | R \ x | R[σ] ⟧ (tcons Δ' x (subst σ T1)) _) _ _); names; same_form.
  - apply SA_RNil, is_rcd_subst, Hs.
  - change (Δ' ⊢ subst σ S <: trcons l (subst σ U) (subst σ R)).
    apply (SA_RCons _ _ _ _ _ (subst σ V)); [apply rlook_subst, Hl|apply IHV, Hσ|].
    rewrite rdrop_subst; [apply IHR, Hσ|intros Ht].
    destruct (sub_var_tail HR (var_tail_rdrop l R Ht)) as [ [v ->]| ->]; [discriminate|].
    rewrite rlook_rdrop_same in Hl; discriminate.
Qed.

End Rel.

(** ** Renaming *)

Theorem sub_rename {Δ S T} : Δ ⊢ S <: T -> forall (σ : tsub 0 0) Δ', trel tren σ Δ Δ' -> Δ' ⊢ subst σ S <: subst σ T.
Proof. apply sub_rel; [exact _|intros D t B T0 [w [-> Hw] ] HB; exact (SA_Trans_TVar _ _ _ _ Hw HB)]. Qed.

Corollary sub_weaken {Δ S T} y B : Δ ⊢ S <: T -> tcons Δ y B ⊢ subst ⟦ \ y as _ ⟧ S <: subst ⟦ \ y as _ ⟧ T.
Proof. intros H; apply (sub_rename H); names. Qed.

(** ** Narrowing and transitivity *)

(** Transitivity through [Q]. *)
Definition trans_at (Q : ty 0) : Prop := forall Δ S T, Δ ⊢ S <: Q -> Δ ⊢ Q <: T -> Δ ⊢ S <: T.

(** The narrowing relation: an entry goes to a variable with its bound
    ([tren]), or to a variable whose bound is below the entry's, which is
    of size at most [m]. *)
Definition nrel (m : nat) (Δ : tctx) (t B : ty 0) : Prop :=
  tren Δ t B \/ (size B <= m /\ exists w P, t = tyvar w /\ thas Δ w P /\ Δ ⊢ P <: B).

Lemma nrel_wk m : twk_stable (nrel m).
Proof.
  intros Δ t A y B [H|[Hs [w [P [-> [Hw HP] ] ] ] ] ]; [left; exact (tren_wk Δ t A y B H)|right].
  split; [rewrite size_weaken; exact Hs|].
  exists (vshift_free y w), (subst ⟦ \ y as _ ⟧ P); split; [apply sub_tv_rename, apply_var_weaken|].
  split; [apply thas_shift, Hw|apply sub_weaken, HP].
Qed.

Lemma nrel_var m Δ v A : thas Δ v A -> nrel m Δ (tyvar v) A.
Proof. intros H; left; exists v; split; [reflexivity|exact H]. Qed.

#[local] Instance nrel_kit m : TKit (nrel m) := {| tkit_var := nrel_var m; tkit_wk := nrel_wk m |}.

Theorem sub_narrow m (Htr : forall Q, size Q <= m -> trans_at Q) {Δ S T} :
  Δ ⊢ S <: T -> forall (σ : tsub 0 0) Δ', trel (nrel m) σ Δ Δ' -> Δ' ⊢ subst σ S <: subst σ T.
Proof.
  apply sub_rel; [exact _|intros D t B T0 [ [w [-> Hw] ]|[Hs [w [P [-> [Hw HP] ] ] ] ] ] HB].
  - exact (SA_Trans_TVar _ _ _ _ Hw HB).
  - exact (SA_Trans_TVar _ _ _ _ Hw (Htr _ Hs _ _ _ HP HB)).
Qed.

(** Narrowing the last entry, through a [Q] transitivity goes through. *)
Lemma narrow_last {Δ x Q P S T} (Htr : forall Q', size Q' <= size Q -> trans_at Q') :
  tcons Δ x Q ⊢ S <: T -> Δ ⊢ P <: Q -> tcons Δ x P ⊢ S <: T.
Proof.
  intros H HP; refine (sconv _ _ (sub_narrow (size Q) Htr H identity (tcons Δ x P) _) _ _); [|names; same_form..].
  names; right; split; [rewrite size_weaken; reflexivity|].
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

Lemma size_pos {N} (A : ty N) : 0 < size A.
Proof. destruct A; cbn [size]; lia. Qed.

Theorem sub_trans_n n : forall Q, size Q <= n -> trans_at Q.
Proof.
  induction n as [|n IHn]; intros Q Hn; [pose proof (size_pos Q); lia|].
  intros Δ S T HSQ; revert Hn T.
  induction HSQ as [Δ S|Δ S|Δ v U Q Hv _ IH|Δ S1 S2 T1 T2 H1 _ H2 _|Δ S1 S2 T1 T2 H1 _ H2 _|Δ S Hs
                   |Δ S l U R V Hl HV _ HR IHR]; intros Hn T HQT; cbn [size] in Hn.
  - rewrite (sub_inv_top HQT); apply SA_Top.
  - exact HQT.
  - exact (SA_Trans_TVar _ _ _ _ Hv (IH Hn T HQT)).
  - destruct (sub_inv_arr HQT) as [->|[A' [B' [-> [HA HB] ] ] ] ]; [apply SA_Top|apply SA_Arrow].
    + refine (IHn T1 _ _ _ _ HA H1); lia.
    + refine (IHn T2 _ _ _ _ H2 HB); lia.
  - destruct (sub_inv_all HQT) as [->|[A' [B' [-> [HA HB] ] ] ] ]; [apply SA_Top|apply SA_All].
    + refine (IHn T1 _ _ _ _ HA H1); lia.
    + intros x; refine (IHn (subst ⟦ · \ x ⟧ T2) _ _ _ _ (narrow_last _ (H2 x) HA) (HB x)).
      * rewrite size_open; lia.
      * intros Q' HQ'; apply IHn; lia.
  - destruct (sub_inv_nil HQT) as [->| ->]; [apply SA_Top|apply SA_RNil, Hs].
  - assert (Hsz : size (rdrop l R) <= n) by (pose proof (size_rdrop l R); lia).
    revert Hl HV HR IHR Hn Hsz; remember (trcons l U R) as Q eqn:EQ in HQT.
    induction HQT as [Δ' Q'|Δ' Q'|Δ' v U' T' _ _ _|Δ' S1 S2 T1 T2|Δ' S1 S2 T1 T2|Δ' Q' Hs
                     |Δ' Q' l' U' R' V' Hl' HV' _ HR' IHR']; intros Hl HV HR IHR Hn Hsz; subst;
      try discriminate.
    + apply SA_Top.
    + exact (SA_RCons _ _ _ _ _ _ Hl HV HR).
    + apply IHR; [lia|apply SA_RNil, is_rcd_rdrop, Hs].
    + specialize (IHR' eq_refl Hl HV HR IHR Hn Hsz).
      cbn [rlook] in Hl'; revert Hl'; destruct (String.eqb_spec l' l) as [->|Hne]; intros Hl'.
      * injection Hl' as <-.
        apply (SA_RCons _ _ _ _ _ V Hl); [refine (IHn U _ _ _ _ HV HV'); lia|exact IHR'].
      * change (rlook l' R = Some V') in Hl'.
        destruct (sub_rlook HR l' V') as [ [w ->]|[W [HW HWV] ] ];
          [rewrite rlook_rdrop; apply String.eqb_neq in Hne; rewrite Hne; exact Hl'|discriminate|].
        apply (SA_RCons _ _ _ _ _ W HW); [|exact IHR'].
        refine (IHn V' _ _ _ _ HWV HV'); pose proof (rlook_size _ _ _ Hl'); lia.
Qed.

Theorem sub_trans {Δ S Q T} : Δ ⊢ S <: Q -> Δ ⊢ Q <: T -> Δ ⊢ S <: T.
Proof. exact (sub_trans_n (size Q) Q (le_n _) Δ S T). Qed.

Theorem sub_narrowing {Δ x Q P S T} : tcons Δ x Q ⊢ S <: T -> Δ ⊢ P <: Q -> tcons Δ x P ⊢ S <: T.
Proof. apply narrow_last; intros Q' _; exact (sub_trans_n (size Q') Q' (le_n _)). Qed.

(** ** Substitution *)

(** The relation for substitutions: an entry goes to a type below its bound. *)
Definition subk (Δ : tctx) (t B : ty 0) : Prop := Δ ⊢ t <: B.

Lemma subk_wk : twk_stable subk.
Proof. intros Δ t A y B H; exact (sub_weaken y B H). Qed.

Lemma subk_var Δ v A : thas Δ v A -> subk Δ (tyvar v) A.
Proof. intros H; exact (SA_Trans_TVar _ _ _ _ H (SA_Refl _ _)). Qed.

#[export] Instance subk_kit : TKit subk := {| tkit_var := subk_var; tkit_wk := subk_wk |}.

Theorem sub_subst {Δ S T} : Δ ⊢ S <: T -> forall (σ : tsub 0 0) Δ', trel subk σ Δ Δ' -> Δ' ⊢ subst σ S <: subst σ T.
Proof. apply sub_rel; [exact _|intros D t B T0 H HB; exact (sub_trans H HB)]. Qed.

(** Instantiating the last entry [x] with a type [C] below its bound. *)
Corollary sub_instantiate {Δ x Q S T} C : tcons Δ x Q ⊢ S <: T -> Δ ⊢ C <: Q ->
  Δ ⊢ subst ⟦ x := C ⟧ S <: subst ⟦ x := C ⟧ T.
Proof. intros H HC; apply (sub_subst H); names. Qed.
