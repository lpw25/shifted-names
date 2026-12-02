(** * Substitutions of two sorts commute

    Substituting [a] for sort [gi] then [b] for sort [gj] is substituting
    [b] then [a] with [b] applied to its payloads ([asub_commute]), when
    [gi] is not among the sorts of [gj]'s family: [b]'s payloads have no
    variables of [gi] for [a] to see.  Two inductions: on [a]'s nesting
    ([comm_gen]), and on [b]'s, for [b]'s morphism followed by a shift of
    the other sorts ([shift_gen]). *)
From Stdlib Require Import PArith NArith Arith Lia List Bool StrictProp Eqdep_dec.
From ShiftedNames.Core Require Import Trie Label Var Counts Based Skew ATrie Repr Point GApply GPMap
  Deep Compose Lookup Adjustment Laws Scoped Indexed Syntax Single SingleLaws SingleSubst SingleSubstLaws SingleComp SingleWeak.
Import ListNotations.

(** ** Shifts of raw variables *)

Lemma outer_dec d rv : {outer d rv} + {~ outer d rv}.
Proof.
  unfold outer; destruct (v_label rv) as [y|]; [left; discriminate|].
  destruct (le_dec d (v_index rv)) as [H|H]; [left; intros _; exact H|right; intros X; exact (H (X eq_refl))].
Qed.

Lemma not_outer d rv : ~ outer d rv -> v_label rv = None /\ v_index rv < d.
Proof.
  unfold outer; destruct rv as [[y|] i]; cbn [v_label v_index]; intros H; [exfalso; apply H; discriminate|].
  split; [reflexivity|]; apply Nat.nle_gt; intros X; apply H; intros _; exact X.
Qed.

Lemma shc_rup c dd X w : dd <= X -> shc c dd (rup X w) = rup (X + c) w.
Proof.
  intros H; destruct w as [[y|] i]; unfold shc, rup; cbn [v_label v_index]; [reflexivity|].
  destruct (Nat.ltb_spec (X + i) dd); [lia|]; f_equal; lia.
Qed.

Lemma shc_inner c dd d rv : ~ outer d rv -> d <= dd -> shc c dd rv = rv.
Proof.
  unfold outer; intros H Hd; destruct rv as [[y|] i]; cbn [v_label v_index] in *; [exfalso; apply H; discriminate|].
  unfold shc; cbn [v_label v_index]; destruct (Nat.ltb_spec i dd); [reflexivity|].
  exfalso; apply H; intros _; lia.
Qed.

(** A shift past [L - Bo], then one by [c] past what that crossed. *)
Lemma shc_gap c d Bo B L rv : Bo <= B -> B <= L ->
  shc c (d + (L - B)) (shc (L - Bo) d rv) = shc (L - Bo + c) d rv.
Proof.
  intros H1 H2; destruct rv as [[y|] i]; unfold shc; cbn [v_label v_index]; [reflexivity|].
  destruct (Nat.ltb_spec i d); cbn [v_label v_index].
  - destruct (Nat.ltb_spec i (d + (L - B))); [reflexivity|lia].
  - destruct (Nat.ltb_spec (L - Bo + i) (d + (L - B))); [lia|]; f_equal; lia.
Qed.

(** ** An adjustment's morphism, then a shift of the other sorts *)
Section Shift.
Context {n : nat} (sig : list (fam n)) (g : nat).
Local Notation Fg := (fnth sig g).
Local Notation t := (f_mask Fg).
Context (Ht : Is_true_s (nthb g t)) (Bo : vec n) (cs : ctors sig 0) (ks : klts sig sig) (HA : kl_all sig ks cs)
  (Hv : kl_vars sig ks cs).
Local Notation kl := (kget sig sig g ks).
Local Notation ag := (ag0 sig g Ht Bo cs kl).
Local Notation dext := (SingleSubst.dext sig g Bo).
Local Notation dstep := (dstep sig g Bo).

(** The shift: a substitution active on none of the family's sorts, at
    or past the payloads' scopes. *)
Context {gS : nat} (S : raw sig gS)
  (HS : forall o, nthb o t = true -> isact (nthm o (rS S)) = false)
  (HMB : forall o, nthb o t = true -> nthm o (rS S) = Shf -> get n o (rB S) <= get n o (rM S))
  (HB : forall o, nthb o t = true -> o <> g -> get n o Bo <= get n o (rB S)).

(** Its shift of sort [o]. *)
Definition cS (o : nat) : nat := match nthm o (rS S) with Shf => get n o (rM S) - get n o (rB S) | _ => 0 end.

Lemma S_var {o K L} (xs : kdesc (f_mask (fnth sig o)) (rS S) (rB S) (rM S) K L) Ho cc w :
  nthb o t = true ->
  exists w', at_var_gen o (rsub S xs) Ho cc w = cc L w' /\ var_raw w' = shc (cS o) (dsc_depth _ (cnt (f_mask (fnth sig o)) o) xs) (var_raw w).
Proof.
  intros Hto; destruct (at_var_ren sig (rsub S xs) Ho cc w (HS o Hto)) as (w' & E & R).
  exists w'; split; [exact E|]; rewrite R; cbn [rsub sS sB sM sx]; unfold cS.
  destruct (nthm o (rS S)); [rewrite shc_0; reflexivity|rewrite shc_0; reflexivity|reflexivity].
Qed.

Lemma S_L {t' : list bool} {K L} (xs : kdesc t' (rS S) (rB S) (rM S) K L) o :
  nthb o t' = true -> o < n -> nthb o t = true ->
  get _ (cnt t' o) K = dsc_depth _ (cnt t' o) xs + get n o (rB S) /\ get _ (cnt t' o) L = get _ (cnt t' o) K + cS o.
Proof.
  intros Ht' Hon Hto; destruct (kd_eqs t' xs o Ht' Hon) as [E1 E2]; split; [exact E1|].
  unfold cS; pose proof (HS o Hto) as Ha; pose proof (HMB o Hto) as Hm.
  destruct (nthm o (rS S)); cbn [mout isact] in *; [congruence|lia|]. specialize (Hm eq_refl); lia.
Qed.

Lemma shift_gen m : forall ρ, nnest ρ < m -> forall Kx Mx s1 s2 L01 L02 HL1 HL2 Hx K1 K2 L L'
    (d1 : dstep Kx L01 K1 L') (d2 : dstep Kx L02 K2 L) (xs : kdesc t (rS S) (rB S) (rM S) L L') v1 v2,
  s1 + vd (dext _ _ _ _ d1) = s2 + vd (dext _ _ _ _ d2) + cS g ->
  dsc_depth _ (cnt t g) xs <= s2 + vd (dext _ _ _ _ d2) ->
  (outer (vd (dext _ _ _ _ d2)) (var_raw v2) ->
     outer (vd (dext _ _ _ _ d1)) (var_raw v1) /\ rdown (vd (dext _ _ _ _ d1)) (var_raw v1) = rdown (vd (dext _ _ _ _ d2)) (var_raw v2)) ->
  (~ outer (vd (dext _ _ _ _ d2)) (var_raw v2) ->
     var_raw v1 = shc (cS g) (dsc_depth _ (cnt t g) xs) (var_raw v2) /\ ~ outer (vd (dext _ _ _ _ d1)) (var_raw v1)) ->
  kget sig sig g ks gS L L' (rsub S xs) (ag ρ Kx Mx s2 L02 HL2 Hx K2 L d2 v2) = ag ρ Kx Mx s1 L01 HL1 Hx K1 L' d1 v1.
Proof.
  induction m as [|m IH]; intros ρ Hn Kx Mx s1 s2 L01 L02 HL1 HL2 Hx K1 K2 L L' d1 d2 xs v1 v2 Hs Hdd Hout Hin; [lia|].
  pose proof (Is_true_s_elim Ht) as Hgm; pose proof (gi_lt2 sig g Ht) as Hgn.
  pose proof (Is_true_s_elim Hx) as Hx0.
  destruct (outer_dec (vd (dext _ _ _ _ d2)) (var_raw v2)) as [Ho2|Hi2].
  2: { destruct (Hin Hi2) as [E Hi1].
       destruct (not_outer _ _ Hi2) as [El2 Hl2]; destruct (not_outer _ _ Hi1) as [El1 Hl1].
       pose proof (W_inner (dext _ _ _ _ d2) _ El2 Hl2) as H2; pose proof (W_inner (dext _ _ _ _ d1) _ El1 Hl1) as H1.
       rewrite (ag_inner sig g Ht Bo cs ks _ _ _ _ _ _ _ d2 v2 H2 El2 Hl2), (ag_inner sig g Ht Bo cs ks _ _ _ _ _ _ _ d1 v1 H1 El1 Hl1).
       unfold SingleSubst.vres; rewrite (kl_var_o sig cs ks Hv _ Ht).
       destruct (S_var xs Ht (cg sig cs g) (mk_var (var_raw v2) H2) Hgm) as (w' & Ew & Rw).
       rewrite Ew; f_equal; apply var_eq; rewrite Rw; cbn [var_raw]; symmetry; exact E. }
  destruct (Hout Ho2) as [Ho1 Ed].
  pose proof (outer_down_wf (dext _ _ _ _ d2) v2 Ho2) as Hv'.
  destruct (napply ρ (rdown (vd (dext _ _ _ _ d2)) (var_raw v2))) as [w|[u ρ']] eqn:E.
  all: assert (E' : napply ρ (rdown (vd (dext _ _ _ _ d1)) (var_raw v1)) = napply ρ (rdown (vd (dext _ _ _ _ d2)) (var_raw v2))) by (rewrite Ed; reflexivity).
  all: rewrite E in E'.
  - assert (H2 : Is_true_s (wf_var (get _ (cnt t g) L) (rup (s2 + vd (dext _ _ _ _ d2)) w)))
      by (apply Is_true_s_intro, (pay_var_wf ρ Kx Mx s2 L02 (dext _ _ _ _ d2) (rdown (vd (dext _ _ _ _ d2)) (var_raw v2)) w Hx0); [apply Nat.eqb_eq, Is_true_s_elim, HL2|exact Hv'|exact E]).
    assert (Hv1' : wf_var Kx (rdown (vd (dext _ _ _ _ d1)) (var_raw v1)) = true) by (rewrite Ed; exact Hv').
    assert (H1 : Is_true_s (wf_var (get _ (cnt t g) L') (rup (s1 + vd (dext _ _ _ _ d1)) w)))
      by (apply Is_true_s_intro, (pay_var_wf ρ Kx Mx s1 L01 (dext _ _ _ _ d1) (rdown (vd (dext _ _ _ _ d1)) (var_raw v1)) w Hx0); [apply Nat.eqb_eq, Is_true_s_elim, HL1|exact Hv1'|exact E']).
    rewrite (ag_var sig g Ht Bo cs ks HA _ _ _ _ _ _ _ d2 v2 w H2 Ho2 E), (ag_var sig g Ht Bo cs ks HA _ _ _ _ _ _ _ d1 v1 w H1 Ho1 E').
    unfold SingleSubst.vres; rewrite (kl_var_o sig cs ks Hv _ Ht).
    destruct (S_var xs Ht (cg sig cs g) (mk_var _ H2) Hgm) as (w' & Ew & Rw).
    rewrite Ew; f_equal; apply var_eq; rewrite Rw; cbn [var_raw]; rewrite shc_rup by exact Hdd; f_equal; lia.
  - pose proof (napply_depth_aok _ _ _ _ _ _ Hx0 E) as Hdep.
    assert (Hρ : Is_true_s (aok (projT1 u) Mx ρ')) by (apply Is_true_s_intro, (pay_payload_ok ρ Kx Mx _ u ρ' Hx0 Hv' E)).
    pose proof (W_HL Mx s2 (dext _ _ _ _ d2) HL2) as HLb; pose proof (W_HL Mx s1 (dext _ _ _ _ d1) HL1) as HLa.
    rewrite (ag_pay sig g Ht Bo cs ks HA _ _ _ _ _ _ _ d2 v2 u ρ' HLb Hρ Ho2 E), (ag_pay sig g Ht Bo cs ks HA _ _ _ _ _ _ _ d1 v1 u ρ' HLa Hρ Ho1 E').
    unfold SingleSubst.pres.
    refine (kl_comp sig ks cs HA (kl_all_get sig ks cs HA g)
              (sraw (nsub sig g Ht Bo (projT1 u) (dge d2) _)) S (sraw (nsub sig g Ht Bo (projT1 u) (dge d1) _)) _ _ _ _ _).
    intros o Ho Hb K' Lm' L'' yf yg yh w.
    pose proof (f_mask_lt _ _ (Is_true_s_elim Hb)) as Hon.
    cbn [sraw rS rB rM SingleSubst.nsub sS sB sM] in yf, yh.
    destruct (kd_eqs _ xs g Hgm Hgn) as [X1 _].
    destruct (Nat.eq_dec o g) as [->|Hne].
    + rewrite !(nsub_var_gi sig g Ht Bo).
      destruct (kd_eqs _ yf g Hgm Hgn) as [F1 F2]; destruct (kd_eqs _ yh g Hgm Hgn) as [H1 _]; destruct (kd_eqs _ yg g Hgm Hgn) as [G1 _].
      rewrite nthm_amodes, Nat.add_0_r, Nat.eqb_refl in F2; apply Nat.ltb_lt in Hgn as Hgn'; rewrite Hgn' in F2; cbn [mout] in F2.
      rewrite get_ext_vec, Hgm in F2.
      assert (Ep : vd (dext _ _ _ _ (pay_step sig g Ht Bo (dge d1) yh)) = vd (dext _ _ _ _ (pay_step sig g Ht Bo (dge d2) yf)))
        by (cbn [SingleSubst.dext de pay_step vd]; lia).
      apply (IH ρ'); [lia| | | |].
      * rewrite Ep; lia.
      * cbn [SingleSubst.dext de pay_step vd]; lia.
      * intros Hw; rewrite Ep; split; [exact Hw|reflexivity].
      * intros Hw; split; [|rewrite Ep; exact Hw].
        symmetry; apply (shc_inner _ _ (vd (dext _ _ _ _ (pay_step sig g Ht Bo (dge d2) yf))) _ Hw).
        cbn [SingleSubst.dext de pay_step vd]; lia.
    + assert (Hto : nthb o t = true) by exact Ho.
      destruct (nsub_var_o sig g Ht Bo (dge d2) (ag ρ' (projT1 u) Mx (s2 + vd (dext _ _ _ _ d2)) (get _ (cnt t g) L) HLb Hρ) yf Hb (cg sig cs o) w Hne Hto) as (w1 & E1 & R1).
      destruct (nsub_var_o sig g Ht Bo (dge d1) (ag ρ' (projT1 u) Mx (s1 + vd (dext _ _ _ _ d1)) (get _ (cnt t g) L') HLa Hρ) yh Hb (cg sig cs o) w Hne Hto) as (w3 & E3 & R3).
      rewrite E1, E3, (kl_var_o sig cs ks Hv _ Hb).
      destruct (S_var yg Hb (cg sig cs o) w1 Hto) as (w2 & E2 & R2).
      rewrite E2; f_equal; apply var_eq; rewrite R2, R1, R3.
      destruct (kd_eqs _ yf o (Is_true_s_elim Hb) Hon) as [F1 F2]; destruct (kd_eqs _ yh o (Is_true_s_elim Hb) Hon) as [H1 _].
      destruct (S_L yg o (Is_true_s_elim Hb) Hon Hto) as [G1 _].
      destruct (S_L xs o Hto Hon Hto) as [X3 X4].
      apply Nat.eqb_neq in Hne as Hne'; apply Nat.ltb_lt in Hon as Hon'.
      rewrite nthm_amodes, Nat.add_0_r, Hne', Hon' in F2; cbn [mout] in F2.
      rewrite get_ext_vec, Hto in F2; rewrite !get_upd, Hne' in F1, H1.
      pose proof (HB o Hto Hne) as HBo.
      match goal with |- shc ?c ?a (shc ?b ?d ?r) = shc ?e ?f ?r =>
        assert (Ea : a = d + (get _ (cnt t o) L - get n o (rB S))) by lia;
        assert (Ef : f = d) by lia; assert (Ee : e = b + c) by lia; rewrite Ea, Ef, Ee; apply shc_gap; lia end.
Qed.

End Shift.
