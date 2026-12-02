(** * Composition of substitutions of a sort, on the [Multi] core

    Substituting by [a] then by [b] is substituting by their composite,
    on any family ([asub_comp]): the family's composition law, with the
    sort's parts related by [comp_gen], by induction on the nesting of
    the adjustment: a payload of [a] substituted by [b] is the payload
    with its own adjustment composed with [b] (the payload family's
    composition law again, sort by sort). *)
From Stdlib Require Import PArith NArith Arith Lia List Bool StrictProp.
From ShiftedNames.Core Require Import Normalise HShow Braun HShowB Trie Label Var Counts Based Skew ATrie Repr Point GApply
  Deep Adjustment Laws Scoped Indexed Syntax Multi MultiLaws MultiSubst MultiPMap.
Import ListNotations.

Section MComp.
Context {n : nat} (sig : list (fam n)) (Hw : Is_true_s (wfs sig 0)) (cs : ctors sig 0) (ks : klts sig sig).
Context (i : nat) (Ht : Is_true_s (nthb (plus_r 0 i) (f_mask (fnth sig i)))) (Bo : vec n).
Local Notation Fi := (fnth sig i).
Local Notation gi := (plus_r 0 i).
Local Notation t := (f_mask Fi).
Context (Hv : kl_vars sig ks cs).
Local Notation kli := (kget sig sig i ks).
Context (HLi : kl_laws sig ks cs Fi kli).
Local Notation ag := (ag0 sig i Ht Bo Hw cs kli).
Context {M P : nat} (b : adj (pterm sig i Bo) M P).
Local Notation rb := (radj_n (adj_raw b)).
Local Notation asb := (asub_at sig i Ht Bo Hw cs kli b Fi).

(** [b] on a variable of the family: its morphism. *)
Lemma b_var {Lm L} (xg : kdesc t (single gi) (upd n gi M Bo) (upd n gi P Bo) Lm L) w :
  kli Lm L (asb xg) (cget sig 0 i cs Lm w)
  = ag rb M P 0 P top_HL (top_aok b) Lm L {| dS := single gi; dB := upd n gi M Bo; dM := upd n gi P Bo; dsh := zeros (n := n); dx := xg; dact := single_act i; dok := top_ok sig i Ht Bo M P |} w.
Proof.
  pose proof (Is_true_s_elim Ht) as Hgm; pose proof (f_mask_lt _ _ Hgm) as Hgn; pose proof (fnth_lt _ _ _ Hgm) as Hil.
  pose proof (Hv i Hil) as HV; unfold kl_var_at in HV; rewrite HV; clear HV.
  unfold asub_at; cbn [sf sS sB sM sx]; rewrite mpart_aparts_eq by exact Hil.
  unfold at_var_gen; cbn [sx sS sB sM sf].
  pose proof (dsel_spec _ (cnt t gi) _ _ _ _ _ xg (cnt_lt _ _ _ Hgm Hgn)) as Dg.
  destruct (dsel _ (cnt t gi) xg) as [Hg|co].
  2: { exfalso; rewrite nthb_restrS, nthb_single, Nat.eqb_refl in Dg by assumption; destruct Dg; discriminate. }
  rewrite amorph_ag0; reflexivity.
Qed.

Lemma pcc_i k {Lm L} sh_f sh_h (Hsf : Is_true_s (shb sig i Bo Lm k sh_f)) (Hsh : Is_true_s (shb sig i Bo L k sh_h))
    (xg : kdesc t (single gi) (upd n gi M Bo) (upd n gi P Bo) Lm L)
    (m3 : forall K' L', dstep sig i Bo k (get _ (cnt t gi) Lm) K' L' -> var (get _ (cnt t gi) K') -> f_fam Fi @ L')
    (m3' : forall K' L', dstep sig i Bo k (get _ (cnt t gi) L) K' L' -> var (get _ (cnt t gi) K') -> f_fam Fi @ L')
    (Hm : forall K' Lm' L' (df' : dstep sig i Bo k (get _ (cnt t gi) Lm) K' Lm')
            (xg' : kdesc t (single gi) (upd n gi M Bo) (upd n gi P Bo) Lm' L') (dh' : dstep sig i Bo k (get _ (cnt t gi) L) K' L') v,
          vd (dext sig i Ht Bo _ _ _ _ df') = vd (dext sig i Ht Bo _ _ _ _ dh') -> dsh sig i Bo _ _ _ _ df' = dsh sig i Bo _ _ _ _ dh' ->
          dB sig i Bo _ _ _ _ df' = dB sig i Bo _ _ _ _ dh' ->
          kli Lm' L' (asb xg') (m3 K' Lm' df' v) = m3' K' L' dh' v)
    (E : sh_f = sh_h) :
  partcomp sig Fi gi kli (sf (asb xg)) (mpart sig 0 i (sf (nsub sig i Ht Bo Hw cs sh_f k Hsf m3)))
    (mpart sig 0 i (sf (asb xg))) (mpart sig 0 i (sf (nsub sig i Ht Bo Hw cs sh_h k Hsh m3'))).
Proof.
  pose proof (Is_true_s_elim Ht) as Hgm; pose proof (f_mask_lt _ _ Hgm) as Hgn; pose proof (fnth_lt _ _ _ Hgm) as Hil.
  unfold nsub, asub_at; cbn [sf sS sB sM sx]; rewrite !mpart_aparts_eq by exact Hil; cbv beta.
  intros Hh K' Lm' L' xh xf xg' v.
  pose proof (dsel_spec _ (cnt t gi) _ _ _ _ _ xf (cnt_lt _ _ _ Hgm Hgn)) as Df.
  destruct (dsel _ (cnt t gi) xf) as [Hf|co].
  2: { exfalso; rewrite nthb_restrS, nthb_allT in Df by assumption; destruct Df; discriminate. }
  symmetry; apply Hm.
  - cbn [dext vd dx dS dB dM dsh].
    destruct (kd_eqs _ xh _ Hgm Hgn) as [H1 _]; destruct (kd_eqs _ xf _ Hgm Hgn) as [H2 _]; lia.
  - exact E.
  - reflexivity.
Qed.

Lemma pcc_o k {Lm L} sh_f sh_h (Hsf : Is_true_s (shb sig i Bo Lm k sh_f)) (Hsh : Is_true_s (shb sig i Bo L k sh_h))
    (xg : kdesc t (single gi) (upd n gi M Bo) (upd n gi P Bo) Lm L)
    (m3 : forall K' L', dstep sig i Bo k (get _ (cnt t gi) Lm) K' L' -> var (get _ (cnt t gi) K') -> f_fam Fi @ L')
    (m3' : forall K' L', dstep sig i Bo k (get _ (cnt t gi) L) K' L' -> var (get _ (cnt t gi) K') -> f_fam Fi @ L') q (Hq : q < length sig) (Hqi : q <> i)
    (E : sh_f = sh_h) :
  partcomp sig (fnth sig q) (plus_r 0 q) (kget sig sig q ks) (sf (asb xg)) (mpart sig 0 q (sf (nsub sig i Ht Bo Hw cs sh_f k Hsf m3)))
    (mpart sig 0 q (sf (asb xg))) (mpart sig 0 q (sf (nsub sig i Ht Bo Hw cs sh_h k Hsh m3'))).
Proof.
  pose proof (wfs_nth sig 0 q Hw Hq) as Hqm; pose proof (f_mask_lt _ _ Hqm) as Hqn.
  assert (Hgi : plus_r 0 q <> gi) by (intros Eq; apply plus_r_inj in Eq; contradiction).
  apply Nat.eqb_neq in Hgi as Hgi'.
  unfold nsub, asub_at; cbn [sf sS sB sM sx].
  mp_ne Hq Hqi. mp_ne Hq Hqi. mp_ne Hq Hqi. cbv beta.
  intros Hh K' Lm' L' xh xf xg' v.
  pose proof (dsel_spec _ (cnt (f_mask (fnth sig q)) (plus_r 0 q)) _ _ _ _ _ xf (cnt_lt _ _ _ Hqm Hqn)) as Df.
  destruct (dsel _ _ xf) as [Hf|co].
  2: { exfalso; rewrite nthb_restrS, nthb_allT in Df by assumption; destruct Df; discriminate. }
  pose proof (Hv q Hq) as HV; unfold kl_var_at in HV.
  cbv beta delta [shift_part]; rewrite HV; clear HV; cbn [sf sS sB sM sx].
  mp_ne Hq Hqi; cbv beta; unfold at_var_gen; cbn [sx sS sB sM sf].
  pose proof (dsel_spec _ (cnt (f_mask (fnth sig q)) (plus_r 0 q)) _ _ _ _ _ xg' (cnt_lt _ _ _ Hqm Hqn)) as Dg.
  destruct (dsel _ _ xg') as [Hg|cog].
  - exfalso; rewrite nthb_restrS, nthb_single, Hgi' in Dg by assumption; discriminate.
  - f_equal; apply var_eq; rewrite (proj2 Dg); cbn [var_raw].
    destruct (kd_eqs _ xh _ Hqm Hqn) as [H1 _]; destruct (kd_eqs _ xf _ Hqm Hqn) as [H2 _].
    assert (Ed : dsc_depth _ (cnt (f_mask (fnth sig q)) (plus_r 0 q)) xh = dsc_depth _ (cnt (f_mask (fnth sig q)) (plus_r 0 q)) xf) by lia.
    rewrite Ed, E; reflexivity.
Qed.

Lemma comp_gen m : forall ρ, nnest ρ < m -> forall Kx s L01 L02 HL1 HL2 Hx1 Hx2 K Lm L
    (df : dstep sig i Bo Kx L01 K Lm) (xg : kdesc t (single gi) (upd n gi M Bo) (upd n gi P Bo) Lm L)
    (dh : dstep sig i Bo Kx L02 K L) v,
  vd (dext sig i Ht Bo _ _ _ _ df) = vd (dext sig i Ht Bo _ _ _ _ dh) -> dsh sig i Bo _ _ _ _ df = dsh sig i Bo _ _ _ _ dh ->
  dB sig i Bo _ _ _ _ df = dB sig i Bo _ _ _ _ dh ->
  kli Lm L (asb xg) (ag ρ Kx M s L01 HL1 Hx1 K Lm df v) = ag (Compose.compose rb ρ) Kx P s L02 HL2 Hx2 K L dh v.
Proof.
  induction m as [|m IH]; intros ρ Hn Kx s L01 L02 HL1 HL2 Hx1 Hx2 K Lm L df xg dh v Dd Dsh DB; [lia|].
  pose proof (Is_true_s_elim Ht) as Hgm; pose proof (f_mask_lt _ _ Hgm) as Hgn; pose proof (fnth_lt _ _ _ Hgm) as Hil.
  pose proof (Is_true_s_elim Hx1) as Hx1b; pose proof (Is_true_s_elim Hx2) as Hx2b.
  set (dg := {| dS := single gi; dB := upd n gi M Bo; dM := upd n gi P Bo; dsh := zeros (n := n); dx := xg; dact := single_act i; dok := top_ok sig i Ht Bo M P |} : dstep sig i Bo M P Lm L).
  (* the depths: [b]'s is [s] past [a]'s *)
  assert (Dg : vd (dext sig i Ht Bo _ _ _ _ dg) = s + vd (dext sig i Ht Bo _ _ _ _ df)).
  { unfold dg; cbn [dext vd dx dS dB dM dsh]. destruct (kd_eqs _ xg _ Hgm Hgn) as [E1 _].
    pose proof (vext_L (dext sig i Ht Bo _ _ _ _ df)) as E2; cbn [dext vd] in E2.
    apply Is_true_s_elim, Nat.eqb_eq in HL1.
    rewrite get_upd, Nat.eqb_refl in E1; apply Nat.ltb_lt in Hgn as Hl; rewrite Hl in E1; lia. }
  destruct (option_cases (v_label (var_raw v))) as [[y El]|El];
    [|destruct (lt_dec (v_index (var_raw v)) (vd (dext sig i Ht Bo _ _ _ _ df))) as [Hi|Hi]].
  2: { pose proof (W_inner (dext sig i Ht Bo _ _ _ _ df) _ El Hi) as H.
       rewrite (ag0_inner sig i Ht Bo Hw cs kli _ _ _ _ _ _ _ df v H El Hi); unfold vres; rewrite b_var.
       assert (Hi' : v_index (var_raw v) < vd (dext sig i Ht Bo _ _ _ _ dg)) by lia.
       pose proof (W_inner (dext sig i Ht Bo _ _ _ _ dg) _ El Hi') as H'.
       rewrite (ag0_inner sig i Ht Bo Hw cs kli _ _ _ _ _ _ _ dg (mk_var (var_raw v) H) H' El Hi').
       assert (Hi2 : v_index (var_raw v) < vd (dext sig i Ht Bo _ _ _ _ dh)) by lia.
       rewrite (ag0_inner sig i Ht Bo Hw cs kli _ _ _ _ _ _ _ dh v H' El Hi2); reflexivity. }
  all: assert (Hr1 : outer (vd (dext sig i Ht Bo _ _ _ _ df)) (var_raw v)) by (unfold outer; intros; first [lia|congruence]).
  all: assert (Hrh : outer (vd (dext sig i Ht Bo _ _ _ _ dh)) (var_raw v)) by (rewrite <- Dd; exact Hr1).
  all: pose proof (outer_down_wf (dext sig i Ht Bo _ _ _ _ df) v Hr1) as Hv'.
  all: pose proof (napply_ncompose (adj_raw b) ρ (rdown (vd (dext sig i Ht Bo _ _ _ _ df)) (var_raw v)) (aok_wf _ _ _ Hx1b)) as Hc.
  all: assert (Ed : rdown (vd (dext sig i Ht Bo _ _ _ _ dh)) (var_raw v) = rdown (vd (dext sig i Ht Bo _ _ _ _ df)) (var_raw v)) by (rewrite Dd; reflexivity).
  all: rewrite <- Ed in Hc at 1.
  all: destruct (napply ρ (rdown (vd (dext sig i Ht Bo _ _ _ _ df)) (var_raw v))) as [w'|[u3 ρ3]] eqn:E.
  (* the payload's variable *)
  1,3: assert (H1 : Is_true_s (wf_var (get _ (cnt t gi) Lm) (rup (s + vd (dext sig i Ht Bo _ _ _ _ df)) w')))
         by (apply Is_true_s_intro, (pay_var_wf ρ Kx M s L01 (dext sig i Ht Bo _ _ _ _ df) (rdown (vd (dext sig i Ht Bo _ _ _ _ df)) (var_raw v)) w' Hx1b);
             [apply Nat.eqb_eq, Is_true_s_elim, HL1|exact Hv'|exact E]);
       rewrite (ag0_var sig i Ht Bo Hw cs kli ks HLi _ _ _ _ _ _ _ df v w' H1 Hr1 E); unfold vres; rewrite b_var;
       fold dg;
       assert (Hrg : outer (vd (dext sig i Ht Bo _ _ _ _ dg)) (rup (s + vd (dext sig i Ht Bo _ _ _ _ df)) w')) by (rewrite Dg; apply outer_up);
       assert (Hdn : rdown (vd (dext sig i Ht Bo _ _ _ _ dg)) (rup (s + vd (dext sig i Ht Bo _ _ _ _ df)) w') = w') by (rewrite Dg; apply down_up);
       assert (Hwv : wf_var M w' = true)
         by (pose proof (res_wf Kx M ρ _ Hx1b Hv') as X; rewrite E in X; exact X);
       destruct (napply rb w') as [z|[u2 ρ2]] eqn:E2;
       [ assert (E2' : napply rb (rdown (vd (dext sig i Ht Bo _ _ _ _ dg)) (var_raw (mk_var (rup (s + vd (dext sig i Ht Bo _ _ _ _ df)) w') H1))) = inl z) by (cbn [var_raw]; rewrite Hdn; exact E2);
         assert (H2 : Is_true_s (wf_var (get _ (cnt t gi) L) (rup (0 + vd (dext sig i Ht Bo _ _ _ _ dg)) z)))
           by (apply Is_true_s_intro, (pay_var_wf rb M P 0 P (dext sig i Ht Bo _ _ _ _ dg) w' z (Is_true_s_elim (top_aok b))); [reflexivity|exact Hwv|exact E2]);
         rewrite (ag0_var sig i Ht Bo Hw cs kli ks HLi _ _ _ _ _ _ _ dg (mk_var (rup (s + vd (dext sig i Ht Bo _ _ _ _ df)) w') H1) z H2 Hrg E2');
         assert (H3 : Is_true_s (wf_var (get _ (cnt t gi) L) (rup (s + vd (dext sig i Ht Bo _ _ _ _ dh)) z))) by (rewrite <- Dd, <- Dg; exact H2);
         rewrite (ag0_var sig i Ht Bo Hw cs kli ks HLi _ _ _ _ _ _ _ dh v z H3 Hrh) by (rewrite Hc; first [reflexivity|exact E2]);
         unfold vres; f_equal; apply var_eq; cbn [var_raw]; rewrite Dg, Dd; reflexivity
       | assert (E2' : napply rb (rdown (vd (dext sig i Ht Bo _ _ _ _ dg)) (var_raw (mk_var (rup (s + vd (dext sig i Ht Bo _ _ _ _ df)) w') H1))) = inr (u2, ρ2)) by (cbn [var_raw]; rewrite Hdn; exact E2);
         assert (Hρ2 : Is_true_s (aok (projT1 u2) P ρ2)) by (apply Is_true_s_intro, (pay_payload_ok rb M P w' u2 ρ2 (Is_true_s_elim (top_aok b)) Hwv E2));
         pose proof (W_HL P 0 (dext sig i Ht Bo _ _ _ _ dg) top_HL) as HLa; pose proof (W_HL P s (dext sig i Ht Bo _ _ _ _ dh) HL2) as HLb;
         rewrite (ag0_pay sig i Ht Bo Hw cs kli ks HLi _ _ _ _ _ _ _ dg (mk_var (rup (s + vd (dext sig i Ht Bo _ _ _ _ df)) w') H1) u2 ρ2 HLa Hρ2 Hrg E2');
         rewrite (ag0_pay sig i Ht Bo Hw cs kli ks HLi _ _ _ _ _ _ _ dh v u2 ρ2 HLb Hρ2 Hrh) by (rewrite Hc; first [reflexivity|exact E2]);
         rewrite (pres_eqsh sig i Ht Bo Hw cs kli dg dh _ _ (sh_of_eqL sig i Bo dg dh));
         apply (f_equal (pres sig i Ht Bo Hw cs kli _ _ K L dh u2)); apply ag0_s_eq; lia ].
  (* a nested payload *)
  all: pose proof (napply_depth_aok _ _ _ _ _ _ Hx1b E) as Hdep.
  all: assert (Hρ3 : Is_true_s (aok (projT1 u3) M ρ3)) by (apply Is_true_s_intro, (pay_payload_ok ρ Kx M _ u3 ρ3 Hx1b Hv' E)).
  all: assert (Hρ3' : Is_true_s (aok (projT1 u3) P (Compose.compose rb ρ3)))
         by (apply Is_true_s_intro, (pay_payload_ok (Compose.compose rb ρ) Kx P _ u3 _ Hx2b Hv'); rewrite Ed in Hc; rewrite Hc; reflexivity).
  all: pose proof (W_HL M s (dext sig i Ht Bo _ _ _ _ df) HL1) as HLf; pose proof (W_HL P s (dext sig i Ht Bo _ _ _ _ dh) HL2) as HLh.
  all: rewrite (ag0_pay sig i Ht Bo Hw cs kli ks HLi _ _ _ _ _ _ _ df v u3 ρ3 HLf Hρ3 Hr1 E).
  all: rewrite (ag0_pay sig i Ht Bo Hw cs kli ks HLi _ _ _ _ _ _ _ dh v u3 (Compose.compose rb ρ3) HLh Hρ3' Hrh) by (rewrite Hc; reflexivity).
  all: assert (HLf' : Is_true_s (Nat.eqb (get _ (cnt t gi) Lm) ((s + vd (dext sig i Ht Bo _ _ _ _ dh)) + M))) by (rewrite <- Dd; exact HLf).
  all: rewrite (ag0_s_eq sig i Ht Bo Hw cs kli ρ3 (projT1 u3) M _ (s + vd (dext sig i Ht Bo _ _ _ _ df)) (s + vd (dext sig i Ht Bo _ _ _ _ dh)) ltac:(rewrite Dd; reflexivity) HLf HLf').
  all: unfold pres; apply (kl_comp _ _ _ _ _ HLi); split.
  1,3: intros g Hg; cbn [sS nsub asub_at]; rewrite nthb_allT by exact (f_mask_lt _ _ Hg); reflexivity.
  all: apply mcomp_intro; intros q Hq Hu.
  all: destruct (Nat.eq_dec q i) as [->|Hqi];
         [ apply pcc_i; [|exact (sh_of_eq sig i Bo df dh Dsh (fun g _ _ => f_equal (get n g) DB))];
           intros K' Lm' L' df' xg' dh' w Dd' Dsh' DB'; apply (IH ρ3); [lia|exact Dd'|exact Dsh'|exact DB']
         | apply pcc_o; [exact Hq|exact Hqi|exact (sh_of_eq sig i Bo df dh Dsh (fun g _ _ => f_equal (get n g) DB))] ].
Qed.


End MComp.

Section MComp2.
Context {n : nat} (sig : list (fam n)) (Hw : Is_true_s (wfs sig 0)) (cs : ctors sig 0) (ks : klts sig sig).
Context (i : nat) (Ht : Is_true_s (nthb (plus_r 0 i) (f_mask (fnth sig i)))) (Bo : vec n).
Local Notation Fi := (fnth sig i).
Local Notation gi := (plus_r 0 i).
Local Notation t := (f_mask Fi).
Context (Hv : kl_vars sig ks cs).
Local Notation kli := (kget sig sig i ks).
Context (HLi : kl_laws sig ks cs Fi kli).

(** Substituting [a] then [b] is substituting their composite. *)
Theorem asub_comp {N M P} (a : adj (pterm sig i Bo) N M) (b : adj (pterm sig i Bo) M P)
    (F : fam n) (k : klt sig F) (HF : kl_laws sig ks cs F k) {K Lm L}
    (x1 : kdesc (f_mask F) (single gi) (upd n gi N Bo) (upd n gi M Bo) K Lm)
    (x2 : kdesc (f_mask F) (single gi) (upd n gi M Bo) (upd n gi P Bo) Lm L)
    (x3 : kdesc (f_mask F) (single gi) (upd n gi N Bo) (upd n gi P Bo) K L) tm :
  k Lm L (asub_at sig i Ht Bo Hw cs kli b F x2) (k K Lm (asub_at sig i Ht Bo Hw cs kli a F x1) tm)
  = k K L (asub_at sig i Ht Bo Hw cs kli (compose b a) F x3) tm.
Proof.
  pose proof (Is_true_s_elim Ht) as Hgm; pose proof (f_mask_lt _ _ Hgm) as Hgn; pose proof (fnth_lt _ _ _ Hgm) as Hil.
  apply (kl_comp _ _ _ _ _ HF); split.
  - intros g _; cbn [sS asub_at]; destruct (nthb g (single gi)); reflexivity.
  - apply mcomp_intro; intros q Hq Hu.
    unfold asub_at; cbn [sf sS sB sM sx].
    destruct (Nat.eq_dec q i) as [->|Hqi].
    + rewrite !mpart_aparts_eq by exact Hil; cbv beta.
      intros Hh K' Lm' L' xh xf xg v.
      pose proof (dsel_spec _ (cnt t gi) _ _ _ _ _ xf (cnt_lt _ _ _ Hgm Hgn)) as Df.
      destruct (dsel _ (cnt t gi) xf) as [Hf|co].
      2: { exfalso; rewrite nthb_restrS, nthb_single, Nat.eqb_refl in Df by assumption; destruct Df; discriminate. }
      rewrite !amorph_ag0; symmetry.
      apply (comp_gen sig Hw cs ks i Ht Bo Hv HLi b (S (nnest (radj_n (adj_raw a))))); [lia| |reflexivity|reflexivity].
      cbn [dext vd dx dS dB dM dsh].
      destruct (kd_eqs _ xh _ Hgm Hgn) as [H1 _]; destruct (kd_eqs _ xf _ Hgm Hgn) as [H2 _]; lia.
    + pose proof (wfs_nth sig 0 q Hw Hq) as Hqm.
      assert (Hgi : plus_r 0 q <> gi) by (intros Eq; apply plus_r_inj in Eq; contradiction).
      intros Hh; exfalso.
      exact (single_off _ _ gi Hqm Hgi Hh).
Qed.

End MComp2.
