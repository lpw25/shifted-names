(** * Substitution along any step, as one at the root

    A substitution by [a] gone under binders is the substitution at the
    root by [a] lifted past those of its sort, its payloads weakened past
    the others' ([asub_empty]).  Weakening a payload past one binder of
    sort [j] is that sort's substitution by [⟦ \ · as _ ⟧]
    ([wkp_shift1]); past several, those one after another
    ([wkp_comp]). *)

From Stdlib Require Import PArith NArith Arith Lia List Bool StrictProp Eqdep_dec.
From ShiftedNames.Core Require Import Trie Label Var Counts Based Skew ATrie Repr Point GApply GPMap
  Deep Compose Lookup Adjustment Laws Scoped Indexed Syntax
  Single SingleLaws SingleSubst SingleSubstLaws SingleComp SingleWeak SingleCommute SingleNamesLaws.
Import ListNotations.

(** [a] lifted past [d] binders. *)
Fixpoint liftn {T : nat -> Type} (d : nat) {N M} (a : adj T N M) : adj T (d + N) (d + M) :=
  match d with 0 => a | S d => lift (liftn d a) end.

Section Empty.
Context {n : nat} (sig : list (fam n)) (gi : nat).
Local Notation Fi := (fnth sig gi).
Local Notation t := (f_mask Fi).
Context (Ht : Is_true_s (nthb gi t)) (cs : ctors sig 0) (ks : klts sig sig) (HA : kl_all sig ks cs) (Hv : kl_vars sig ks cs).
Local Notation kl := (kget sig sig gi ks).

Section Bo.
Context (Bo : vec n).
Local Notation dstep := (dstep sig gi Bo).
Local Notation dext := (SingleSubst.dext sig gi Bo).
Local Notation pres := (pres sig gi Ht Bo kl).
Local Notation vres := (vres sig gi cs).
Local Notation amorph := (amorph sig gi Ht Bo cs kl).
Local Notation apres_ext := (apres_ext sig gi Ht Bo cs ks HA).

Lemma vK_lift {Kx L0 k l} (e : vext (S Kx) (S L0) k l) : Is_true_s (Nat.eqb k (S (vd e) + Kx)).
Proof. pose proof (vext_K e); apply Is_true_s_intro, Nat.eqb_eq; lia. Qed.

Lemma vL_lift {Kx L0 k l} (e : vext (S Kx) (S L0) k l) : Is_true_s (Nat.eqb l (S (vd e) + L0)).
Proof. pose proof (vext_L e); apply Is_true_s_intro, Nat.eqb_eq; lia. Qed.

(** One binder fewer of the sort, crossed: the same step, one up. *)
Definition dlift {Kx L0 K L} (d : dstep (S Kx) (S L0) K L) : dstep Kx L0 K L :=
  mkd (mkvext (S (vd (de d))) (vK_lift (de d)) (vL_lift (de d))) (dge d).

(** The morphism of [a] is that of [a] lifted [d] times, [d] binders of
    the sort fewer crossed. *)
Lemma amorph_liftn d : forall {N M} (b : adj (pterm sig gi Bo) N M) {K L} (d1 : dstep N M K L) (d2 : dstep (d + N) (d + M) K L) v,
  vd (de d1) = d + vd (de d2) -> amorph b K L d1 v = amorph (liftn d b) K L d2 v.
Proof.
  induction d as [|d IH]; intros N M b K L d1 d2 v E.
  - cbn [liftn]; change (0 + N) with N in d2; change (0 + M) with M in d2; rewrite (dstep_eq sig gi Bo d1 d2 E); reflexivity.
  - cbn [liftn].
    transitivity (amorph (liftn d b) K L (dlift d2) v).
    + apply IH; unfold dlift; cbn [de vd]; match goal with |- _ = _ + S ?x => match type of E with _ = _ + ?y => change x with y end end; lia.
    + exact (gtop_lift2 _ _ dstep dext _ vres pres apres_ext (liftn d b) (dlift d2) d2 eq_refl (fun u m => eq_refl) v).
Qed.

End Bo.

(** Substitution along any step is substitution at the root, [a] lifted
    past the sort's binders crossed and its payloads weakened past the
    others'. *)
Theorem asub_empty (F : fam n) (k : klt sig F) (HF : kl_laws sig ks cs F k) {Bo Bo' : vec n} (Hle : Is_true_s (lebo gi Bo Bo'))
    (d : nat) {N M} (a : adj (pterm sig gi Bo) N M) {K L}
    (x : kdesc (f_mask F) (actat gi) (upd n gi N Bo) (upd n gi M Bo) K L)
    (x' : kdesc (f_mask F) (actat gi) (upd n gi (d + N) Bo') (upd n gi (d + M) Bo') K L) tm :
  k gi K L (rsub (araw sig gi Ht Bo cs kl a) x) tm
  = k gi K L (rsub (araw sig gi Ht Bo' cs kl (liftn d (pmap (wkp sig gi cs ks Bo Bo' Hle) a))) x') tm.
Proof.
  apply (kl_eq sig ks cs HA HF).
  intros o Ho Hb K' Lm y1 y2 v.
  destruct (Nat.eq_dec o gi) as [->|Hne].
  - rewrite (asub_var_gi sig gi Ht Bo cs ks a y1), (asub_var_gi sig gi Ht Bo' cs ks _ y2).
    pose proof (Is_true_s_elim Ht) as Hgm; pose proof (gi_lt2 sig gi Ht) as Hgn.
    set (dm := mkd (de (top_step sig gi Ht Bo y1)) (dge (top_step sig gi Ht Bo' y2)) : dstep sig gi Bo' N M K' Lm).
    transitivity (amorph sig gi Ht Bo' cs kl (pmap (wkp sig gi cs ks Bo Bo' Hle) a) K' Lm dm v).
    + apply (other_gen sig gi Ht cs ks HA Hv Bo Bo' Hle (S (nnest (radj_n (adj_raw a))))); [lia|reflexivity|reflexivity].
    + apply amorph_liftn; cbn [dm de top_step vd].
      destruct (kd_eqs _ y1 gi Hgm Hgn) as [E1 _]; destruct (kd_eqs _ y2 gi Hgm Hgn) as [E2 _].
      cbn [SingleSubst.araw rB] in E1, E2; rewrite (get_gi sig gi Ht) in E1, E2.
      pose proof (eq_trans (eq_sym E1) E2) as Z.
      match goal with |- _ = _ + _ => match type of Z with ?a' + _ = ?b' + _ => change (a' = d + b') end end; lia.
  - destruct (asub_var_o sig gi Ht Bo cs ks a y1 Hb (cg sig cs o) v Hne) as (w1 & E1 & R1).
    destruct (asub_var_o sig gi Ht Bo' cs ks (liftn d (pmap (wkp sig gi cs ks Bo Bo' Hle) a)) y2 Hb (cg sig cs o) v Hne) as (w2 & E2 & R2).
    rewrite E1, E2; f_equal; apply var_eq; rewrite R1, R2; reflexivity.
Qed.

(** Under binders of the sort only: [a] lifted past them. *)
Theorem asub_liftn (F : fam n) (k : klt sig F) (HF : kl_laws sig ks cs F k) {Bo : vec n} (d : nat) {N M}
    (a : adj (pterm sig gi Bo) N M) {K L}
    (x : kdesc (f_mask F) (actat gi) (upd n gi N Bo) (upd n gi M Bo) K L)
    (x' : kdesc (f_mask F) (actat gi) (upd n gi (d + N) Bo) (upd n gi (d + M) Bo) K L) tm :
  k gi K L (rsub (araw sig gi Ht Bo cs kl a) x) tm = k gi K L (rsub (araw sig gi Ht Bo cs kl (liftn d a)) x') tm.
Proof.
  apply (kl_eq sig ks cs HA HF).
  intros o Ho Hb K' Lm y1 y2 v.
  destruct (Nat.eq_dec o gi) as [->|Hne].
  - rewrite (asub_var_gi sig gi Ht Bo cs ks a y1), (asub_var_gi sig gi Ht Bo cs ks _ y2).
    pose proof (Is_true_s_elim Ht) as Hgm; pose proof (gi_lt2 sig gi Ht) as Hgn.
    apply amorph_liftn; cbn [de top_step vd].
    destruct (kd_eqs _ y1 gi Hgm Hgn) as [E1 _]; destruct (kd_eqs _ y2 gi Hgm Hgn) as [E2 _].
    cbn [SingleSubst.araw rB] in E1, E2; rewrite (get_gi sig gi Ht) in E1, E2.
    pose proof (eq_trans (eq_sym E1) E2) as Z.
    match goal with |- _ = _ + _ => match type of Z with ?a' + _ = ?b' + _ => change (a' = d + b') end end; lia.
  - destruct (asub_var_o sig gi Ht Bo cs ks a y1 Hb (cg sig cs o) v Hne) as (w1 & E1 & R1).
    destruct (asub_var_o sig gi Ht Bo cs ks (liftn d a) y2 Hb (cg sig cs o) v Hne) as (w2 & E2 & R2).
    rewrite E1, E2; f_equal; apply var_eq; rewrite R1, R2; reflexivity.
Qed.

(** ** Weakening a payload *)

Lemma lebo_get {Bo Bo' : vec n} (H : Is_true_s (lebo gi Bo Bo')) o : o < n -> o <> gi -> get n o Bo <= get n o Bo'.
Proof.
  intros Ho Hne; pose proof (proj1 (allle_spec _ _ _) (Is_true_s_elim H) o Ho) as E.
  rewrite !get_upd in E; apply Nat.eqb_neq in Hne; rewrite Hne in E; exact E.
Qed.

Lemma wraw_mode Bo Bo' k o : o < n -> isact (nthm o (rS (wraw sig gi cs Bo Bo' k))) = false.
Proof. intros Ho; cbn [wraw rS]; rewrite nthm_allS by exact Ho; reflexivity. Qed.

(** Two weakenings, one after the other, are one. *)
Lemma wkp_comp {Bo Bo' Bo'' : vec n} H1 H2 H3 k (u : pterm sig gi Bo k) :
  wkp sig gi cs ks Bo' Bo'' H2 k (wkp sig gi cs ks Bo Bo' H1 k u) = wkp sig gi cs ks Bo Bo'' H3 k u.
Proof.
  unfold wkp.
  refine (kl_comp sig ks cs HA (kl_all_get sig ks cs HA gi) (wraw sig gi cs Bo Bo' k) (wraw sig gi cs Bo' Bo'' k) (wraw sig gi cs Bo Bo'' k)
            _ _ _ _ u).
  intros o Ho Hb K' Lm L' yf yg yh v.
  pose proof (f_mask_lt _ _ (Is_true_s_elim Hb)) as Hon; pose proof (Is_true_s_elim Hb) as Hbo.
  destruct (at_var_ren sig (rsub (wraw sig gi cs Bo Bo' k) yf) Hb (cg sig cs o) v (wraw_mode _ _ _ _ Hon)) as (w1 & E1 & R1).
  destruct (at_var_ren sig (rsub (wraw sig gi cs Bo Bo'' k) yh) Hb (cg sig cs o) v (wraw_mode _ _ _ _ Hon)) as (w3 & E3 & R3).
  rewrite E1, E3, (kl_var_o sig cs ks Hv _ Hb).
  destruct (at_var_ren sig (rsub (wraw sig gi cs Bo' Bo'' k) yg) Hb (cg sig cs o) w1 (wraw_mode _ _ _ _ Hon)) as (w2 & E2 & R2).
  rewrite E2; f_equal; apply var_eq; rewrite R2, R1, R3.
  cbn [rsub sS sB sM sx wraw rS rB rM] in *; rewrite !nthm_allS by exact Hon.
  cbn [wraw rS rB rM] in yf, yg, yh.
  destruct (kd_eqs _ yf o Hbo Hon) as [F1 F2]; destruct (kd_eqs _ yg o Hbo Hon) as [G1 _]; destruct (kd_eqs _ yh o Hbo Hon) as [K1 _].
  rewrite nthm_allS in F2 by exact Hon; cbn [mout] in F2.
  rewrite !get_upd in F1, F2, G1, K1 |- *.
  destruct (Nat.eqb_spec o gi) as [->|Hne].
  - apply Nat.ltb_lt in Hon as Hon'; rewrite ?Hon', !(get_gi sig gi Ht), !Nat.sub_diag, !shc_0.
    reflexivity.
  - pose proof (lebo_get H1 o Hon Hne); pose proof (lebo_get H2 o Hon Hne).
    apply Nat.eqb_neq in Hne; try rewrite Hne in *.
    rewrite !get_upd, Hne; symmetry; apply shc_two;
      [ pose proof (eq_trans (eq_sym F2) G1) as Z1; pose proof (eq_trans (eq_sym F1) K1) as Z2;
        match type of Z1 with ?a + _ = ?b + _ => match type of Z2 with ?c + _ = ?d + _ =>
          change (b = d); change c with a in Z2 end end; lia
      | pose proof (eq_trans (eq_sym F1) K1) as Z2;
        match type of Z2 with ?c + _ = ?d + _ => change (c = d) end; lia
      | lia ].
Qed.

(** Past one binder of sort [j]: [j]'s substitution by [⟦ \ · as _ ⟧]. *)
Lemma wkp_shift1 {Bo : vec n} (j : nat) (Hj : Is_true_s (nthb j (f_mask (fnth sig j)))) (Hjgi : j <> gi) (Bj : vec n)
    (Hle : Is_true_s (lebo gi Bo (upd n j (S (get n j Bo)) Bo))) k (u : pterm sig gi Bo k)
    (xj : kdesc t (actat j) (upd n j (get n j Bo) Bj) (upd n j (S (get n j Bo)) Bj)
            (restr t n (upd n gi k Bo)) (restr t n (upd n gi k (upd n j (S (get n j Bo)) Bo)))) :
  wkp sig gi cs ks Bo _ Hle k u
  = kl j _ _ (rsub (araw sig j Hj Bj cs (kget sig sig j ks) (⟦ \ · as _ ⟧ : adj (pterm sig j Bj) (get n j Bo) (S (get n j Bo)))) xj) u.
Proof.
  unfold wkp.
  apply (kl_eq sig ks cs HA (kl_all_get sig ks cs HA gi)).
  intros o Ho Hb K' Lm y1 y2 v.
  pose proof (f_mask_lt _ _ (Is_true_s_elim Hb)) as Hon; pose proof (Is_true_s_elim Hb) as Hbo.
  destruct (at_var_ren sig (rsub (wraw sig gi cs Bo _ k) y1) Hb (cg sig cs o) v (wraw_mode _ _ _ _ Hon)) as (w1 & E1 & R1).
  rewrite E1.
  cbn [rsub sS sB sM sx wraw rS rB rM] in R1; rewrite nthm_allS in R1 by exact Hon.
  rewrite !get_upd in R1.
  destruct (Nat.eq_dec o j) as [->|Hoj].
  - rewrite (asub_var_gi sig j Hj Bj cs ks).
    apply Nat.eqb_neq in Hjgi as Hjgi'; apply Nat.ltb_lt in Hon as Hon'; rewrite Hjgi', Nat.eqb_refl, Hon' in R1.
    replace (S (get n j Bo) - get n j Bo) with 1 in R1 by lia.
    assert (Ed : dsc_depth _ (cnt (f_mask (fnth sig j)) j) y1 = vd (SingleSubst.dext sig j Bj _ _ _ _ (top_step sig j Hj Bj y2))).
    { cbn [SingleSubst.dext de top_step vd]; cbn [wraw rB] in y1.
      apply (kd_depth_eq _ y1 y2 j Hbo Hon); cbn [SingleSubst.araw rB]; rewrite !get_upd, Hjgi', Nat.eqb_refl, Hon'; reflexivity. }
    match type of R1 with context [shc 1 ?dd _] => change dd with (dsc_depth _ (cnt (f_mask (fnth sig j)) j) y1) in R1 end.
    rewrite Ed in R1.
    destruct (outer_dec (vd (SingleSubst.dext sig j Bj _ _ _ _ (top_step sig j Hj Bj y2))) (var_raw v)) as [Hout|Hin].
    + set (dd := vd (SingleSubst.dext sig j Bj _ _ _ _ (top_step sig j Hj Bj y2))) in *.
      assert (Edd : dd = vd (SingleSubst.dext sig j Bj _ _ _ _ (top_step sig j Hj Bj y2))) by reflexivity.
      clearbody dd.
      assert (En : napply (radj_n (adj_raw (⟦ \ · as _ ⟧ : adj (pterm sig j Bj) (get n j Bo) (S (get n j Bo))))) (rdown dd (var_raw v))
                   = inl (shift_rvar (mk_rvar None 0) (rdown dd (var_raw v)))).
      { rewrite <- lower_rapply.
        change (adj_raw (⟦ \ · as _ ⟧ : adj (pterm sig j Bj) (get n j Bo) (S (get n j Bo)))) with (rpush_outer None (@ridentity (sigT (pterm sig j Bj)))).
        rewrite rapply_push_outer, rapply_identity; reflexivity. }
      assert (Hw : Is_true_s (wf_var (get _ (cnt (f_mask (fnth sig j)) j) Lm) (rup dd (shift_rvar (mk_rvar None 0) (rdown dd (var_raw v)))))).
      { assert (Er : rup dd (shift_rvar (mk_rvar None 0) (rdown dd (var_raw v))) = var_raw w1).
        { rewrite R1; destruct v as [[[y|] i] Hv0]; unfold rup, rdown, shc, shift_rvar, outer in *; cbn [v_label v_index var_raw label_eqb] in *;
            [reflexivity|]. specialize (Hout eq_refl). destruct (Nat.ltb_spec i dd); [lia|]. cbn. f_equal; lia. }
        rewrite Er; exact (var_ok w1). }
      rewrite Edd in En, Hw, Hout.
      refine (eq_trans _ (eq_sym (gtop_var _ _ (SingleSubst.dstep sig j Bj) (SingleSubst.dext sig j Bj) _ (vres sig j cs) (pres sig j Hj Bj (kget sig sig j ks))
                 (apres_ext sig j Hj Bj cs ks HA) _ (top_step sig j Hj Bj y2) v
                 (shift_rvar (mk_rvar None 0) (rdown (vd (SingleSubst.dext sig j Bj _ _ _ _ (top_step sig j Hj Bj y2))) (var_raw v))) Hw Hout En))).
      rewrite <- Edd in Hout.
      unfold SingleSubst.vres; f_equal; apply var_eq; cbn [var_raw]; rewrite <- Edd, R1.
      destruct v as [[[y|] i] Hv0]; unfold rup, rdown, shc, shift_rvar, outer in *; cbn [v_label v_index var_raw label_eqb] in *;
        [reflexivity|]. specialize (Hout eq_refl). destruct (Nat.ltb_spec i dd); [lia|]. cbn. f_equal; lia.
    + destruct (not_outer _ _ Hin) as [El Hl]; pose proof (W_inner _ _ El Hl) as Hw.
      refine (eq_trans _ (eq_sym (gtop_inner _ _ (SingleSubst.dstep sig j Bj) (SingleSubst.dext sig j Bj) _ (vres sig j cs) (pres sig j Hj Bj (kget sig sig j ks))
                 _ (top_step sig j Hj Bj y2) v Hw El Hl))).
      unfold SingleSubst.vres; f_equal; apply var_eq; cbn [var_raw]; rewrite R1.
      apply (shc_inner _ _ _ _ Hin); lia.
  - destruct (asub_var_o sig j Hj Bj cs ks (⟦ \ · as _ ⟧ : adj (pterm sig j Bj) (get n j Bo) (S (get n j Bo))) y2 Hb (cg sig cs o) v Hoj) as (w2 & E2 & R2).
    rewrite E2; f_equal; apply var_eq; rewrite R2, R1.
    apply Nat.eqb_neq in Hoj; rewrite Hoj.
    destruct (Nat.eqb o gi); destruct (Nat.ltb o n); rewrite Nat.sub_diag, shc_0; reflexivity.
Qed.

End Empty.

Lemma lebo_trans {n} gi (B1 B2 B3 : vec n) : Is_true_s (lebo gi B1 B2) -> Is_true_s (lebo gi B2 B3) -> Is_true_s (lebo gi B1 B3).
Proof.
  intros H1 H2; apply Is_true_s_intro, allle_spec; intros o Ho.
  pose proof (proj1 (allle_spec _ _ _) (Is_true_s_elim H1) o Ho); pose proof (proj1 (allle_spec _ _ _) (Is_true_s_elim H2) o Ho); lia.
Qed.

