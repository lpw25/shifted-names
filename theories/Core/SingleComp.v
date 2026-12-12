(** * Composition of substitutions of a sort, on one-sort substitutions

    Substituting by [a] then by [b] is substituting by their composite
    ([asub_comp]): the family's square, with the sort's variables related
    by [comp_gen], by induction on the nesting of the adjustment: a
    payload of [a] substituted by [b] is the payload with its own
    adjustment composed with [b] (the payload family's square again). *)
From Stdlib Require Import PArith NArith Arith Lia List Bool StrictProp Eqdep_dec.
From ShiftedNames.Core Require Import Trie Label Var Counts Based Skew ATrie Repr Point GApply
  Deep Compose Lookup Adjustment Laws Scoped Indexed Syntax Single SingleLaws SingleSubst SingleSubstLaws.
Import ListNotations.

Lemma mask_from_nil k m p : nthb p (mask_from k m []) = false.
Proof. revert k p; induction m as [|m IH]; intros k [|p]; cbn; try reflexivity; [apply nthb_nil|apply IH]. Qed.

Lemma fnth_lt_gen {n} (l : list (fam n)) p g : nthb p (f_mask (fnth l g)) = true -> g < length l.
Proof.
  revert g; induction l as [|s l IH]; intros g H.
  - cbn [fnth] in H; unfold f_mask, dfam in H; cbn [f_idx] in H; rewrite mask_from_nil in H; discriminate.
  - destruct g as [|g]; cbn; [lia|]. apply IH in H; lia.
Qed.

Lemma fnth_lt {n} (l : list (fam n)) g : nthb g (f_mask (fnth l g)) = true -> g < length l.
Proof. apply fnth_lt_gen. Qed.

Section SComp.
Context {n : nat} (sig : list (fam n)) (gi : nat).
Local Abbreviation Fi := (fnth sig gi).
Local Abbreviation t := (f_mask Fi).
Context (Ht : Is_true_s (nthb gi t)) (Bo : vec n) (cs : ctors sig 0) (ks : klts sig sig) (HA : kl_all sig ks cs)
  (Hv : kl_vars sig ks cs).
Local Abbreviation kl := (kget sig sig gi ks).
Local Abbreviation pterm := (pterm sig gi Bo).
Local Abbreviation dstep := (dstep sig gi Bo).
Local Abbreviation pres := (pres sig gi Ht Bo kl).
Local Abbreviation araw := (araw sig gi Ht Bo cs kl).
Local Abbreviation nsub := (nsub sig gi Ht Bo).
Local Abbreviation vres := (vres sig gi cs).
Local Abbreviation dext := (dext sig gi Bo).
Local Abbreviation ag := (ag0 sig gi Ht Bo cs kl).
Local Abbreviation apres_ext := (apres_ext sig gi Ht Bo cs ks HA).

Lemma gi_lt2 : gi < n.
Proof. exact (f_mask_lt _ _ (Is_true_s_elim Ht)). Qed.

Lemma ag_inner x Kx Mx s L0 HL0 Hx {K L} (d : dstep Kx L0 K L) v H :
  v_label (var_raw v) = None -> v_index (var_raw v) < vd (dext _ _ _ _ d) ->
  ag x Kx Mx s L0 HL0 Hx K L d v = vres K L (var_raw v) H.
Proof. exact (ggapply0_inner _ _ dstep dext _ vres pres x Kx Mx s L0 HL0 Hx d v H). Qed.

Lemma ag_var x Kx Mx s L0 HL0 Hx {K L} (d : dstep Kx L0 K L) v w H :
  outer (vd (dext _ _ _ _ d)) (var_raw v) -> napply x (rdown (vd (dext _ _ _ _ d)) (var_raw v)) = inl w ->
  ag x Kx Mx s L0 HL0 Hx K L d v = vres K L (rup (s + vd (dext _ _ _ _ d)) w) H.
Proof. exact (ggapply0_var _ _ dstep dext _ vres pres apres_ext x Kx Mx s L0 HL0 Hx d v w H). Qed.

Lemma ag_pay x Kx Mx s L0 HL0 Hx {K L} (d : dstep Kx L0 K L) v u ρ HL' Hρ :
  outer (vd (dext _ _ _ _ d)) (var_raw v) -> napply x (rdown (vd (dext _ _ _ _ d)) (var_raw v)) = inr (u, ρ) ->
  ag x Kx Mx s L0 HL0 Hx K L d v = pres Kx L0 K L d u (ag ρ (projT1 u) Mx (s + vd (dext _ _ _ _ d)) (get _ (cnt t gi) L) HL' Hρ).
Proof. exact (ggapply0_pay _ _ dstep dext _ vres pres apres_ext x Kx Mx s L0 HL0 Hx d v u ρ HL' Hρ). Qed.

Lemma ag_s_eq x Kx Mx L0 s s' (E : s = s') HL0 HL0' Hx : ag x Kx Mx s L0 HL0 Hx = ag x Kx Mx s' L0 HL0' Hx.
Proof. subst; reflexivity. Qed.

(** A payload's result depends on the step only through its output scopes. *)
Lemma pres_eqL {Kx L0 Kx' L0' K K' L} (d1 : dstep Kx L0 K L) (d2 : dstep Kx' L0' K' L) u m :
  pres Kx L0 K L d1 u m = pres Kx' L0' K' L d2 u m.
Proof. reflexivity. Qed.

(** The family's function on a variable of another sort [o]: the
    substitution's renaming. *)
Lemma kl_var_o {o g K L} (f : sub sig o g K L) (Ho : Is_true_s (nthb o (f_mask (fnth sig o)))) w :
  kget sig sig o ks g K L f (cg sig cs o K w) = @var_at _ _ o _ _ _ f Ho (cg sig cs o) w.
Proof. exact (Hv o (fnth_lt sig o (Is_true_s_elim Ho)) Ho g K L f w). Qed.

Context {M P : nat} (b : adj pterm M P).
Local Abbreviation rb := (radj_n (adj_raw b)).

(** [b] on a variable of the sort: its morphism. *)
Lemma b_var {Lm L} (xg : kdesc t (actat gi) (upd n gi M Bo) (upd n gi P Bo) Lm L) w :
  kl gi Lm L (rsub (araw b) xg) (cg sig cs gi Lm w) = ag rb M P 0 P top_HL (top_aok b) Lm L (top_step sig gi Ht Bo xg) w.
Proof. rewrite (kl_var_o _ Ht); apply asub_var_gi. Qed.

Lemma comp_gen m : forall ρ, nnest ρ < m -> forall Kx s L01 L02 HL1 HL2 Hx1 Hx2 K Lm L
    (df : dstep Kx L01 K Lm) (xg : kdesc t (actat gi) (upd n gi M Bo) (upd n gi P Bo) Lm L)
    (dh : dstep Kx L02 K L) v,
  vd (dext _ _ _ _ df) = vd (dext _ _ _ _ dh) ->
  kl gi Lm L (rsub (araw b) xg) (ag ρ Kx M s L01 HL1 Hx1 K Lm df v) = ag (Compose.compose rb ρ) Kx P s L02 HL2 Hx2 K L dh v.
Proof.
  induction m as [|m IH]; intros ρ Hn Kx s L01 L02 HL1 HL2 Hx1 Hx2 K Lm L df xg dh v Dd; [lia|].
  pose proof (Is_true_s_elim Ht) as Hgm; pose proof gi_lt2 as Hgn.
  pose proof (Is_true_s_elim Hx1) as Hx1b; pose proof (Is_true_s_elim Hx2) as Hx2b.
  set (dg := top_step sig gi Ht Bo xg).
  (* the depths: [b]'s is [s] past [a]'s *)
  assert (Dg : vd (dext _ _ _ _ dg) = s + vd (dext _ _ _ _ df)).
  { unfold dg; cbn [SingleSubst.dext de top_step vd]. destruct (kd_eqs t xg gi Hgm Hgn) as [E1 _].
    pose proof (vext_L (dext _ _ _ _ df)) as E2; cbn [SingleSubst.dext] in E2.
    apply Is_true_s_elim, Nat.eqb_eq in HL1.
    rewrite (get_gi sig gi Ht Bo) in E1.
    match goal with |- ?d = _ => match type of E1 with _ = ?d' + _ => change d with d'; lia end end. }
  destruct (option_cases (v_label (var_raw v))) as [[y El]|El];
    [|destruct (lt_dec (v_index (var_raw v)) (vd (dext _ _ _ _ df))) as [Hi|Hi]].
  2: { pose proof (W_inner (dext _ _ _ _ df) _ El Hi) as H.
       rewrite (ag_inner _ _ _ _ _ _ _ df v H El Hi); unfold SingleSubst.vres; rewrite b_var.
       assert (Hi' : v_index (var_raw v) < vd (dext _ _ _ _ dg)) by lia.
       pose proof (W_inner (dext _ _ _ _ dg) _ El Hi') as H'.
       rewrite (ag_inner _ _ _ _ _ _ _ dg (mk_var (var_raw v) H) H' El Hi').
       assert (Hi2 : v_index (var_raw v) < vd (dext _ _ _ _ dh)) by lia.
       rewrite (ag_inner _ _ _ _ _ _ _ dh v H' El Hi2); reflexivity. }
  all: assert (Hr1 : outer (vd (dext _ _ _ _ df)) (var_raw v)) by (unfold outer; intros; first [lia|congruence]).
  all: assert (Hrh : outer (vd (dext _ _ _ _ dh)) (var_raw v)) by (rewrite <- Dd; exact Hr1).
  all: pose proof (outer_down_wf (dext _ _ _ _ df) v Hr1) as Hv'.
  all: pose proof (napply_ncompose (adj_raw b) ρ (rdown (vd (dext _ _ _ _ df)) (var_raw v)) (aok_wf _ _ _ Hx1b)) as Hc.
  all: assert (Ed : rdown (vd (dext _ _ _ _ dh)) (var_raw v) = rdown (vd (dext _ _ _ _ df)) (var_raw v)) by (rewrite Dd; reflexivity).
  all: rewrite <- Ed in Hc at 1.
  all: destruct (napply ρ (rdown (vd (dext _ _ _ _ df)) (var_raw v))) as [w'|[u3 ρ3]] eqn:E.
  (* the payload's variable *)
  1,3: assert (H1 : Is_true_s (wf_var (get _ (cnt t gi) Lm) (rup (s + vd (dext _ _ _ _ df)) w')))
         by (apply Is_true_s_intro, (pay_var_wf ρ Kx M s L01 (dext _ _ _ _ df) (rdown (vd (dext _ _ _ _ df)) (var_raw v)) w' Hx1b);
             [apply Nat.eqb_eq, Is_true_s_elim, HL1|exact Hv'|exact E]);
       rewrite (ag_var _ _ _ _ _ _ _ df v w' H1 Hr1 E); unfold SingleSubst.vres; rewrite b_var;
       fold dg;
       assert (Hrg : outer (vd (dext _ _ _ _ dg)) (rup (s + vd (dext _ _ _ _ df)) w')) by (rewrite Dg; apply outer_up);
       assert (Hdn : rdown (vd (dext _ _ _ _ dg)) (rup (s + vd (dext _ _ _ _ df)) w') = w') by (rewrite Dg; apply down_up);
       assert (Hwv : wf_var M w' = true)
         by (pose proof (res_wf Kx M ρ _ Hx1b Hv') as X; rewrite E in X; exact X);
       destruct (napply rb w') as [z|[u2 ρ2]] eqn:E2;
       [ assert (E2' : napply rb (rdown (vd (dext _ _ _ _ dg)) (var_raw (mk_var (rup (s + vd (dext _ _ _ _ df)) w') H1))) = inl z) by (cbn [var_raw]; rewrite Hdn; exact E2);
         assert (H2 : Is_true_s (wf_var (get _ (cnt t gi) L) (rup (0 + vd (dext _ _ _ _ dg)) z)))
           by (apply Is_true_s_intro, (pay_var_wf rb M P 0 P (dext _ _ _ _ dg) w' z (Is_true_s_elim (top_aok b))); [reflexivity|exact Hwv|exact E2]);
         rewrite (ag_var _ _ _ _ _ _ _ dg (mk_var (rup (s + vd (dext _ _ _ _ df)) w') H1) z H2 Hrg E2');
         assert (H3 : Is_true_s (wf_var (get _ (cnt t gi) L) (rup (s + vd (dext _ _ _ _ dh)) z))) by (rewrite <- Dd, <- Dg; exact H2);
         rewrite (ag_var _ _ _ _ _ _ _ dh v z H3 Hrh) by (rewrite Hc; first [reflexivity|exact E2]);
         unfold SingleSubst.vres; f_equal; apply var_eq; cbn [var_raw]; rewrite Dg, Dd; reflexivity
       | assert (E2' : napply rb (rdown (vd (dext _ _ _ _ dg)) (var_raw (mk_var (rup (s + vd (dext _ _ _ _ df)) w') H1))) = inr (u2, ρ2)) by (cbn [var_raw]; rewrite Hdn; exact E2);
         assert (Hρ2 : Is_true_s (aok (projT1 u2) P ρ2)) by (apply Is_true_s_intro, (pay_payload_ok rb M P w' u2 ρ2 (Is_true_s_elim (top_aok b)) Hwv E2));
         pose proof (W_HL P 0 (dext _ _ _ _ dg) top_HL) as HLa; pose proof (W_HL P s (dext _ _ _ _ dh) HL2) as HLb;
         rewrite (ag_pay _ _ _ _ _ _ _ dg (mk_var (rup (s + vd (dext _ _ _ _ df)) w') H1) u2 ρ2 HLa Hρ2 Hrg E2');
         rewrite (ag_pay _ _ _ _ _ _ _ dh v u2 ρ2 HLb Hρ2 Hrh) by (rewrite Hc; first [reflexivity|exact E2]);
         rewrite (pres_eqL dg dh);
         apply (f_equal (pres _ _ K L dh u2)); apply ag_s_eq; lia ].
  (* a nested payload *)
  all: pose proof (napply_depth_aok _ _ _ _ _ _ Hx1b E) as Hdep.
  all: assert (Hρ3 : Is_true_s (aok (projT1 u3) M ρ3)) by (apply Is_true_s_intro, (pay_payload_ok ρ Kx M _ u3 ρ3 Hx1b Hv' E)).
  all: assert (Hρ3' : Is_true_s (aok (projT1 u3) P (Compose.compose rb ρ3)))
         by (apply Is_true_s_intro, (pay_payload_ok (Compose.compose rb ρ) Kx P _ u3 _ Hx2b Hv'); rewrite Ed in Hc; rewrite Hc; reflexivity).
  all: pose proof (W_HL M s (dext _ _ _ _ df) HL1) as HLf; pose proof (W_HL P s (dext _ _ _ _ dh) HL2) as HLh.
  all: rewrite (ag_pay _ _ _ _ _ _ _ df v u3 ρ3 HLf Hρ3 Hr1 E).
  all: rewrite (ag_pay _ _ _ _ _ _ _ dh v u3 (Compose.compose rb ρ3) HLh Hρ3' Hrh) by (rewrite Hc; reflexivity).
  all: assert (HLf' : Is_true_s (Nat.eqb (get _ (cnt t gi) Lm) ((s + vd (dext _ _ _ _ dh)) + M))) by (rewrite <- Dd; exact HLf).
  all: rewrite (ag_s_eq ρ3 (projT1 u3) M _ (s + vd (dext _ _ _ _ df)) (s + vd (dext _ _ _ _ dh)) ltac:(rewrite Dd; reflexivity) HLf HLf').
  all: unfold SingleSubst.pres.
  all: refine (kl_comp sig ks cs HA (kl_all_get sig ks cs HA gi)
                 (sraw (nsub (projT1 u3) (dge df) _)) (araw b) (sraw (nsub (projT1 u3) (dge dh) _)) _ _ _ _ _).
  all: intros o Ho Hb K' Lm' L' xf' xg' xh' w.
  all: destruct (Nat.eq_dec o gi) as [->|Hne].
  (* the sort: the induction hypothesis *)
  1,3: rewrite !at_var_act by (cbn [sraw rS rsub sS SingleSubst.nsub]; rewrite nthm_amodes, Nat.add_0_r, Nat.eqb_refl;
                               apply Nat.ltb_lt in Hgn; rewrite Hgn; reflexivity);
       cbn [sraw rp rsub sp sx SingleSubst.nsub];
       apply (IH ρ3); [lia|];
       cbn [SingleSubst.dext de pay_step vd];
       apply (kd_depth_eq t xf' xh' gi Hgm Hgn); reflexivity.
  (* another sort: shifted, then left alone *)
  all: pose proof (fnth_lt sig o (Is_true_s_elim Hb)) as Hol; pose proof (f_mask_lt _ _ (Is_true_s_elim Hb)) as Hon.
  all: assert (Hs : forall L0 (Hg0 : Is_true_s (geb gi t n 0 Bo L0)) mm,
                isact (nthm o (rS (sraw (nsub (projT1 u3) Hg0 mm)))) = false)
         by (intros; cbn [sraw rS sS SingleSubst.nsub]; rewrite nthm_amodes, Nat.add_0_r; apply Nat.eqb_neq in Hne; rewrite Hne;
             destruct (Nat.ltb o n); reflexivity).
  all: destruct (at_var_ren sig (rsub (sraw (nsub (projT1 u3) (dge df) _)) xf') Hb (cg sig cs o) w (Hs _ _ _)) as (w1 & E1 & R1).
  all: destruct (at_var_ren sig (rsub (sraw (nsub (projT1 u3) (dge dh) _)) xh') Hb (cg sig cs o) w (Hs _ _ _)) as (w2 & E2 & R2).
  all: rewrite E1, E2, (kl_var_o _ Hb).
  all: destruct (asub_var_o sig gi Ht Bo cs ks b xg' Hb (cg sig cs o) w1 Hne) as (w3 & E3 & R3).
  all: rewrite E3; f_equal; apply var_eq; rewrite R3, R1, R2.
  all: cbn [rsub sS sB sM sx sraw rS rB rM SingleSubst.nsub] in *.
  all: rewrite nthm_amodes, Nat.add_0_r; apply Nat.eqb_neq in Hne as Hne'; rewrite Hne'; apply Nat.ltb_lt in Hon as Hon'; rewrite Hon'.
  all: rewrite !get_ext_vec, Ho.
  all: destruct (kd_eqs t xg o Ho Hon) as [E3' E4]; rewrite nthm_actat, Hne' in E4; cbn [mout] in E4.
  all: f_equal; [f_equal; lia|apply (kd_depth_eq _ xf' xh' o (Is_true_s_elim Hb) Hon); reflexivity].
Qed.

(** Substituting [a] then [b] is substituting their composite. *)
Theorem asub_comp {N} (a : adj pterm N M) (F : fam n) (k : klt sig F) (HF : kl_laws sig ks cs F k) {K Lm L}
    (x1 : kdesc (f_mask F) (actat gi) (upd n gi N Bo) (upd n gi M Bo) K Lm)
    (x2 : kdesc (f_mask F) (actat gi) (upd n gi M Bo) (upd n gi P Bo) Lm L)
    (x3 : kdesc (f_mask F) (actat gi) (upd n gi N Bo) (upd n gi P Bo) K L) tm :
  k gi Lm L (rsub (araw b) x2) (k gi K Lm (rsub (araw a) x1) tm) = k gi K L (rsub (araw (compose b a)) x3) tm.
Proof.
  apply (kl_comp sig ks cs HA HF).
  intros o Ho Hb K' Lm' L' xf xg xh v.
  destruct (Nat.eq_dec o gi) as [->|Hne].
  - rewrite !(asub_var_gi sig gi Ht Bo cs ks).
    refine (comp_gen (S (nnest (radj_n (adj_raw a)))) (radj_n (adj_raw a)) ltac:(lia) N 0 M P top_HL top_HL (top_aok a) (top_aok (compose b a))
              K' Lm' L' (top_step sig gi Ht Bo xf) xg (top_step sig gi Ht Bo xh) v _).
    cbn [SingleSubst.dext de top_step vd]; apply (kd_depth_eq _ xf xh gi (Is_true_s_elim Ht) gi_lt2); reflexivity.
  - destruct (asub_var_o sig gi Ht Bo cs ks a xf Hb (cg sig cs o) v Hne) as (w1 & E1 & R1).
    destruct (asub_var_o sig gi Ht Bo cs ks (compose b a) xh Hb (cg sig cs o) v Hne) as (w3 & E3 & R3).
    rewrite E1, E3, (kl_var_o _ Hb).
    destruct (asub_var_o sig gi Ht Bo cs ks b xg Hb (cg sig cs o) w1 Hne) as (w2 & E2 & R2).
    rewrite E2; f_equal; apply var_eq; rewrite R2, R1, R3; reflexivity.
Qed.

End SComp.
