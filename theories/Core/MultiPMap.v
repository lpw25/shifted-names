(** * Maps over payloads, on the [Multi] core

    [pmap h a] is the adjustment [a] with every payload term [u] (at every
    depth) replaced by [h u], along a map [h] that keeps scopes. The map is
    structural on the representation: its action is the original's with
    the terms mapped ([napply_nmap]), and it commutes with the operations
    on adjustments. (The generic part of [PMap.v], over [MultiSubst].) *)

From Stdlib Require Import PArith NArith Arith Lia List Bool StrictProp.
From ShiftedNames.Core Require Import Normalise HShow Braun HShowB Trie Label Var Counts Based Skew ATrie Repr Point GApply
  Deep Adjustment Laws Scoped Indexed Syntax GPMap Multi MultiLaws MultiSubst.
Import ListNotations.

(** ** Under a binder of another sort: the payloads weakened *)

(** The root step shifting sort [j] by [c]. *)
Fixpoint wsh (t : list bool) (n j c : nat) {struct n} :
  forall V : vec n, dsc (restrS t n (single j)) (cnt t n) (restr t n V) (restr t n (upd n j (c + get n j V) V))
                        (restr t n V) (restr t n (upd n j (c + get n j V) V)).
Proof.
  destruct n as [|n]; intros V; [exact tt|].
  destruct j as [|j]; cbn [cnt restr restrS upd single hd tl first second get] in *; destruct (hd t).
  - exact (pair (act ext_here) (rhere0 (tl t) n (second V))).
  - exact (rhere0 (tl t) n (second V)).
  - exact (pair (pas ext_here) (wsh (tl t) n j c (second V))).
  - exact (wsh (tl t) n j c (second V)).
Defined.

(** The same, in a payload's scopes: [gi] at [k]. *)
Fixpoint rsh (t : list bool) (n gi j k c : nat) {struct n} :
  forall (Bo : vec n), j <> gi ->
  dsc (restrS t n (single j)) (cnt t n) (restr t n (upd n gi k Bo)) (restr t n (upd n gi k (upd n j (c + get n j Bo) Bo)))
      (restr t n (upd n gi k Bo)) (restr t n (upd n gi k (upd n j (c + get n j Bo) Bo))).
Proof.
  destruct n as [|n]; intros Bo H; [exact tt|].
  destruct gi as [|gi], j as [|j]; [exfalso; exact (H eq_refl)| | |];
    cbn [cnt restr restrS upd single hd tl first second get] in *; destruct (hd t).
  - exact (pair (pas ext_here) (wsh (tl t) n j c (second Bo))).
  - exact (wsh (tl t) n j c (second Bo)).
  - exact (pair (act ext_here) (rhere0 (tl t) n (upd n gi k (second Bo)))).
  - exact (rhere0 (tl t) n (upd n gi k (second Bo))).
  - exact (pair (pas ext_here) (rsh (tl t) n gi j k c (second Bo) (fun E => H (f_equal S E)))).
  - exact (rsh (tl t) n gi j k c (second Bo) (fun E => H (f_equal S E))).
Defined.

Section MOther.
Context {n : nat} (sig : list (fam n)) (Hw : Is_true_s (wfs sig 0)) (cs : ctors sig 0) (ks : klts sig sig).
Context (i : nat) (Ht : Is_true_s (nthb (plus_r 0 i) (f_mask (fnth sig i)))).
Local Notation Fi := (fnth sig i).
Local Notation gi := (plus_r 0 i).
Local Notation t := (f_mask Fi).
Context (jp : nat) (Hj : Is_true_s (nthb (plus_r 0 jp) (f_mask (fnth sig jp))))
  (HneS : Is_true_s (negb (Nat.eqb (plus_r 0 jp) (plus_r 0 i)))).

Lemma Hne : plus_r 0 jp <> plus_r 0 i.
Proof. pose proof (Is_true_s_elim HneS) as H; apply Bool.negb_true_iff, Nat.eqb_neq in H; exact H. Qed.
Local Notation j := (plus_r 0 jp).
Context (c : nat) (Bo : vec n).

(** The other sorts' scopes, past [c] more binders of sort [j]. *)
Definition Bo' : vec n := upd n j (c + get n j Bo) Bo.

Lemma wE k : nthb j (single j) = true -> get n j (upd n gi k Bo') = c + get n j (upd n gi k Bo).
Proof.
  intros _; unfold Bo'; pose proof (f_mask_lt _ _ (Is_true_s_elim Hj)) as Hl.
  pose proof Hne as Hne'; apply Nat.eqb_neq in Hne'; rewrite !get_upd, Hne', Nat.eqb_refl; apply Nat.ltb_lt in Hl; rewrite Hl; reflexivity.
Qed.

(** A payload weakened: sort [j] shifted by [c], by the family's function. *)
Definition wsub (k : nat) : sub sig Fi (restr t n (upd n gi k Bo)) (restr t n (upd n gi k Bo')) :=
  mksub (single j) (upd n gi k Bo) (upd n gi k Bo')
    (aparts sig 0 jp (off_part j) eq_refl
       (shift_part (fnth sig jp) j (cget sig 0 jp cs) c (Is_true_s_elim Hj) (wE k)) cs Hw)
    (rsh t n gi j k c Bo Hne).

Definition wkp (k : nat) (u : pterm sig i Bo k) : pterm sig i Bo' k := kget sig sig i ks _ _ (wsub k) u.

End MOther.

Lemma cnt_lt t n g : nthb g t = true -> g < n -> cnt t g < cnt t n.
Proof.
  revert t g; induction n as [|n IH]; intros t g Hg Hl; [lia|].
  destruct g as [|g]; cbn [cnt nthb] in *; [rewrite Hg; lia|].
  destruct (hd t); specialize (IH (tl t) g Hg ltac:(lia)); lia.
Qed.

Ltac mp_ne Hq Hqi :=
  match goal with |- context [mpart ?l ?o ?q (aparts ?l ?o ?i ?f ?EG ?p ?cs ?hw)] =>
    let E := fresh in destruct (mpart_aparts_ne l o i q _ _ _ _ f EG p cs hw Hq Hqi) as (? & ? & E); rewrite E; clear E end.

Lemma wfs_nth {n} (l : list (fam n)) : forall o q, Is_true_s (wfs l o) -> q < length l -> nthb (plus_r o q) (f_mask (fnth l q)) = true.
Proof.
  induction l as [|s l IH]; intros o q H Hq; [cbn in Hq; lia|].
  destruct q as [|q]; [exact (wf_hd H)|exact (IH (S o) q (wf_tl H) ltac:(cbn in Hq; lia))].
Qed.

Lemma plus_r_inj q q' : plus_r 0 q = plus_r 0 q' -> q = q'.
Proof. rewrite !plus_r_spec; lia. Qed.

(** *** The law *)
Section MOther2.
Context {n : nat} (sig : list (fam n)) (Hw : Is_true_s (wfs sig 0)) (cs : ctors sig 0) (ks : klts sig sig).
Context (i : nat) (Ht : Is_true_s (nthb (plus_r 0 i) (f_mask (fnth sig i)))).
Local Notation Fi := (fnth sig i).
Local Notation gi := (plus_r 0 i).
Local Notation t := (f_mask Fi).
Context (jp : nat) (Hj : Is_true_s (nthb (plus_r 0 jp) (f_mask (fnth sig jp))))
  (HneS : Is_true_s (negb (Nat.eqb (plus_r 0 jp) (plus_r 0 i)))).

Local Notation Hne := (Hne i jp HneS).
Local Notation j := (plus_r 0 jp).
Local Notation tj := (f_mask (fnth sig jp)).
Context (c : nat) (Bo : vec n).
Context (Hv : kl_vars sig ks cs).
Local Notation Bo' := (Bo' jp c Bo).
Local Notation wsub := (wsub sig Hw cs i jp Hj HneS c Bo).

Lemma B12 k g : g <> j -> get n g (upd n gi k Bo') = get n g (upd n gi k Bo).
Proof.
  intros Hg; unfold MultiPMap.Bo'; rewrite !get_upd.
  destruct (Nat.eqb g gi); [reflexivity|].
  apply Nat.eqb_neq in Hg; rewrite Hg; reflexivity.
Qed.

Lemma pc_j k L sh1 sh2 (Hs1 : Is_true_s (shb sig i Bo L k sh1)) (Hs2 : Is_true_s (shb sig i Bo' L k sh2)) m1 m2
    (E : get n j sh1 = c + get n j sh2) :
  partcomp sig (fnth sig jp) j (kget sig sig jp ks) (sf (nsub sig i Ht Bo' Hw cs sh2 k Hs2 m2))
    (mpart sig 0 jp (sf (wsub k))) (mpart sig 0 jp (sf (nsub sig i Ht Bo' Hw cs sh2 k Hs2 m2)))
    (mpart sig 0 jp (sf (nsub sig i Ht Bo Hw cs sh1 k Hs1 m1))).
Proof.
  pose proof (fnth_lt _ _ _ (Is_true_s_elim Hj)) as Hjl.
  pose proof (Is_true_s_elim Hj) as Hjm; pose proof (f_mask_lt _ _ Hjm) as Hjn.
  assert (Hji : jp <> i) by (intros Eji; apply Hne; rewrite Eji; reflexivity).
  unfold MultiPMap.wsub, nsub; cbn [sf sS sB sM sx].
  rewrite mpart_aparts_eq by exact Hjl.
  mp_ne Hjl Hji. mp_ne Hjl Hji.
  intros Hh K' Lm' L' xh xf xg v.
  pose proof (dsel_spec _ (cnt tj j) _ _ _ _ _ xf (cnt_lt _ _ _ Hjm Hjn)) as Df.
  destruct (dsel _ (cnt tj j) xf) as [Hf|co].
  2: { exfalso; rewrite nthb_restrS, nthb_single, Nat.eqb_refl in Df by assumption; destruct Df; discriminate. }
  pose proof (Hv jp Hjl) as HV; unfold kl_var_at in HV.
  cbv beta delta [shift_part]; rewrite HV; clear HV; cbn [sf sS sB sM sx].
  mp_ne Hjl Hji; cbv beta; unfold at_var_gen; cbn [sx sS sB sM sf].
  pose proof (dsel_spec _ (cnt tj j) _ _ _ _ _ xg (cnt_lt _ _ _ Hjm Hjn)) as Dg.
  destruct (dsel _ (cnt tj j) xg) as [Hg|co].
  2: { exfalso; rewrite nthb_restrS, nthb_allT in Dg by assumption; destruct Dg; discriminate. }
  cbv beta delta [shift_part]. f_equal; apply var_eq; cbn [var_raw].
  destruct (kd_eqs tj xh j Hjm Hjn) as [H1 _].
  destruct (kd_eqs tj xf j Hjm Hjn) as [H2 H3].
  destruct (kd_eqs tj xg j Hjm Hjn) as [H4 _].
  rewrite nthb_single, Nat.eqb_refl in H3.
  assert (Ed1 : dsc_depth _ (cnt tj j) xh = dsc_depth _ (cnt tj j) xf) by lia.
  assert (Ed2 : dsc_depth _ (cnt tj j) xg = dsc_depth _ (cnt tj j) xf) by lia.
  rewrite Ed1, Ed2, shc_shc, E, Nat.add_comm; reflexivity.
Qed.
Lemma pc_o k L sh1 sh2 (Hs1 : Is_true_s (shb sig i Bo L k sh1)) (Hs2 : Is_true_s (shb sig i Bo' L k sh2)) m1 m2
    q (Hq : q < length sig) (Hqi : q <> i) (Hqj : q <> jp) (E : get n (plus_r 0 q) sh1 = get n (plus_r 0 q) sh2) :
  partcomp sig (fnth sig q) (plus_r 0 q) (kget sig sig q ks) (sf (nsub sig i Ht Bo' Hw cs sh2 k Hs2 m2))
    (mpart sig 0 q (sf (wsub k))) (mpart sig 0 q (sf (nsub sig i Ht Bo' Hw cs sh2 k Hs2 m2)))
    (mpart sig 0 q (sf (nsub sig i Ht Bo Hw cs sh1 k Hs1 m1))).
Proof.
  pose proof (wfs_nth sig 0 q Hw Hq) as Hqm; pose proof (f_mask_lt _ _ Hqm) as Hqn.
  assert (Hgj : plus_r 0 q <> j) by (intros Eq; apply plus_r_inj in Eq; contradiction).
  unfold MultiPMap.wsub, nsub; cbn [sf sS sB sM sx].
  mp_ne Hq Hqj. mp_ne Hq Hqi. mp_ne Hq Hqi. cbv beta.
  intros Hh K' Lm' L' xh xf xg v.
  pose proof (dsel_spec _ (cnt (f_mask (fnth sig q)) (plus_r 0 q)) _ _ _ _ _ xf (cnt_lt _ _ _ Hqm Hqn)) as Df.
  apply Nat.eqb_neq in Hgj as Hgj'.
  destruct (dsel _ _ xf) as [Hf|co]; [rewrite nthb_restrS, nthb_single, Hgj' in Df by assumption; discriminate Df|].
  intros Hg'; cbv beta delta [shift_part]; f_equal; apply var_eq; cbn [var_raw].
  rewrite (proj2 Df v), E.
  destruct (kd_eqs _ xh _ Hqm Hqn) as [H1 _].
  destruct (kd_eqs _ xf _ Hqm Hqn) as [H2 H3].
  destruct (kd_eqs _ xg _ Hqm Hqn) as [H4 _].
  rewrite nthb_single, Hgj' in H3; rewrite (B12 k _ Hgj) in H4.
  assert (Ed : dsc_depth _ (cnt (f_mask (fnth sig q)) (plus_r 0 q)) xh = dsc_depth _ (cnt (f_mask (fnth sig q)) (plus_r 0 q)) xg) by lia.
  rewrite Ed; reflexivity.
Qed.

Definition cj : nat := if nthb j t then c else 0.

(** The shifts of two steps, those of the first past the second's by [c] in [j]. *)
Definition Rsh (sh1 sh2 : vec n) : Prop := forall g, g < n -> get n g sh1 = (if Nat.eqb g j then cj else 0) + get n g sh2.

Lemma pc_i k L sh1 sh2 (Hs1 : Is_true_s (shb sig i Bo L k sh1)) (Hs2 : Is_true_s (shb sig i Bo' L k sh2)) m1 m2
    (HR : Rsh sh1 sh2)
    (Hm : forall K1 K2 L' (d1 : dstep sig i Bo k (get _ (cnt t gi) L) K1 L') (d2 : dstep sig i Bo' k (get _ (cnt t gi) L) K2 L') v1 v2,
          var_raw v1 = var_raw v2 -> vd (dext sig i Ht Bo _ _ _ _ d1) = vd (dext sig i Ht Bo' _ _ _ _ d2) ->
          Rsh (sh_of sig i Bo d1) (sh_of sig i Bo' d2) -> m1 K1 L' d1 v1 = m2 K2 L' d2 v2) :
  partcomp sig Fi gi (kget sig sig i ks) (sf (nsub sig i Ht Bo' Hw cs sh2 k Hs2 m2))
    (mpart sig 0 i (sf (wsub k))) (mpart sig 0 i (sf (nsub sig i Ht Bo' Hw cs sh2 k Hs2 m2)))
    (mpart sig 0 i (sf (nsub sig i Ht Bo Hw cs sh1 k Hs1 m1))).
Proof.
  pose proof (Is_true_s_elim Ht) as Hgm; pose proof (f_mask_lt _ _ Hgm) as Hgn.
  pose proof (fnth_lt _ _ _ Hgm) as Hil.
  assert (Hij : i <> jp) by (intros Eji; apply Hne; rewrite Eji; reflexivity).
  unfold MultiPMap.wsub, nsub; cbn [sf sS sB sM sx].
  mp_ne Hil Hij. rewrite !mpart_aparts_eq by exact Hil. cbv beta.
  intros Hh K' Lm' L' xh xf xg v.
  pose proof (dsel_spec _ (cnt t gi) _ _ _ _ _ xf (cnt_lt _ _ _ Hgm Hgn)) as Df.
  assert (Hgj : gi <> j) by (intros Eq; exact (Hne (eq_sym Eq))).
  apply Nat.eqb_neq in Hgj as Hgj'.
  destruct (dsel _ _ xf) as [Hf|co]; [rewrite nthb_restrS, nthb_single, Hgj' in Df by assumption; discriminate Df|].
  intros Hg'; apply Hm.
  - exact (eq_sym (proj2 Df v)).
  - cbn [dext vd dx dS dB dM dsh].
    destruct (kd_eqs _ xh _ Hgm Hgn) as [H1 _].
    destruct (kd_eqs _ xf _ Hgm Hgn) as [H2 H3].
    destruct (kd_eqs _ xg _ Hgm Hgn) as [H4 _].
    rewrite nthb_single, Hgj' in H3; rewrite !get_upd, Nat.eqb_refl in H1, H2, H3, H4; lia.
  - intros g Hg; unfold sh_of; rewrite !get_tabulate by exact Hg; cbn [dx dsh dS dB dM].
    destruct (Nat.eqb g gi) eqn:Eg.
    + apply Nat.eqb_eq in Eg; subst g; rewrite Hgj'; reflexivity.
    + destruct (nthb g t) eqn:Et.
      * destruct (kd_eqs _ xh _ Et Hg) as [H1 _].
        destruct (kd_eqs _ xf _ Et Hg) as [H2 H3].
        destruct (kd_eqs _ xg _ Et Hg) as [H4 _].
        rewrite nthb_single in H3; rewrite (HR g Hg).
        destruct (Nat.eqb g j) eqn:Ej.
        -- apply Nat.eqb_eq in Ej; subst g; lia.
        -- apply Nat.eqb_neq in Ej; rewrite (B12 k _ Ej) in H4; lia.
      * destruct (Nat.eqb g j) eqn:Ej; [|reflexivity].
        apply Nat.eqb_eq in Ej; subst g; unfold cj; rewrite Et; reflexivity.
Qed.

Context (HLi : kl_laws sig ks cs Fi (kget sig sig i ks)).
Local Notation kli := (kget sig sig i ks).
Local Notation ag Bx := (ag0 sig i Ht Bx Hw cs kli).
Local Notation wk := (wkp sig Hw cs ks i jp Hj HneS c Bo).


Lemma other_gen m : forall ρ, nnest ρ < m -> forall Kx Mx s L0 HL0 Hx Hx' K1 K2 L
    (d1 : dstep sig i Bo Kx L0 K1 L) (d2 : dstep sig i Bo' Kx L0 K2 L) v1 v2,
  var_raw v1 = var_raw v2 -> vd (dext sig i Ht Bo _ _ _ _ d1) = vd (dext sig i Ht Bo' _ _ _ _ d2) ->
  Rsh (sh_of sig i Bo d1) (sh_of sig i Bo' d2) ->
  ag Bo ρ Kx Mx s L0 HL0 Hx K1 L d1 v1 = ag Bo' (nmap (pmapf wk) ρ) Kx Mx s L0 HL0 Hx' K2 L d2 v2.
Proof.
  induction m as [|m IH]; intros ρ Hn Kx Mx s L0 HL0 Hx Hx' K1 K2 L d1 d2 v1 v2 Er Dd HR; [lia|].
  pose proof (Is_true_s_elim Hx) as Hx0.
  destruct (option_cases (v_label (var_raw v1))) as [[y El]|El];
    [|destruct (lt_dec (v_index (var_raw v1)) (vd (dext sig i Ht Bo _ _ _ _ d1))) as [Hi|Hi]].
  2: { pose proof (W_inner (dext sig i Ht Bo _ _ _ _ d1) _ El Hi) as H.
       assert (H' : Is_true_s (wf_var (get _ (cnt t gi) L) (var_raw v2))) by (rewrite <- Er; exact H).
       rewrite (ag0_inner sig i Ht Bo Hw cs kli _ _ _ _ _ _ _ d1 v1 H El Hi).
       assert (El2 : v_label (var_raw v2) = None) by (rewrite <- Er; exact El).
       assert (Hi2 : v_index (var_raw v2) < vd (dext sig i Ht Bo' _ _ _ _ d2)) by (rewrite <- Er, <- Dd; exact Hi).
       rewrite (ag0_inner sig i Ht Bo' Hw cs kli _ _ _ _ _ _ _ d2 v2 H' El2 Hi2).
       unfold vres; f_equal; apply var_eq; exact Er. }
  all: assert (Hr1 : outer (vd (dext sig i Ht Bo _ _ _ _ d1)) (var_raw v1)) by (unfold outer; intros; first [lia|congruence]).
  all: assert (Hr2 : outer (vd (dext sig i Ht Bo' _ _ _ _ d2)) (var_raw v2)) by (rewrite <- Er, <- Dd; exact Hr1).
  all: assert (Ed : rdown (vd (dext sig i Ht Bo' _ _ _ _ d2)) (var_raw v2) = rdown (vd (dext sig i Ht Bo _ _ _ _ d1)) (var_raw v1)) by (rewrite Er, Dd; reflexivity).
  all: pose proof (outer_down_wf (dext sig i Ht Bo _ _ _ _ d1) v1 Hr1) as Hv'.
  all: pose proof (napply_nmap (pmapf wk) ρ (rdown (vd (dext sig i Ht Bo' _ _ _ _ d2)) (var_raw v2))) as En; rewrite Ed in En.
  all: destruct (napply ρ (rdown (vd (dext sig i Ht Bo _ _ _ _ d1)) (var_raw v1))) as [w|[u ρ']] eqn:E; cbn [resmap] in En; rewrite <- Ed in En.
  1,3: assert (H : Is_true_s (wf_var (get _ (cnt t gi) L) (rup (s + vd (dext sig i Ht Bo _ _ _ _ d1)) w)))
         by (apply Is_true_s_intro, (pay_var_wf ρ Kx Mx s L0 (dext sig i Ht Bo _ _ _ _ d1) (rdown (vd (dext sig i Ht Bo _ _ _ _ d1)) (var_raw v1)) w Hx0);
             [apply Nat.eqb_eq, Is_true_s_elim, HL0|exact Hv'|exact E]);
       assert (H' : Is_true_s (wf_var (get _ (cnt t gi) L) (rup (s + vd (dext sig i Ht Bo' _ _ _ _ d2)) w))) by (rewrite <- Dd; exact H);
       rewrite (ag0_var sig i Ht Bo Hw cs kli ks HLi _ _ _ _ _ _ _ d1 v1 w H Hr1 E);
       rewrite (ag0_var sig i Ht Bo' Hw cs kli ks HLi _ _ _ _ _ _ _ d2 v2 w H' Hr2 En);
       unfold vres; f_equal; apply var_eq; cbn [var_raw]; rewrite Dd; reflexivity.
  all: assert (Hρ : Is_true_s (aok (projT1 u) Mx ρ')) by (apply Is_true_s_intro, (pay_payload_ok ρ Kx Mx _ u ρ' Hx0 Hv' E)).
  all: assert (Hρ'' : Is_true_s (aok (projT1 u) Mx (nmap (pmapf wk) ρ')))
         by (apply Is_true_s_intro; rewrite aok_nmap; exact (Is_true_s_elim Hρ)).
  all: pose proof (W_HL Mx s (dext sig i Ht Bo' _ _ _ _ d2) HL0) as HL2.
  all: assert (HL1 : Is_true_s (Nat.eqb (get _ (cnt t gi) L) ((s + vd (dext sig i Ht Bo _ _ _ _ d1)) + Mx))) by (rewrite Dd; exact HL2).
  all: rewrite (ag0_pay sig i Ht Bo Hw cs kli ks HLi _ _ _ _ _ _ _ d1 v1 u ρ' HL1 Hρ Hr1 E).
  all: rewrite (ag0_pay sig i Ht Bo' Hw cs kli ks HLi _ _ _ _ _ _ _ d2 v2 (pmapf wk u) (nmap (pmapf wk) ρ') HL2 Hρ'' Hr2 En).
  all: assert (Es : ag Bo ρ' (projT1 u) Mx (s + vd (dext sig i Ht Bo _ _ _ _ d1)) (get _ (cnt t gi) L) HL1 Hρ
                    = ag Bo ρ' (projT1 u) Mx (s + vd (dext sig i Ht Bo' _ _ _ _ d2)) (get _ (cnt t gi) L) HL2 Hρ)
         by (generalize HL1; rewrite Dd; intros; reflexivity).
  all: rewrite Es; clear Es.
  all: pose proof (napply_depth_aok _ _ _ _ _ _ Hx0 E) as Hdep.
  all: unfold pres; cbn [projT1 projT2 pmapf]; symmetry; unfold wkp; apply (kl_comp _ _ _ _ _ HLi); split.
  1,3: intros g Hg; cbn [sS nsub MultiPMap.wsub]; rewrite nthb_allT by exact (f_mask_lt _ _ Hg); rewrite Bool.orb_true_r; reflexivity.
  all: apply mcomp_intro; intros q Hq Hu.
  all: destruct (Nat.eq_dec q i) as [->|Hqi];
         [ apply pc_i; [exact HR|];
           intros K1' K2' L' d1' d2' w1 w2 Ew Edw HRw; apply (IH ρ'); [lia|exact Ew|exact Edw|exact HRw]
         | destruct (Nat.eq_dec q jp) as [->|Hqj] ].
  1,3: apply pc_j; pose proof (f_mask_lt _ _ Hu) as Hjn; rewrite (HR _ Hjn), Nat.eqb_refl; unfold cj; rewrite Hu; reflexivity.
  all: apply pc_o; [exact Hq|exact Hqi|exact Hqj|].
  all: pose proof (f_mask_lt _ _ Hu) as Hgn; rewrite (HR _ Hgn).
  all: assert (Hgj : plus_r 0 q <> j) by (intros Eq; apply plus_r_inj in Eq; contradiction).
  all: apply Nat.eqb_neq in Hgj; rewrite Hgj; reflexivity.
Qed.

(** Under a binder of another sort: the payloads weakened. *)
Theorem asub_other {N M} (a : adj (pterm sig i Bo) N M) (F : fam n) (k : klt sig F) (HF : kl_laws sig ks cs F k) {K L}
    (x1 : kdesc (f_mask F) (single gi) (upd n gi N Bo) (upd n gi M Bo) K L)
    (x2 : kdesc (f_mask F) (single gi) (upd n gi N Bo') (upd n gi M Bo') K L) tm :
  k K L (asub_at sig i Ht Bo Hw cs kli a F x1) tm = k K L (asub_at sig i Ht Bo' Hw cs kli (pmap wk a) F x2) tm.
Proof.
  apply (kl_ext _ _ _ _ _ HF); split; [reflexivity|]; cbn [asub_at sf].
  apply mext_aparts; [intros; apply off_ext|].
  intros _ H1 H2 K' L' y1 y2 v; rewrite !amorph_ag0.
  pose proof (Is_true_s_elim Ht) as Hgm; pose proof (f_mask_lt _ _ Hgm) as Hgn.
  apply (other_gen (S (nnest (radj_n (adj_raw a))))); [lia|reflexivity| |].
  - cbn [dext vd dx dS dB dM dsh].
    pose proof (step_K sig i Ht Bo y1 _ Hgm) as E1; pose proof (step_K sig i Ht Bo' y2 _ Hgm) as E2.
    rewrite Nat.eqb_refl in E1, E2; lia.
  - intros g Hg; unfold sh_of, zeros; rewrite !get_tabulate by exact Hg; cbn [dx dsh dS dB dM].
    rewrite !get_tabulate by exact Hg.
    assert (Hgj : gi <> j) by (intros Eq; exact (Hne (eq_sym Eq))).
    destruct (Nat.eqb g gi) eqn:Eg.
    + apply Nat.eqb_eq in Eg; subst g; apply Nat.eqb_neq in Hgj; rewrite Hgj; reflexivity.
    + destruct (nthb g t) eqn:Et.
      * pose proof (step_K sig i Ht Bo y1 _ Et) as E1; pose proof (step_K sig i Ht Bo' y2 _ Et) as E2.
        rewrite Eg in E1, E2; unfold MultiPMap.Bo' in E2 |- *; rewrite get_upd in E2.
        destruct (Nat.eqb g j) eqn:Ej.
        -- apply Nat.eqb_eq in Ej; subst g; unfold cj; rewrite Et.
           assert (Hl : Nat.ltb (plus_r 0 jp) n = true) by (apply Nat.ltb_lt; exact Hg); rewrite Hl in E2; lia.
        -- lia.
      * destruct (Nat.eqb g j) eqn:Ej; [|reflexivity].
        apply Nat.eqb_eq in Ej; subst g; unfold cj; rewrite Et; reflexivity.
Qed.

End MOther2.

(** *** Several sorts: under a binder of an inactive sort, every entry's payloads weakened *)
Section MOther3.
Context {n : nat} (sig : list (fam n)) (Hw : Is_true_s (wfs sig 0)) (cs : ctors sig 0) (ks : klts sig sig).
Context (S0 : list bool) (Hv : kl_vars sig ks cs)
  (HLs : forall q, q < length sig -> kl_laws sig ks cs (fnth sig q) (kget sig sig q ks)).
Context (jp : nat) (Hj : Is_true_s (nthb (plus_r 0 jp) (f_mask (fnth sig jp)))) (Hjoff : nthb (plus_r 0 jp) S0 = false) (c : nat).
Local Notation j := (plus_r 0 jp).

Lemma neS q b (Eb : nthb (plus_r 0 q) S0 = b) (Ebt : b = true) : Is_true_s (negb (Nat.eqb j (plus_r 0 q))).
Proof.
  rewrite Ebt in Eb; apply Is_true_s_intro, Bool.negb_true_iff, Nat.eqb_neq; intros E.
  rewrite <- E, Hjoff in Eb; discriminate.
Qed.

(** The shifts of steps from the payloads' scopes and from them past [c] more of [j]. *)
Lemma sh_rel q Bo {Kx L0 K1 K2 L} (d1 : dstep sig q Bo Kx L0 K1 L) (d2 : dstep sig q (Bo' jp c Bo) Kx L0 K2 L)
    g (Hg : g < n) (Eg : g <> plus_r 0 q) (Et : nthb g (f_mask (fnth sig q)) = true) :
  get n g (sh_of sig q Bo d1) = (if Nat.eqb g j then c else 0) + get n g (sh_of sig q (Bo' jp c Bo) d2).
Proof.
  pose proof (sh_of_L sig q Bo d1 g Hg Eg Et) as S1; pose proof (sh_of_L sig q (Bo' jp c Bo) d2 g Hg Eg Et) as S2.
  rewrite S1 in S2; unfold MultiPMap.Bo' in S2 |- *; rewrite get_upd in S2.
  destruct (Nat.eqb g j) eqn:Ej; cbv beta iota in S2 |- *; [|lia].
  apply Nat.eqb_eq in Ej; subst g; apply Nat.ltb_lt in Hg; rewrite Hg in S2; lia.
Qed.

(** An entry's payloads weakened past [c] binders of sort [j]. *)
Definition wkentb (q : nat) (b : bool) (Eb : nthb (plus_r 0 q) S0 = b) :
    ent b (fnth sig q) (plus_r 0 q) -> ent b (fnth sig q) (plus_r 0 q) :=
  match b as b0 return nthb (plus_r 0 q) S0 = b0 -> ent b0 (fnth sig q) (plus_r 0 q) -> ent b0 (fnth sig q) (plus_r 0 q) with
  | true => fun Eb e =>
      {| sd_Bo := Bo' jp c (sd_Bo _ _ e); sd_N := sd_N _ _ e; sd_M := sd_M _ _ e;
         sd_a := pmap (wkp sig Hw cs ks q jp Hj (neS q true Eb eq_refl) c (sd_Bo _ _ e)) (sd_a _ _ e) |}
  | false => fun _ e => e
  end Eb.

Definition wdata (d : mdata S0 sig 0) : mdata S0 sig 0 :=
  mfrom S0 sig 0 (fun q => wkentb q (nthb (plus_r 0 q) S0) eq_refl (mdget S0 sig 0 q d)).

Lemma ecast_wkentb q b Eb (E : true = b) e (Hn : Is_true_s (negb (Nat.eqb j (plus_r 0 q)))) :
  ecast E (wkentb q b Eb e)
  = {| sd_Bo := Bo' jp c (sd_Bo _ _ (ecast E e)); sd_N := sd_N _ _ (ecast E e); sd_M := sd_M _ _ (ecast E e);
       sd_a := pmap (wkp sig Hw cs ks q jp Hj Hn c (sd_Bo _ _ (ecast E e))) (sd_a _ _ (ecast E e)) |}.
Proof. destruct E; reflexivity. Qed.

Theorem msub_other V W d Hok Hok' (F : fam n) (k : klt sig F) (HF : kl_laws sig ks cs F k) {K L}
    (x1 : kdesc (f_mask F) S0 V W K L)
    (x2 : kdesc (f_mask F) S0 (upd n j (c + get n j V) V) (upd n j (c + get n j W) W) K L) t :
  k K L (msub_at sig Hw cs ks S0 V W d Hok F x1) t = k K L (msub_at sig Hw cs ks S0 _ _ (wdata d) Hok' F x2) t.
Proof.
  apply (kl_ext _ _ _ _ _ HF); split; [reflexivity|]; cbn [msub_at sf sS sB sM sx].
  apply mext_intro; intros q Hq _; rewrite !mpart_mbuild by exact Hq.
  intros H1 H2 K' L' y1 y2 v.
  destruct (nthb (plus_r 0 q) S0) eqn:Eb.
  2: { exfalso; exact (pof_off sig Hw S0 q Eb H1). }
  assert (Ebt : true = nthb (plus_r 0 q) S0) by (symmetry; exact Eb).
  rewrite (pof_act sig Hw cs ks S0 q _ _ _ _ H1 K' L' y1 v Ebt), (pof_act sig Hw cs ks S0 q _ _ _ _ H2 K' L' y2 v Ebt).
  repeat match goal with |- context [okb_cast ?a ?b ?c ?d ?e ?f ?g ?h ?i] =>
    let Hc := fresh "Hc" in generalize (okb_cast a b c d e f g h i); intros Hc end.
  pose proof (neS q _ Eb eq_refl) as Hn.
  revert Hc Hc0; unfold wdata; rewrite mdget_mfrom by exact Hq.
  rewrite (ecast_wkentb q _ eq_refl Ebt _ Hn); intros Hc Hc0.
  set (e := ecast Ebt (mdget S0 sig 0 q d)) in *.
  pose proof (Is_true_s_elim (Is_true_s_andl _ _ Hc)) as Hgm; pose proof (f_mask_lt _ _ Hgm) as Hgn.
  assert (Hqj : plus_r 0 q <> j) by (pose proof (Is_true_s_elim Hn) as X; apply Bool.negb_true_iff, Nat.eqb_neq in X; congruence).
  rewrite !amorph_ag0.
  apply (other_gen sig Hw cs ks q (Is_true_s_andl _ _ Hc) jp Hj Hn c (sd_Bo _ _ e) Hv (HLs q Hq) (S (nnest (radj_n (adj_raw (sd_a _ _ e))))));
    [apply Nat.lt_succ_diag_r|reflexivity| |].
  - cbn [dext vd dx dS dB dM dsh].
    destruct (kd_eqs _ y1 _ Hgm Hgn) as [E1 _]; destruct (kd_eqs _ y2 _ Hgm Hgn) as [E2 _].
    apply Nat.eqb_neq in Hqj; rewrite get_upd, Hqj in E2; lia.
  - intros g Hg; unfold Rsh, cj.
    destruct (Nat.eqb g (plus_r 0 q)) eqn:Eg.
    + apply Nat.eqb_eq in Eg; subst g; unfold sh_of; rewrite !get_tabulate by exact Hg; rewrite Nat.eqb_refl.
      apply Nat.eqb_neq in Hqj; rewrite Hqj; reflexivity.
    + apply Nat.eqb_neq in Eg.
      destruct (nthb g (f_mask (fnth sig q))) eqn:Et.
      * etransitivity; [eapply (sh_rel q _ _ _ g Hg Eg Et)|].
        destruct (Nat.eqb g j) eqn:Ej; [|reflexivity].
        apply Nat.eqb_eq in Ej; subst g; rewrite Et; reflexivity.
      * unfold sh_of; rewrite !get_tabulate by exact Hg.
        apply Nat.eqb_neq in Eg; rewrite Eg, Et.
        destruct (Nat.eqb g j) eqn:Ej; [|reflexivity].
        apply Nat.eqb_eq in Ej; subst g; rewrite Et; reflexivity.
Qed.
End MOther3.
