(** * Under binders of other sorts: the payloads weakened

    A substitution of sort [gi] whose payloads are at scopes [Bo], taken
    under binders of other sorts, is the substitution whose payloads are
    weakened to scopes [Bo'] past them ([asub_other]).  Weakening a
    payload is one pass of its family's function, every sort shifted
    ([wkp]). *)
From Stdlib Require Import PArith NArith Arith Lia List Bool StrictProp Eqdep_dec.
From ShiftedNames.Core Require Import Trie Label Var Counts Based Skew ATrie Repr Point GApply GPMap
  Deep Compose Lookup Adjustment Laws Scoped Indexed Syntax Single SingleLaws SingleSubst SingleSubstLaws SingleComp.
Import ListNotations.

Lemma shc_0 dd w : shc 0 dd w = w.
Proof. destruct w as [[x|] j]; unfold shc; cbn [v_label v_index]; [reflexivity|]; destruct (Nat.ltb j dd); reflexivity. Qed.

(** Two shifts at the same cut are one. *)
Lemma shc_shc k1 k2 dd w : shc k1 dd (shc k2 dd w) = shc (k1 + k2) dd w.
Proof.
  destruct w as [[x|] j]; unfold shc; cbn [v_label v_index]; [reflexivity|].
  destruct (Nat.ltb_spec j dd); cbn [v_label v_index].
  - apply Nat.ltb_lt in H; rewrite H; reflexivity.
  - destruct (Nat.ltb_spec (k2 + j) dd); [lia|]; f_equal; lia.
Qed.

(** ** Every sort shifted *)
Fixpoint allS (m : nat) : list mode := match m with 0 => [] | S m => Shf :: allS m end.

Lemma nthm_allS m o : o < m -> nthm o (allS m) = Shf.
Proof. revert o; induction m as [|m IH]; intros [|o] H; cbn; try lia; [reflexivity|apply IH; lia]. Qed.

(** Each of [M]'s scopes past [B]'s. *)
Fixpoint allle (m : nat) : vec m -> vec m -> bool :=
  match m with 0 => fun _ _ => true | S m => fun B M => (Nat.leb (first B) (first M) && allle m (second B) (second M))%bool end.

Lemma allle_spec m : forall B M, allle m B M = true <-> forall o, o < m -> get m o B <= get m o M.
Proof.
  induction m as [|m IH]; intros B M; [split; [intros _ o H; lia|reflexivity]|].
  cbn [allle]; rewrite Bool.andb_true_iff, IH, Nat.leb_le; split.
  - intros [H1 H2] [|o] Ho; cbn [get]; [exact H1|apply H2; lia].
  - intros H; split; [exact (H 0 ltac:(lia))|intros o Ho; exact (H (S o) ltac:(lia))].
Qed.

Lemma restrM_allS t m : forall i, isact (nthm i (restrM t m (allS m))) = false.
Proof.
  revert t; induction m as [|m IH]; intros t i; cbn [restrM allS]; [rewrite nthm_nil; reflexivity|].
  destruct (hd t); [destruct i as [|i]; [reflexivity|apply IH]|apply IH].
Qed.

(** At the root, every sort shifted from [B] to [M]. *)
Fixpoint rshf (t : list bool) (m : nat) {struct m} :
  forall (B M : vec m), Is_true_s (allle m B M) ->
  dsc (restrM t m (allS m)) (cnt t m) (restr t m B) (restr t m M) (restr t m B) (restr t m M).
Proof.
  destruct m as [|m]; intros B M H; [exact tt|].
  cbn [cnt restr restrM allS allle hd hdm tlm first second] in *; destruct (hd t).
  - exact (pair (shf ext_here (Is_true_s_andl _ _ H)) (rshf (tl t) m (second B) (second M) (Is_true_s_andr _ _ H))).
  - exact (rshf (tl t) m (second B) (second M) (Is_true_s_andr _ _ H)).
Defined.

Section Weak.
Context {n : nat} (sig : list (fam n)) (gi : nat).
Local Abbreviation Fi := (fnth sig gi).
Local Abbreviation t := (f_mask Fi).
Context (Ht : Is_true_s (nthb gi t)) (cs : ctors sig 0) (ks : klts sig sig) (HA : kl_all sig ks cs)
  (Hv : kl_vars sig ks cs).
Local Abbreviation kl := (kget sig sig gi ks).

Lemma noact_allS : noact (allS n) n = true.
Proof. apply noact_nthm; intros o Ho; rewrite nthm_allS by exact Ho; reflexivity. Qed.

Lemma allS_absurd i : Is_true_s (isact (nthm i (restrM t n (allS n)))) -> sEmpty.
Proof. rewrite restrM_allS; intros []. Qed.

Lemma only_allS : Is_true_s (only gi (allS n) n).
Proof. apply Is_true_s_intro, only_nthm; intros o Ho _; rewrite nthm_allS by exact Ho; reflexivity. Qed.

(** The part of a substitution only shifting: the variable, renamed. *)
Definition wpart (B M : vec n) : part sig gi (allS n) B M :=
  fun K L x v =>
    match dsel _ (cnt t gi) x with
    | is_ren r => cg sig cs gi L (r v)
    | is_act H => match allS_absurd _ H with end
    end.

Context (Bo Bo' : vec n).

(** [Bo'] past [Bo], but for the substituted sort. *)
Definition lebo : bool := allle n (upd n gi 0 Bo) (upd n gi 0 Bo').

Context (Hle : Is_true_s lebo).

Lemma wle k : Is_true_s (allle n (upd n gi k Bo) (upd n gi k Bo')).
Proof.
  pose proof (proj1 (allle_spec _ _ _) (Is_true_s_elim Hle)) as H.
  apply Is_true_s_intro, allle_spec; intros o Ho; specialize (H o Ho); rewrite !get_upd in H |- *.
  destruct (Nat.eqb o gi); [lia|exact H].
Qed.

Definition wraw (k : nat) : raw sig gi := mkraw (allS n) (upd n gi k Bo) (upd n gi k Bo') (wpart _ _) only_allS.

(** A payload weakened from [Bo] to [Bo']. *)
Definition wkp (k : nat) (u : pterm sig gi Bo k) : pterm sig gi Bo' k :=
  kl gi _ _ (rsub (wraw k) (rshf t n (upd n gi k Bo) (upd n gi k Bo') (wle k))) u.

Local Abbreviation ag Bx := (ag0 sig gi Ht Bx cs kl).
Local Abbreviation dext Bx := (SingleSubst.dext sig gi Bx).
Local Abbreviation dstep Bx := (dstep sig gi Bx).

Lemma other_gen m : forall ρ, nnest ρ < m -> forall Kx Mx s L0 HL0 Hx Hx' K1 K2 L
    (d1 : dstep Bo Kx L0 K1 L) (d2 : dstep Bo' Kx L0 K2 L) v1 v2,
  var_raw v1 = var_raw v2 -> vd (dext Bo _ _ _ _ d1) = vd (dext Bo' _ _ _ _ d2) ->
  ag Bo ρ Kx Mx s L0 HL0 Hx K1 L d1 v1 = ag Bo' (nmap (pmapf wkp) ρ) Kx Mx s L0 HL0 Hx' K2 L d2 v2.
Proof.
  induction m as [|m IH]; intros ρ Hn Kx Mx s L0 HL0 Hx Hx' K1 K2 L d1 d2 v1 v2 Er Dd; [lia|].
  pose proof (Is_true_s_elim Hx) as Hx0.
  pose proof (Is_true_s_elim Ht) as Hgm; pose proof (gi_lt2 sig gi Ht) as Hgn.
  destruct (option_cases (v_label (var_raw v1))) as [[y El]|El];
    [|destruct (lt_dec (v_index (var_raw v1)) (vd (dext Bo _ _ _ _ d1))) as [Hi|Hi]].
  2: { pose proof (W_inner (dext Bo _ _ _ _ d1) _ El Hi) as H.
       assert (H' : Is_true_s (wf_var (get _ (cnt t gi) L) (var_raw v2))) by (rewrite <- Er; exact H).
       rewrite (ag_inner sig gi Ht Bo cs ks _ _ _ _ _ _ _ d1 v1 H El Hi).
       assert (El2 : v_label (var_raw v2) = None) by (rewrite <- Er; exact El).
       assert (Hi2 : v_index (var_raw v2) < vd (dext Bo' _ _ _ _ d2)) by (rewrite <- Er, <- Dd; exact Hi).
       rewrite (ag_inner sig gi Ht Bo' cs ks _ _ _ _ _ _ _ d2 v2 H' El2 Hi2).
       unfold SingleSubst.vres; f_equal; apply var_eq; exact Er. }
  all: assert (Hr1 : outer (vd (dext Bo _ _ _ _ d1)) (var_raw v1)) by (unfold outer; intros; first [lia|congruence]).
  all: assert (Hr2 : outer (vd (dext Bo' _ _ _ _ d2)) (var_raw v2)) by (rewrite <- Er, <- Dd; exact Hr1).
  all: assert (Ed : rdown (vd (dext Bo' _ _ _ _ d2)) (var_raw v2) = rdown (vd (dext Bo _ _ _ _ d1)) (var_raw v1)) by (rewrite Er, Dd; reflexivity).
  all: pose proof (outer_down_wf (dext Bo _ _ _ _ d1) v1 Hr1) as Hv'.
  all: pose proof (napply_nmap (pmapf wkp) ρ (rdown (vd (dext Bo' _ _ _ _ d2)) (var_raw v2))) as En; rewrite Ed in En.
  all: destruct (napply ρ (rdown (vd (dext Bo _ _ _ _ d1)) (var_raw v1))) as [w|[u ρ']] eqn:E; cbn [resmap] in En; rewrite <- Ed in En.
  1,3: assert (H : Is_true_s (wf_var (get _ (cnt t gi) L) (rup (s + vd (dext Bo _ _ _ _ d1)) w)))
         by (apply Is_true_s_intro, (pay_var_wf ρ Kx Mx s L0 (dext Bo _ _ _ _ d1) (rdown (vd (dext Bo _ _ _ _ d1)) (var_raw v1)) w Hx0);
             [apply Nat.eqb_eq, Is_true_s_elim, HL0|exact Hv'|exact E]);
       assert (H' : Is_true_s (wf_var (get _ (cnt t gi) L) (rup (s + vd (dext Bo' _ _ _ _ d2)) w))) by (rewrite <- Dd; exact H);
       rewrite (ag_var sig gi Ht Bo cs ks HA _ _ _ _ _ _ _ d1 v1 w H Hr1 E);
       rewrite (ag_var sig gi Ht Bo' cs ks HA _ _ _ _ _ _ _ d2 v2 w H' Hr2 En);
       unfold SingleSubst.vres; f_equal; apply var_eq; cbn [var_raw]; rewrite Dd; reflexivity.
  all: assert (Hρ : Is_true_s (aok (projT1 u) Mx ρ')) by (apply Is_true_s_intro, (pay_payload_ok ρ Kx Mx _ u ρ' Hx0 Hv' E)).
  all: assert (Hρ'' : Is_true_s (aok (projT1 u) Mx (nmap (pmapf wkp) ρ')))
         by (apply Is_true_s_intro; rewrite aok_nmap; exact (Is_true_s_elim Hρ)).
  all: pose proof (W_HL Mx s (dext Bo' _ _ _ _ d2) HL0) as HL2.
  all: assert (HL1 : Is_true_s (Nat.eqb (get _ (cnt t gi) L) ((s + vd (dext Bo _ _ _ _ d1)) + Mx))) by (rewrite Dd; exact HL2).
  all: rewrite (ag_pay sig gi Ht Bo cs ks HA _ _ _ _ _ _ _ d1 v1 u ρ' HL1 Hρ Hr1 E).
  all: rewrite (ag_pay sig gi Ht Bo' cs ks HA _ _ _ _ _ _ _ d2 v2 (pmapf wkp u) (nmap (pmapf wkp) ρ') HL2 Hρ'' Hr2 En).
  all: assert (Es : ag Bo ρ' (projT1 u) Mx (s + vd (dext Bo _ _ _ _ d1)) (get _ (cnt t gi) L) HL1 Hρ
                    = ag Bo ρ' (projT1 u) Mx (s + vd (dext Bo' _ _ _ _ d2)) (get _ (cnt t gi) L) HL2 Hρ)
         by (generalize HL1; rewrite Dd; intros; reflexivity).
  all: rewrite Es; clear Es.
  all: pose proof (napply_depth_aok _ _ _ _ _ _ Hx0 E) as Hdep.
  all: unfold SingleSubst.pres; cbn [projT1 projT2 pmapf]; symmetry; unfold wkp.
  all: refine (kl_comp sig ks cs HA (kl_all_get sig ks cs HA gi)
                 (wraw (projT1 u)) (sraw (nsub sig gi Ht Bo' (projT1 u) (dge d2) _)) (sraw (nsub sig gi Ht Bo (projT1 u) (dge d1) _)) _ _ _ _ _).
  all: intros o Ho Hb K' Lm' L' xf xg xh w0.
  all: pose proof (f_mask_lt _ _ (Is_true_s_elim Hb)) as Hon.
  all: assert (Hw : isact (nthm o (sS (rsub (wraw (projT1 u)) xf))) = false)
         by (cbn [rsub sS wraw rS]; rewrite nthm_allS by exact Hon; reflexivity).
  all: destruct (at_var_ren sig (rsub (wraw (projT1 u)) xf) Hb (cg sig cs o) w0 Hw) as (w1 & E1 & R1).
  all: rewrite E1, (kl_var_o sig cs ks Hv _ Hb).
  all: cbn [rsub sS sB sM sx wraw rS rB rM] in R1; rewrite nthm_allS in R1 by exact Hon.
  all: destruct (Nat.eq_dec o gi) as [->|Hne].
  (* the sort: the induction hypothesis *)
  1,3: rewrite !at_var_act by (cbn [sraw rS rsub sS SingleSubst.nsub]; rewrite nthm_amodes, Nat.add_0_r, Nat.eqb_refl;
                               apply Nat.ltb_lt in Hgn; rewrite Hgn; reflexivity);
       cbn [sraw rp rsub sp sx SingleSubst.nsub];
       symmetry; apply (IH ρ'); [lia| |].
  1,3: rewrite R1, !get_upd, Nat.eqb_refl; apply Nat.ltb_lt in Hgn as Hgn'; rewrite Hgn', Nat.sub_diag, shc_0; reflexivity.
  1,2: cbn [SingleSubst.dext de pay_step vd];
       destruct (kd_eqs t xh gi Hgm Hgn) as [H1 _]; destruct (kd_eqs t xg gi Hgm Hgn) as [H2 _];
       destruct (kd_eqs t xf gi Hgm Hgn) as [H3 H4];
       cbn [sraw rB rM rS sB sM sS SingleSubst.nsub wraw] in H1, H2, H3, H4;
       rewrite nthm_allS in H4 by exact Hgn; cbn [mout] in H4; rewrite !(get_gi sig gi Ht) in H1, H2, H3, H4;
       match goal with |- ?d1 = ?d2 => match type of H1 with _ = ?e1 + _ => match type of H2 with _ = ?e2 + _ =>
         change d1 with e1; change d2 with e2 end end end; lia.
  (* another sort: two shifts are one *)
  all: assert (Hs : forall Bx L0 (Hg0 : Is_true_s (geb gi t n 0 Bx L0)) mm,
                isact (nthm o (rS (sraw (nsub sig gi Ht Bx (projT1 u) Hg0 mm)))) = false)
         by (intros; cbn [sraw rS sS SingleSubst.nsub]; rewrite nthm_amodes, Nat.add_0_r; apply Nat.eqb_neq in Hne; rewrite Hne;
             destruct (Nat.ltb o n); reflexivity).
  all: destruct (at_var_ren sig (rsub (sraw (nsub sig gi Ht Bo' (projT1 u) (dge d2) _)) xg) Hb (cg sig cs o) w1 (Hs _ _ _ _)) as (w2 & E2 & R2).
  all: destruct (at_var_ren sig (rsub (sraw (nsub sig gi Ht Bo (projT1 u) (dge d1) _)) xh) Hb (cg sig cs o) w0 (Hs _ _ _ _)) as (w3 & E3 & R3).
  all: rewrite E2, E3; f_equal; apply var_eq; rewrite R2, R3, R1.
  all: cbn [rsub sS sB sM sx sraw rS rB rM SingleSubst.nsub].
  all: apply Nat.eqb_neq in Hne as Hne'; apply Nat.ltb_lt in Hon as Hon'.
  all: rewrite !nthm_amodes, !Nat.add_0_r, Hne', Hon'.
  all: rewrite !get_ext_vec, Ho, !get_upd, Hne'.
  all: destruct (kd_eqs _ xf o (Is_true_s_elim Hb) Hon) as [F1 F2]; destruct (kd_eqs _ xg o (Is_true_s_elim Hb) Hon) as [G1 _];
       destruct (kd_eqs _ xh o (Is_true_s_elim Hb) Hon) as [H1 _].
  all: cbn [rsub sS sB sM sx sraw rS rB rM SingleSubst.nsub wraw] in F1, F2, G1, H1.
  all: rewrite nthm_allS in F2 by exact Hon; cbn [mout] in F2; rewrite !get_upd, Hne' in F1, F2, G1, H1.
  all: pose proof (proj1 (allle_spec _ _ _) (Is_true_s_elim Hle) o Hon) as Q1; rewrite !get_upd, Hne' in Q1.
  all: pose proof (proj1 (geb_spec _ _ _ _ _ _) (Is_true_s_elim (dge d2)) o Hon Ho ltac:(lia)) as Q2.
  all: match goal with |- shc ?a ?dg (shc ?b ?df ?r) = shc ?c ?dh ?r =>
         assert (Edg : dg = df) by lia; assert (Edh : dh = df) by lia; rewrite Edg, Edh, shc_shc; f_equal; lia end.
Qed.

(** Under binders of other sorts: the payloads weakened. *)
Theorem asub_other {N M} (a : adj (pterm sig gi Bo) N M) (F : fam n) (k : klt sig F) (HF : kl_laws sig ks cs F k) {K L}
    (x1 : kdesc (f_mask F) (actat gi) (upd n gi N Bo) (upd n gi M Bo) K L)
    (x2 : kdesc (f_mask F) (actat gi) (upd n gi N Bo') (upd n gi M Bo') K L) tm :
  k gi K L (rsub (araw sig gi Ht Bo cs kl a) x1) tm = k gi K L (rsub (araw sig gi Ht Bo' cs kl (pmap wkp a)) x2) tm.
Proof.
  apply (kl_eq sig ks cs HA HF).
  intros o Ho Hb K' Lm y1 y2 v.
  destruct (Nat.eq_dec o gi) as [->|Hne].
  - rewrite !(asub_var_gi sig gi Ht _ cs ks).
    pose proof (Is_true_s_elim Ht) as Hgm; pose proof (gi_lt2 sig gi Ht) as Hgn.
    apply (other_gen (S (nnest (radj_n (adj_raw a))))); [lia|reflexivity|].
    cbn [SingleSubst.dext de top_step vd]; apply (kd_depth_eq _ y1 y2 gi Hgm Hgn).
    cbn [araw rB]; rewrite !(get_gi sig gi Ht); reflexivity.
  - destruct (asub_var_o sig gi Ht Bo cs ks a y1 Hb (cg sig cs o) v Hne) as (w1 & E1 & R1).
    destruct (asub_var_o sig gi Ht Bo' cs ks (pmap wkp a) y2 Hb (cg sig cs o) v Hne) as (w2 & E2 & R2).
    rewrite E1, E2; f_equal; apply var_eq; rewrite R1, R2; reflexivity.
Qed.

End Weak.

(** Under a binder of sort [j]: one more past the payloads' scopes. *)
Lemma lebo_S {n} gi j (Bo : vec n) : Is_true_s (lebo gi Bo (upd n j (S (get n j Bo)) Bo)).
Proof.
  apply Is_true_s_intro, allle_spec; intros o Ho; rewrite !get_upd.
  destruct (Nat.eqb o gi); [lia|]. destruct (Nat.eqb_spec o j) as [->|]; [|lia].
  apply Nat.ltb_lt in Ho; rewrite Ho; lia.
Qed.
