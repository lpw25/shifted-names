(** * The laws of substitution by an adjustment, on one-sort substitutions

    Each law is an instance of a family's commuting square ([kl_eq],
    [kl_comp]): it is checked on the variables of every sort. *)

From Stdlib Require Import PArith Arith List Lia Bool StrictProp Eqdep_dec.
From ShiftedNames.Core Require Import Trie Label Var Counts Based Skew ATrie Repr Point Deep Compose
  Lookup Adjustment Laws Scoped Indexed Syntax GApply Single SingleLaws SingleSubst.
Import ListNotations.

(** ** What a step's entries do to variables *)

Lemma csel_ren {md B0 M0 K0 L0} (c : sc md B0 M0 K0 L0) :
  match csel c with
  | is_act _ => md = Act
  | is_ren r => forall v, var_raw (r v) = match md with Shf => shc (M0 - B0) (sc_depth c) (var_raw v) | _ => var_raw v end
  end.
Proof. destruct c; cbn; reflexivity. Qed.

Lemma dsel_ren m : forall i S0 B M K L (x : dsc S0 m B M K L), i < m ->
  match dsel m i x with
  | is_act _ => nthm i S0 = Act
  | is_ren r => forall v, var_raw (r v) =
      match nthm i S0 with Shf => shc (get m i M - get m i B) (dsc_depth m i x) (var_raw v) | _ => var_raw v end
  end.
Proof.
  induction m as [|m IH]; intros i S0 B M K L x Hi; [lia|].
  destruct i as [|i]; cbn [dsel nthm get dsc_depth].
  - exact (csel_ren (first x)).
  - apply IH; lia.
Qed.

Section AtVar.
Context {n : nat} (sig : list (fam n)).

(** The active sort's variable: the part. *)
Lemma at_var_act {g K L} (f : sub sig g g K L) Ho c v :
  nthm g (sS f) = Act -> @var_at _ _ g _ _ _ f Ho c v = sp f K L (sx f) v.
Proof.
  intros Ha. pose proof (Is_true_s_elim Ho) as Hb; pose proof (f_mask_lt _ _ Hb) as Hlt.
  unfold var_at.
  pose proof (dsel_spec _ (cnt (f_mask (rfam sig (Own g))) g) _ _ _ _ _ (sx f) (cnt_lt _ _ _ Hlt Hb)) as D.
  pose proof (nthm_restrM (f_mask (rfam sig (Own g))) n g (sS f) Hlt Hb) as E. rewrite Ha in E.
  destruct (dsel _ _ (sx f)) as [H|r].
  - generalize (eqb_eq g g (act_eqb (sok f) Ho H)); intros e.
    rewrite (UIP_dec Nat.eq_dec e eq_refl); reflexivity.
  - rewrite E in D; destruct D; discriminate.
Qed.

(** Any other sort's variable: renamed. *)
Lemma at_var_ren {o g K L} (f : sub sig o g K L) Ho c v :
  isact (nthm o (sS f)) = false ->
  exists w, @var_at _ _ o _ _ _ f Ho c v = c L w
  /\ var_raw w = match nthm o (sS f) with
                 | Shf => shc (get n o (sM f) - get n o (sB f)) (dsc_depth _ (cnt (f_mask (rfam sig (Own o))) o) (sx f)) (var_raw v)
                 | _ => var_raw v end.
Proof.
  intros Ha. pose proof (Is_true_s_elim Ho) as Hb; pose proof (f_mask_lt _ _ Hb) as Hlt.
  unfold var_at.
  pose proof (dsel_ren _ (cnt (f_mask (rfam sig (Own o))) o) _ _ _ _ _ (sx f) (cnt_lt _ _ _ Hlt Hb)) as D.
  pose proof (nthm_restrM (f_mask (rfam sig (Own o))) n o (sS f) Hlt Hb) as E.
  rewrite !get_restr in D by exact Hb.
  destruct (dsel _ _ (sx f)) as [H|r].
  - rewrite E in D; rewrite D in Ha; discriminate.
  - exists (r v); split; [reflexivity|]. rewrite D, E; reflexivity.
Qed.

End AtVar.

(** ** Substitution by an adjustment *)
Section ASubLaws.
Context {n : nat} (sig : list (fam n)) (gi : nat).
Local Notation Fi := (rfam sig (Own gi)).
Local Notation t := (f_mask Fi).
Context (Ht : Is_true_s (nthb gi t)) (Bo : vec n) (cs : ctors sig 0) (ks : klts sig sig) (HA : kl_all sig ks cs).
Local Notation kl := (kget sig sig gi ks).
Local Notation pterm := (pterm sig gi Bo).
Local Notation dstep := (dstep sig gi Bo).
Local Notation pres := (pres sig gi Ht Bo kl).
Local Notation amorph := (amorph sig gi Ht Bo cs kl).
Local Notation araw := (araw sig gi Ht Bo cs kl).
Local Notation asub a F := (@asub _ sig gi Ht Bo cs kl _ _ a F).
Local Notation nsub := (nsub sig gi Ht Bo).
Local Notation vres := (vres sig gi cs).
Local Notation dext := (dext sig gi Bo).

Lemma gi_lt' : gi < n.
Proof. exact (f_mask_lt _ _ (Is_true_s_elim Ht)). Qed.

(** A payload's result depends on its morphism only through its values. *)
Lemma apres_ext Kx L0 K L (d : dstep Kx L0 K L) u m1 m2 :
  (forall K' L' d' v', m1 K' L' d' v' = m2 K' L' d' v') -> pres Kx L0 K L d u m1 = pres Kx L0 K L d u m2.
Proof.
  intros E; unfold SingleSubst.pres.
  refine (kl_eq sig ks cs HA (kl_all_get sig ks cs HA gi) (sraw (nsub (projT1 u) (dge d) m1))
            (sraw (nsub (projT1 u) (dge d) m2)) _ _ _ _).
  intros o Ho Hb K' Lm xf xf' v.
  assert (Ex : xf = xf') by apply dsc_unique. subst xf'.
  destruct (Nat.eq_dec o gi) as [->|Hne].
  - rewrite !at_var_act by (cbn [sraw rS rsub sS SingleSubst.nsub]; rewrite nthm_amodes, Nat.add_0_r, Nat.eqb_refl;
                            pose proof gi_lt' as Hl; apply Nat.ltb_lt in Hl; rewrite Hl; reflexivity).
    apply E.
  - assert (Hs : isact (nthm o (sS (rsub (sraw (nsub (projT1 u) (dge d) m1)) xf))) = false).
    { cbn [sraw rS rsub sS SingleSubst.nsub]; rewrite nthm_amodes, Nat.add_0_r; apply Nat.eqb_neq in Hne; rewrite Hne.
      destruct (Nat.ltb o n); reflexivity. }
    destruct (at_var_ren sig (rsub (sraw (nsub (projT1 u) (dge d) m1)) xf) Hb (cg sig cs o) v Hs) as (w1 & E1 & R1).
    destruct (at_var_ren sig (rsub (sraw (nsub (projT1 u) (dge d) m2)) xf) Hb (cg sig cs o) v Hs) as (w2 & E2 & R2).
    rewrite E1, E2; f_equal; apply var_eq; rewrite R1, R2; reflexivity.
Qed.

(** The active sort's variable, under [a]. *)
Lemma asub_var_gi {N M K L} (a : adj pterm N M) (x : kdesc t (actat gi) (upd n gi N Bo) (upd n gi M Bo) K L) Ho c v :
  @var_at _ _ gi _ _ _ (rsub (araw a) x) Ho c v = amorph a K L (top_step sig gi Ht Bo x) v.
Proof. apply at_var_act; cbn [rsub sS araw rS]; rewrite nthm_actat, Nat.eqb_refl; reflexivity. Qed.

(** Another sort's variable, under [a]: unchanged. *)
Lemma asub_var_o {o N M K L} (a : adj pterm N M) (x : kdesc (f_mask (rfam sig (Own o))) (actat gi) (upd n gi N Bo) (upd n gi M Bo) K L)
    Ho c v : o <> gi -> exists w, @var_at _ _ o _ _ _ (rsub (araw a) x) Ho c v = c L w /\ var_raw w = var_raw v.
Proof.
  intros Hne; assert (Hm : nthm o (actat gi) = Pas) by (rewrite nthm_actat; apply Nat.eqb_neq in Hne; rewrite Hne; reflexivity).
  destruct (at_var_ren sig (rsub (araw a) x) Ho c v) as (w & E & R); [cbn [rsub sS araw rS]; rewrite Hm; reflexivity|].
  exists w; split; [exact E|]; rewrite R; cbn [rsub sS araw rS]; rewrite Hm; reflexivity.
Qed.

(** Substitution by the identity. *)
Theorem asub_id_x {N} (F : fam n) (k : klt sig F) (HF : kl_laws sig ks cs F k) {K}
    (x : kdesc (f_mask F) (actat gi) (upd n gi N Bo) (upd n gi N Bo) K K) tm :
  k gi K K (rsub (araw (@identity pterm N)) x) tm = tm.
Proof.
  assert (Hp : allpas (n := n) (f_mask F) (rS (praw sig cs gi))) by (intros j _ _; apply nthm_nil).
  transitivity (k gi K K (rsub (praw sig cs gi) (pz _ n K)) tm); [|exact (kl_id _ _ _ _ _ HF gi (praw sig cs gi) K (pz _ n K) Hp tm)].
  apply (kl_eq sig ks cs HA HF).
  intros o Ho Hb K' Lm xf xf' v.
  pose proof (allpas_eq xf' (fun j _ _ => nthm_nil j)) as E; subst Lm.
  rewrite (at_var_pas sig o Hb (rsub (praw sig cs gi) xf') (fun j _ _ => nthm_nil j)).
  destruct (Nat.eq_dec o gi) as [->|Hne].
  - rewrite asub_var_gi; unfold SingleSubst.amorph.
    rewrite (gtop_identity _ _ dstep dext _ vres pres apres_ext _ v (var_ok v)).
    unfold SingleSubst.vres; f_equal; apply var_eq; reflexivity.
  - destruct (asub_var_o identity xf Hb (cg sig cs o) v Hne) as (w & Ew & Rw).
    rewrite Ew; f_equal; apply var_eq; exact Rw.
Qed.

Theorem asub_id {N} (F : fref n) (k : klt sig (rfam sig F)) (HF : kl_laws sig ks cs (rfam sig F) k) tm :
  k gi _ _ (asub (@identity pterm N) F) tm = tm.
Proof. exact (asub_id_x (rfam sig F) k HF _ tm). Qed.

(** Under a binder of the sort: the lifted adjustment. *)
Theorem asub_lift {N M} (a : adj pterm N M) (F : fam n) (k : klt sig F) (HF : kl_laws sig ks cs F k) {K L}
    (x1 : kdesc (f_mask F) (actat gi) (upd n gi N Bo) (upd n gi M Bo) K L)
    (x2 : kdesc (f_mask F) (actat gi) (upd n gi (S N) Bo) (upd n gi (S M) Bo) K L) tm :
  k gi K L (rsub (araw a) x1) tm = k gi K L (rsub (araw (lift a)) x2) tm.
Proof.
  apply (kl_eq sig ks cs HA HF).
  intros o Ho Hb K' Lm y1 y2 v.
  destruct (Nat.eq_dec o gi) as [->|Hne].
  - rewrite !asub_var_gi; unfold SingleSubst.amorph.
    apply (gtop_lift2 _ _ dstep dext _ vres pres apres_ext); [|reflexivity].
    cbn [dext SingleSubst.dext de top_step vd].
    destruct (kd_eqs t y1 gi (Is_true_s_elim Ht) gi_lt') as [E1 _]; destruct (kd_eqs t y2 gi (Is_true_s_elim Ht) gi_lt') as [E2 _].
    change (rB (araw a)) with (upd n gi N Bo) in E1 at 2; change (rB (araw (lift a))) with (upd n gi (S N) Bo) in E2 at 2.
    rewrite (get_gi sig gi Ht Bo) in E1, E2.
    match type of E1 with _ = ?d1 + _ => match type of E2 with _ = ?d2 + _ =>
      assert (Hd : d1 = S d2) by lia; exact Hd end end.
  - destruct (asub_var_o a y1 Hb (cg sig cs o) v Hne) as (w1 & E1 & R1).
    destruct (asub_var_o (lift a) y2 Hb (cg sig cs o) v Hne) as (w2 & E2 & R2).
    rewrite E1, E2; f_equal; apply var_eq; rewrite R1, R2; reflexivity.
Qed.

End ASubLaws.

(** ** A payload's substitution on variables *)
Section NSubVar.
Context {n : nat} (sig : list (fam n)) (gi : nat).
Local Notation Fi := (rfam sig (Own gi)).
Local Notation t := (f_mask Fi).
Context (Ht : Is_true_s (nthb gi t)) (Bo : vec n).

(** The payload's sort: its morphism. *)
Lemma nsub_var_gi {L k} (Hg : Is_true_s (geb gi t n 0 Bo L)) m {K' L'}
    (x : kdesc t (amodes gi 0 n) (upd n gi k Bo) (ext_vec t n L (upd n gi k Bo)) K' L') Ho c v :
  @var_at _ _ gi _ _ _ (rsub (sraw (nsub sig gi Ht Bo k Hg m)) x) Ho c v = m K' L' (pay_step sig gi Ht Bo Hg x) v.
Proof.
  apply at_var_act; cbn [sraw rS rsub sS SingleSubst.nsub]; rewrite nthm_amodes, Nat.add_0_r, Nat.eqb_refl.
  pose proof (f_mask_lt _ _ (Is_true_s_elim Ht)) as Hl; apply Nat.ltb_lt in Hl; rewrite Hl; reflexivity.
Qed.

(** Another sort of the family: shifted from [Bo] out to [L]. *)
Lemma nsub_var_o {o L k} (Hg : Is_true_s (geb gi t n 0 Bo L)) m {K' L'}
    (x : kdesc (f_mask (rfam sig (Own o))) (amodes gi 0 n) (upd n gi k Bo) (ext_vec t n L (upd n gi k Bo)) K' L') Ho c v :
  o <> gi -> nthb o t = true ->
  exists w, @var_at _ _ o _ _ _ (rsub (sraw (nsub sig gi Ht Bo k Hg m)) x) Ho c v = c L' w
  /\ var_raw w = shc (get _ (cnt t o) L - get n o Bo) (dsc_depth _ (cnt (f_mask (rfam sig (Own o))) o) x) (var_raw v).
Proof.
  intros Hne Hto. pose proof (f_mask_lt _ _ (Is_true_s_elim Ho)) as Hon.
  assert (Hm : nthm o (amodes gi 0 n) = Shf)
    by (rewrite nthm_amodes, Nat.add_0_r; apply Nat.eqb_neq in Hne; rewrite Hne; apply Nat.ltb_lt in Hon; rewrite Hon; reflexivity).
  destruct (at_var_ren sig (rsub (sraw (nsub sig gi Ht Bo k Hg m)) x) Ho c v) as (w & E & R);
    [cbn [sraw rS rsub sS SingleSubst.nsub]; rewrite Hm; reflexivity|].
  exists w; split; [exact E|]; rewrite R; cbn [sraw rS rB rM rsub sS sB sM sx SingleSubst.nsub]; rewrite Hm.
  rewrite get_ext_vec, Hto, !get_upd; apply Nat.eqb_neq in Hne; rewrite Hne; reflexivity.
Qed.

End NSubVar.

