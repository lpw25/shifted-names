(** * The laws [names] needs, for substitution by an adjustment

    For a sort [gi] and the other sorts' scopes [Bo], substitution by an
    adjustment on [gi]'s family is a [SubstLaw] ([subst_law]), and on any
    family having [gi] a [FamLaw] ([fam_law]).  The laws not proved
    before relate adjustments whose results are related ([drel]): a
    result is read at any depth ([rvn]); a payload read at depth [d] is
    its substitution then a shift of every sort ([lroot]), so the base
    relations follow from composition and identity. *)

From Stdlib Require Import PArith NArith Arith Lia List Bool StrictProp Eqdep_dec.
From ShiftedNames.Core Require Import Trie Label Var Counts Based Skew ATrie Repr Point GApply GPMap
  Deep Compose Lookup Adjustment Laws Scoped Indexed Syntax Normalise Conv Names
  Single SingleLaws SingleSubst SingleSubstLaws SingleComp SingleWeak SingleCommute.
Import ListNotations.

(** Every sort of [t] shifted from [B] out to [L]. *)
Fixpoint lev (t : list bool) (n : nat) : vec n -> vec (cnt t n) -> bool :=
  match n with
  | 0 => fun _ _ => true
  | S n => fun B =>
      match hd t as b return vec (if b then S (cnt (tl t) n) else cnt (tl t) n) -> bool with
      | true => fun L => (Nat.leb (first B) (first L) && lev (tl t) n (second B) (second L))%bool
      | false => fun L => lev (tl t) n (second B) L
      end
  end.

Lemma lev_intro t n : forall B L, (forall o, o < n -> nthb o t = true -> get n o B <= get _ (cnt t o) L) -> lev t n B L = true.
Proof.
  revert t; induction n as [|n IH]; intros t B L H; [reflexivity|].
  destruct t as [|b t].
  - cbn [lev hd tl]. apply IH; intros o Ho Hto; rewrite nthb_nil in Hto; discriminate.
  - destruct b; cbn [lev hd tl] in *.
    + apply andb_true_intro; split; [apply Nat.leb_le, (H 0); [lia|reflexivity]|].
      apply IH; intros o Ho Hto; exact (H (S o) ltac:(lia) Hto).
    + apply IH; intros o Ho Hto; exact (H (S o) ltac:(lia) Hto).
Qed.

Fixpoint rshfL (t : list bool) (n : nat) {struct n} :
  forall (B : vec n) (L : vec (cnt t n)), Is_true_s (lev t n B L) ->
  dsc (restrM t n (allS n)) (cnt t n) (restr t n B) (restr t n (ext_vec t n L B)) (restr t n B) L.
Proof.
  destruct n as [|n]; intros B L H; [exact tt|].
  cbn [cnt restr restrM ext_vec lev allS hd hdm tlm first second] in *; revert L H; destruct (hd t); intros L H.
  - exact (pair (shf ext_here (Is_true_s_andl _ _ H)) (rshfL (tl t) n (second B) (second L) (Is_true_s_andr _ _ H))).
  - exact (rshfL (tl t) n (second B) L H).
Defined.

Section NLaws.
Context {n : nat} (sig : list (fam n)) (gi : nat).
Local Notation Fi := (fnth sig gi).
Local Notation t := (f_mask Fi).
Context (Ht : Is_true_s (nthb gi t)) (Bo : vec n) (cs : ctors sig 0) (ks : klts sig sig) (HA : kl_all sig ks cs)
  (Hv : kl_vars sig ks cs).
Local Notation kl := (kget sig sig gi ks).
Local Notation term := (pterm sig gi Bo).
Local Notation P := {K & term K}.
Local Notation ag := (ag0 sig gi Ht Bo cs kl).
Local Notation dext := (SingleSubst.dext sig gi Bo).
Local Notation dstep := (dstep sig gi Bo).
Local Notation nsub := (nsub sig gi Ht Bo).
Local Notation asub := (asub sig gi Ht Bo cs kl).
Local Notation araw := (araw sig gi Ht Bo cs kl).

Lemma gi_n : gi < n.
Proof. exact (f_mask_lt _ _ (Is_true_s_elim Ht)). Qed.

Lemma get_root K : get _ (cnt t gi) (restr t n (upd n gi K Bo)) = K.
Proof. rewrite get_restr by exact (Is_true_s_elim Ht); exact (get_gi sig gi Ht Bo K). Qed.

(** The sort's variables, in its family. *)
Lemma tv_ok {K} (v : var K) : Is_true_s (wf_var (get _ (cnt t gi) (restr t n (upd n gi K Bo))) (var_raw v)).
Proof. rewrite get_root; exact (var_ok v). Qed.

Definition tv (K : nat) (v : var K) : term K := cg sig cs gi _ (mk_var (var_raw v) (tv_ok v)).

(** Substitution by an adjustment, on the sort's family. *)
Definition sub (N M : nat) (a : adj term N M) (tm : term N) : term M := kl gi _ _ (asub a Fi) tm.

Lemma dstep_eq {Kx L0 K L} (d1 d2 : dstep Kx L0 K L) : vd (de d1) = vd (de d2) -> d1 = d2.
Proof. destruct d1 as [[v1 a1 b1] g1], d2 as [[v2 a2 b2] g2]; cbn; intros ->; reflexivity. Qed.

(** ** A payload at depth [d]: its substitution, then a shift *)

(** Every sort shifted, from the payloads' scopes at [M] out to [L]. *)
Definition shraw (M : nat) (L : vec (cnt t n)) : raw sig gi :=
  mkraw (allS n) (upd n gi M Bo) (ext_vec t n L (upd n gi M Bo)) (wpart sig gi cs _ _) (only_allS gi).

Lemma lev_ok {d M L} (HL : Is_true_s (Nat.eqb (get _ (cnt t gi) L) (d + M))) (Hg : Is_true_s (geb gi t n 0 Bo L)) :
  Is_true_s (lev t n (upd n gi M Bo) L).
Proof.
  pose proof (proj1 (geb_spec _ _ _ _ _ _) (Is_true_s_elim Hg)) as G; apply Is_true_s_elim, Nat.eqb_eq in HL.
  apply Is_true_s_intro, lev_intro; intros o Ho Hto; rewrite get_upd.
  destruct (Nat.eqb_spec o gi) as [->|Hne]; [apply Nat.ltb_lt in Ho; rewrite Ho; lia|].
  apply G; [exact Ho|exact Hto|lia].
Qed.

Lemma lroot {K M d L} (c : adj term K M) (Hg : Is_true_s (geb gi t n 0 Bo L))
    (HL : Is_true_s (Nat.eqb (get _ (cnt t gi) L) (d + M))) Hx (u : term K) :
  kl gi _ L (nsub K Hg (ag (radj_n (adj_raw c)) K M d (get _ (cnt t gi) L) HL Hx)) u
  = kl gi _ L (rsub (shraw M L) (rshfL t n (upd n gi M Bo) L (lev_ok HL Hg))) (kl gi _ _ (asub c Fi) u).
Proof.
  pose proof (Is_true_s_elim Ht) as Hgm; pose proof gi_n as Hgn; apply Nat.ltb_lt in Hgn as Hgn'.
  pose proof (proj1 (geb_spec _ _ _ _ _ _) (Is_true_s_elim Hg)) as G; pose proof (Is_true_s_elim HL) as HL0; apply Nat.eqb_eq in HL0.
  set (m := ag (radj_n (adj_raw c)) K M d (get _ (cnt t gi) L) HL Hx).
  symmetry.
  refine (kl_comp sig ks cs HA (kl_all_get sig ks cs HA gi) (araw c) (shraw M L) (SingleLaws.sraw (nsub K Hg m))
            (rhere1 t n gi K M Bo) (rshfL t n (upd n gi M Bo) L (lev_ok HL Hg)) (sx (nsub K Hg m)) _ u).
  intros o Ho Hb K' Lm' L' yf yg yh v.
  pose proof (f_mask_lt _ _ (Is_true_s_elim Hb)) as Hon; pose proof (Is_true_s_elim Hb) as Hbo.
  cbn [SingleLaws.sraw rS rB rM sS sB sM SingleSubst.nsub] in yh.
  cbn [shraw rS rB rM] in yg; cbn [SingleSubst.araw rS rB rM] in yf.
  destruct (kd_eqs _ yf o Hbo Hon) as [F1 F2]; destruct (kd_eqs _ yg o Hbo Hon) as [G1 _]; destruct (kd_eqs _ yh o Hbo Hon) as [H1 _].
  rewrite nthm_actat in F2; rewrite !get_upd in F1, F2, G1, H1.
  assert (HS : forall o', nthb o' t = true -> isact (nthm o' (rS (shraw M L))) = false)
    by (intros o' Ho'; cbn [shraw rS]; rewrite nthm_allS by exact (f_mask_lt _ _ Ho'); reflexivity).
  assert (HMB : forall o', nthb o' t = true -> nthm o' (rS (shraw M L)) = Shf -> get n o' (rB (shraw M L)) <= get n o' (rM (shraw M L))).
  { intros o' Ho' _; cbn [shraw rB rM]; rewrite get_ext_vec, Ho', get_upd.
    pose proof (f_mask_lt _ _ Ho') as Hon2.
    destruct (Nat.eqb_spec o' gi) as [->|Hne]; [apply Nat.ltb_lt in Hon2; rewrite Hon2; lia|apply G; [exact Hon2|exact Ho'|lia]]. }
  assert (HB : forall o', nthb o' t = true -> o' <> gi -> get n o' Bo <= get n o' (rB (shraw M L)))
    by (intros o' _ Hne; cbn [shraw rB]; rewrite get_upd; apply Nat.eqb_neq in Hne; rewrite Hne; lia).
  destruct (Nat.eq_dec o gi) as [->|Hne].
  - rewrite (asub_var_gi sig gi Ht Bo cs ks c yf), (nsub_var_gi sig gi Ht Bo Hg m yh).
    rewrite Nat.eqb_refl, Hgn' in F1, F2, G1, H1; cbn [mout] in F2; rewrite get_upd, Nat.eqb_refl, Hgn' in F2.
    assert (Ed : dsc_depth _ (cnt t gi) yh = dsc_depth _ (cnt t gi) yf) by (apply (kd_depth_eq t yh yf gi Hgm Hgn); rewrite !get_upd, Nat.eqb_refl, Hgn'; reflexivity).
    refine (shift_gen sig gi Ht Bo cs ks HA Hv (shraw M L) HS HMB HB (S (nnest (radj_n (adj_raw c)))) (radj_n (adj_raw c)) ltac:(lia)
              K M d 0 (get _ (cnt t gi) L) M HL top_HL Hx K' K' Lm' L' (pay_step sig gi Ht Bo Hg yh) (top_step sig gi Ht Bo yf) yg v v _ _ _ _).
    all: unfold cS; cbn [SingleSubst.dext de pay_step top_step vd shraw rS rB rM]; try rewrite nthm_allS by exact Hon.
    all: try rewrite get_ext_vec, Hgm, get_upd, Nat.eqb_refl, Hgn'.
    + rewrite Ed; dlia.
    + dlia.
    + intros Hw; rewrite Ed; split; [exact Hw|reflexivity].
    + intros Hw; split; [symmetry; apply (shc_inner _ _ (dsc_depth _ (cnt t gi) yf) _ Hw); dlia|rewrite Ed; exact Hw].
  - destruct (asub_var_o sig gi Ht Bo cs ks c yf Hb (cg sig cs o) v Hne) as (w1 & E1 & R1).
    rewrite E1, (kl_var_o sig cs ks Hv _ Hb).
    destruct (S_var sig gi (shraw M L) HS yg Hb (cg sig cs o) w1 Ho) as (w2 & E2 & R2).
    destruct (nsub_var_o sig gi Ht Bo Hg m yh Hb (cg sig cs o) v Hne Ho) as (w3 & E3 & R3).
    rewrite E2, E3; f_equal; apply var_eq; rewrite R2, R1, R3.
    unfold cS; cbn [shraw rS rB rM]; rewrite nthm_allS by exact Hon.
    rewrite get_ext_vec, Ho, get_upd; apply Nat.eqb_neq in Hne as Hne'; rewrite Hne'.
    rewrite !Hne' in F1, F2, G1, H1; cbn [mout] in F2; try rewrite get_upd, Hne' in F2.
    f_equal; dlia.
Qed.

End NLaws.
