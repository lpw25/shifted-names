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
  Deep Compose Lookup Adjustment Laws Scoped Indexed Syntax Normalise Conv NamesLaws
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
Local Notation Fi := (rfam sig (Own gi)).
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
Local Notation asub a F := (@asub _ sig gi Ht Bo cs kl _ _ a F).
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
Definition lsub (N M : nat) (a : adj term N M) (tm : term N) : term M := kl gi _ _ (asub a (Own gi)) tm.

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
  = kl gi _ L (rsub (shraw M L) (rshfL t n (upd n gi M Bo) L (lev_ok HL Hg))) (kl gi _ _ (asub c (Own gi)) u).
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

(** A payload's substitution depends on its morphism through its values. *)
Lemma nsub_ext {k L} (Hg : Is_true_s (geb gi t n 0 Bo L)) m1 m2 (u : term k) :
  (forall K' L' d' v', m1 K' L' d' v' = m2 K' L' d' v') -> kl gi _ L (nsub k Hg m1) u = kl gi _ L (nsub k Hg m2) u.
Proof.
  intros E.
  refine (kl_eq sig ks cs HA (kl_all_get sig ks cs HA gi) (SingleLaws.sraw (nsub k Hg m1)) (SingleLaws.sraw (nsub k Hg m2)) _ _ _ u).
  intros o Ho Hb K' Lm xf xf' v.
  assert (Ex : xf = xf') by apply dsc_unique. subst xf'.
  cbn [SingleLaws.sraw rS rB rM sS sB sM SingleSubst.nsub] in xf.
  destruct (Nat.eq_dec o gi) as [->|Hne].
  - rewrite !(nsub_var_gi sig gi Ht Bo Hg); apply E.
  - destruct (nsub_var_o sig gi Ht Bo Hg m1 xf Hb (cg sig cs o) v Hne Ho) as (w1 & E1 & R1).
    destruct (nsub_var_o sig gi Ht Bo Hg m2 xf Hb (cg sig cs o) v Hne Ho) as (w2 & E2 & R2).
    rewrite E1, E2; f_equal; apply var_eq; rewrite R1, R2; reflexivity.
Qed.

(** ** Results read at any depth *)

(** What a result is, read at output scope [M] under [d] binders, at
    scopes [L]: a variable moved out, or the payload substituted by its
    adjustment there. *)
Definition rvn (M : nat) (r : @result P) (d : nat) (L : vec (cnt t n)) (HL : Is_true_s (Nat.eqb (get _ (cnt t gi) L) (d + M)))
    (Hg : Is_true_s (geb gi t n 0 Bo L)) (tm : f_fam Fi @ L) : Prop :=
  match r with
  | inl w => exists H : wf_var (get _ (cnt t gi) L) (rup d w) = true, tm = cg sig cs gi L (mk_var (rup d w) (Is_true_s_intro H))
  | inr (u, ρ) => exists Hρ : aok (projT1 u) M ρ = true,
      tm = kl gi _ L (nsub (projT1 u) Hg (ag ρ (projT1 u) M d (get _ (cnt t gi) L) HL (Is_true_s_intro Hρ))) (projT2 u)
  end.

Lemma rvn_det M r d L HL HL' Hg Hg' tm tm' : rvn M r d L HL Hg tm -> rvn M r d L HL' Hg' tm' -> tm = tm'.
Proof. unfold rvn; destruct r as [w|[u ρ]]; intros [H1 ->] [H2 ->]; reflexivity. Qed.

Lemma rvn_cast M r d d' L HL HL' Hg tm : d = d' -> rvn M r d L HL Hg tm -> rvn M r d' L HL' Hg tm.
Proof. intros <-; exact (fun H => H). Qed.

Lemma rvn_ag x Kx Mx s L0 HL0 Hx {K L} (d : dstep Kx L0 K L) v dd (Ed : vd (dext _ _ _ _ d) = dd) HL' :
  outer dd (var_raw v) ->
  rvn Mx (napply x (rdown dd (var_raw v))) (s + dd) L HL' (dge d) (ag x Kx Mx s L0 HL0 Hx K L d v).
Proof.
  intros Hout; subst dd; pose proof (Is_true_s_elim Hx) as Hx0; pose proof (outer_down_wf (dext _ _ _ _ d) v Hout) as Hv'.
  unfold rvn; destruct (napply x _) as [w|[u ρ]] eqn:E.
  - pose proof (pay_var_wf x Kx Mx s L0 (dext _ _ _ _ d) _ w Hx0 (proj1 (Nat.eqb_eq _ _) (Is_true_s_elim HL0)) Hv' E) as Hw.
    exists Hw; exact (ag_var sig gi Ht Bo cs ks HA x Kx Mx s L0 HL0 Hx d v w (Is_true_s_intro Hw) Hout E).
  - pose proof (pay_payload_ok x Kx Mx _ u ρ Hx0 Hv' E) as Hρ; exists Hρ.
    exact (ag_pay sig gi Ht Bo cs ks HA x Kx Mx s L0 HL0 Hx d v u ρ HL' (Is_true_s_intro Hρ) Hout E).
Qed.

(** Two results the same at every depth (and the first in scope only if
    the second is). *)
Definition rv_le (M : nat) (r r' : rresult P) : Prop :=
  (rwf M r = true -> rwf M r' = true) /\ (forall d L HL Hg tm, rvn M (lower r) d L HL Hg tm -> rvn M (lower r') d L HL Hg tm).

Lemma rv_le_refl M r : rv_le M r r.
Proof. split; auto. Qed.

Lemma rv_le_trans M r r' r'' : rv_le M r r' -> rv_le M r' r'' -> rv_le M r r''.
Proof. intros [W1 V1] [W2 V2]; split; auto. Qed.

(** Adjustments whose results are the same at every depth substitute
    alike, on any family. *)
Theorem asub_rv_x (F : fam n) (k : klt sig F) (HF : kl_laws sig ks cs F k) {N M} (a a' : adj term N M) :
  (forall v : var N, rv_le M (rapply (adj_raw a) (var_raw v)) (rapply (adj_raw a') (var_raw v))) ->
  forall {K L} (x : kdesc (f_mask F) (actat gi) (upd n gi N Bo) (upd n gi M Bo) K L) tm,
  k gi K L (rsub (araw a) x) tm = k gi K L (rsub (araw a') x) tm.
Proof.
  intros H K L x tm; apply (kl_eq sig ks cs HA HF).
  intros o Ho Hb K' Lm y1 y2 v.
  destruct (Nat.eq_dec o gi) as [->|Hne].
  - assert (Ey : y2 = y1) by apply dsc_unique. subst y2.
    rewrite !(asub_var_gi sig gi Ht Bo cs ks).
    destruct (outer_dec (vd (dext _ _ _ _ (top_step sig gi Ht Bo y1))) (var_raw v)) as [Hout|Hin].
    + pose proof (rvn_ag (radj_n (adj_raw a)) N M 0 M top_HL (top_aok a) (top_step sig gi Ht Bo y1) v _ eq_refl
                    (W_HL M 0 (dext _ _ _ _ (top_step sig gi Ht Bo y1)) top_HL) Hout) as R1.
      pose proof (rvn_ag (radj_n (adj_raw a')) N M 0 M top_HL (top_aok a') (top_step sig gi Ht Bo y1) v _ eq_refl
                    (W_HL M 0 (dext _ _ _ _ (top_step sig gi Ht Bo y1)) top_HL) Hout) as R2.
      rewrite <- lower_rapply in R1, R2.
      pose proof (outer_down_wf (dext _ _ _ _ (top_step sig gi Ht Bo y1)) v Hout) as Hv'.
      destruct (H (mk_var _ (Is_true_s_intro Hv'))) as [_ Hrv]; cbn [var_raw] in Hrv.
      exact (rvn_det _ _ _ _ _ _ _ _ _ _ (Hrv _ _ _ _ _ R1) R2).
    + destruct (not_outer _ _ Hin) as [El Hl]; pose proof (W_inner _ _ El Hl) as Hw.
      exact (eq_trans (ag_inner sig gi Ht Bo cs ks _ _ _ _ _ _ _ _ v Hw El Hl) (eq_sym (ag_inner sig gi Ht Bo cs ks _ _ _ _ _ _ _ _ v Hw El Hl))).
  - destruct (asub_var_o sig gi Ht Bo cs ks a y1 Hb (cg sig cs o) v Hne) as (w1 & E1 & R1).
    destruct (asub_var_o sig gi Ht Bo cs ks a' y2 Hb (cg sig cs o) v Hne) as (w2 & E2 & R2).
    rewrite E1, E2; f_equal; apply var_eq; rewrite R1, R2; reflexivity.
Qed.

Theorem asub_rv (F : fref n) (k : klt sig (rfam sig F)) (HF : kl_laws sig ks cs (rfam sig F) k) {N M} (a a' : adj term N M) :
  (forall v : var N, rv_le M (rapply (adj_raw a) (var_raw v)) (rapply (adj_raw a') (var_raw v))) ->
  forall tm, k gi _ _ (asub a F) tm = k gi _ _ (asub a' F) tm.
Proof. intros H tm; exact (asub_rv_x (rfam sig F) k HF a a' H _ tm). Qed.

(** ** Substitution at the root *)

Lemma root_HL M : Is_true_s (Nat.eqb (get _ (cnt t gi) (restr t n (upd n gi M Bo))) (0 + M)).
Proof. apply Is_true_s_intro, Nat.eqb_eq; rewrite get_root; reflexivity. Qed.

Lemma root_ge M : Is_true_s (geb gi t n 0 Bo (restr t n (upd n gi M Bo))).
Proof.
  apply Is_true_s_intro, geb_spec; intros o Ho Hto Hne; rewrite get_restr, get_upd by exact Hto.
  rewrite Nat.add_0_r in Hne; apply Nat.eqb_neq in Hne; rewrite Hne; lia.
Qed.

(** What substituting into a variable gives, read at the root. *)
Lemma sub_tv_rvn {N M} (a : adj term N M) (v : var N) :
  rvn M (lower (rapply (adj_raw a) (var_raw v))) 0 (restr t n (upd n gi M Bo)) (root_HL M) (root_ge M) (lsub N M a (tv N v)).
Proof.
  unfold lsub, tv, SingleSubst.asub; rewrite (kl_var_o sig cs ks Hv _ Ht), (asub_var_gi sig gi Ht Bo cs ks).
  set (y := rhere1 t n gi N M Bo).
  assert (E0 : vd (dext _ _ _ _ (top_step sig gi Ht Bo y)) = 0).
  { cbn [SingleSubst.dext de top_step vd]; destruct (kd_eqs t y gi (Is_true_s_elim Ht) gi_n) as [E1 _].
    rewrite get_root, (get_gi sig gi Ht) in E1; dlia. }
  pose proof (rvn_ag (radj_n (adj_raw a)) N M 0 M top_HL (top_aok a) (top_step sig gi Ht Bo y) (mk_var (var_raw v) (tv_ok v)) 0 E0
                (root_HL M) ltac:(intros _; lia)) as R.
  cbn [var_raw] in R; rewrite down0 in R; rewrite lower_rapply; exact R.
Qed.

(** The shift at the root is none. *)
Lemma shraw_root M (x : f_fam Fi @ restr t n (upd n gi M Bo)) :
  kl gi _ _ (rsub (shraw M _) (rshfL t n (upd n gi M Bo) (restr t n (upd n gi M Bo)) (lev_ok (d := 0) (root_HL M) (root_ge M)))) x = x.
Proof.
  set (L := restr t n (upd n gi M Bo)).
  transitivity (kl gi L L (rsub (praw sig cs gi) (pz _ n L)) x);
    [|exact (kl_id _ _ _ _ _ (kl_all_get sig ks cs HA gi) gi (praw sig cs gi) L (pz _ n L) (fun j _ _ => nthm_nil j) x)].
  apply (kl_eq sig ks cs HA (kl_all_get sig ks cs HA gi)).
  intros o Ho Hb K' Lm y1 y2 v.
  pose proof (allpas_eq y2 (fun j _ _ => nthm_nil j)) as E; subst Lm.
  rewrite (at_var_pas sig o Hb (rsub (praw sig cs gi) y2) (fun j _ _ => nthm_nil j)).
  assert (HS : forall o', nthb o' t = true -> isact (nthm o' (rS (shraw M L))) = false)
    by (intros o' Ho'; cbn [shraw rS]; rewrite nthm_allS by exact (f_mask_lt _ _ Ho'); reflexivity).
  destruct (S_var sig gi (shraw M L) HS y1 Hb (cg sig cs o) v Ho) as (w & Ew & Rw).
  rewrite Ew; f_equal; apply var_eq; rewrite Rw; unfold cS; cbn [shraw rS rB rM].
  rewrite nthm_allS by exact (f_mask_lt _ _ (Is_true_s_elim Hb)).
  unfold L; rewrite get_ext_vec, Ho, get_restr by exact Ho; rewrite Nat.sub_diag, shc_0; reflexivity.
Qed.

(** ** The base relations *)

Local Notation lawbase := (lawbase tv lsub).

Lemma lawbase_not_inl w r' : ~ lawbase (inl w) r'.
Proof.
  intros [[K [M [u [c [E _]]]]]|[[K [M [u [c [W [E _]]]]]]|[K [w' [W [E _]]]]]]; discriminate.
Qed.

Lemma drel_inl r r' : drel lawbase r r' -> forall w, r = inl w -> r' = inl w.
Proof.
  induction 1 as [r|r r' Hb|u W W' ρ _ _|r r' r'' _ IH1 _ IH2]; intros w E.
  - exact E.
  - subst; destruct (lawbase_not_inl _ _ Hb).
  - discriminate.
  - apply IH2, IH1, E.
Qed.

Lemma scoped_unique K M M' (a : radj P) : scoped K M a = true -> scoped K M' a = true -> M = M'.
Proof.
  intros H1 H2; apply scoped_spec in H1 as [T1 _]; apply scoped_spec in H2 as [T2 _].
  specialize (T1 K (le_n K)); specialize (T2 K (le_n K)); rewrite T1 in T2.
  injection T2; lia.
Qed.

Lemma aok_identity M : aok M M (radj_n (@ridentity P)) = true.
Proof. rewrite aok_scoped; apply scoped_identity. Qed.

Lemma root_sub_comp {K M P'} (a : adj term M P') (b : adj term K M) (u : term K) :
  lsub M P' a (lsub K M b u) = lsub K P' (compose a b) u.
Proof. exact (asub_comp sig gi Ht Bo cs ks HA Hv a b Fi kl (kl_all_get sig ks cs HA gi) _ _ _ u). Qed.

Lemma root_sub_id {K} (u : term K) : lsub K K identity u = u.
Proof. exact (asub_id sig gi Ht Bo cs ks HA (Own gi) kl (kl_all_get sig ks cs HA gi) u). Qed.

Lemma matbase_rv M r r' : matbase lsub r r' -> rv_le M r r'.
Proof.
  intros [K [M' [u [c [-> ->]]]]].
  assert (Hc := adj_scoped c).
  split.
  - change (scoped K M (adj_raw c) = true -> scoped M' M (@ridentity P) = true).
    intros Hs; rewrite (scoped_unique K M' M _ Hc Hs); apply scoped_identity.
  - intros d L HL Hg tm [Hρ ->]; cbn [lower projT1 projT2] in *.
    assert (Hs : scoped K M (adj_raw c) = true) by (rewrite <- aok_scoped; exact Hρ).
    assert (EM := scoped_unique K M' M _ Hc Hs); subst M'.
    exists (aok_identity M).
    refine (eq_trans (lroot c Hg HL (Is_true_s_intro Hρ) u)
              (eq_trans _ (eq_sym (lroot identity Hg HL (Is_true_s_intro (aok_identity M)) (lsub K M c u))))).
    f_equal; symmetry; apply root_sub_id.
Qed.

Lemma nbase_rv M r r' : nbase lsub r r' -> rv_le M r r'.
Proof.
  intros [K [M' [u [c [W [-> ->]]]]]].
  assert (Hc := adj_scoped c).
  split.
  - change (scoped M' M W = true -> scoped K M (rcompose W (adj_raw c)) = true).
    intros Hs; exact (scoped_compose K M' M W _ Hs Hc).
  - intros d L HL Hg tm [Hρ ->]; cbn [lower projT1 projT2] in *.
    assert (Hs : scoped M' M W = true) by (rewrite <- aok_scoped; exact Hρ).
    assert (Hz : aok K M (radj_n (rcompose W (adj_raw c))) = true)
      by (rewrite aok_scoped; exact (scoped_compose K M' M W _ Hs Hc)).
    exists Hz.
    set (W' := mk_adj (T := term) (N := M') (M := M) W (Is_true_s_intro Hs)).
    refine (eq_trans (lroot W' Hg HL (Is_true_s_intro Hρ) (lsub K M' c u))
              (eq_trans _ (eq_sym (lroot (compose W' c) Hg HL (Is_true_s_intro Hz) u)))).
    f_equal; apply root_sub_comp.
Qed.

Lemma vbase_rv M r r' : vbase tv r r' -> rv_le M r r'.
Proof.
  intros [K [w [W [-> ->]]]].
  split.
  - change (scoped K M W = true -> rwf M (rapply W (var_raw w)) = true).
    intros Hs; apply scoped_spec in Hs as [_ Hv']; apply Hv', Is_true_s_elim, var_ok.
  - intros d L HL Hg tm [Hρ ->]; cbn [lower projT1 projT2] in *.
    rewrite lower_rapply; unfold tv.
    rewrite (kl_var_o sig cs ks Hv _ Ht).
    set (f := nsub K Hg (ag (radj_n W) K M d (get _ (cnt t gi) L) HL (Is_true_s_intro Hρ))).
    rewrite (at_var_act sig f Ht (cg sig cs gi) _)
      by (cbn [f SingleSubst.nsub sS]; rewrite nthm_amodes, Nat.add_0_r, Nat.eqb_refl; pose proof gi_n as Hl;
          apply Nat.ltb_lt in Hl; rewrite Hl; reflexivity).
    cbn [f sp SingleSubst.nsub sx].
    set (y := rpay gi t n 0 (upd n gi K Bo) L (Is_true_s_intro (geb_upd gi t n K Bo L (Is_true_s_elim Hg)))).
    assert (E0 : vd (dext _ _ _ _ (pay_step sig gi Ht Bo Hg y)) = 0).
    { cbn [SingleSubst.dext de pay_step vd]; destruct (kd_eqs t y gi (Is_true_s_elim Ht) gi_n) as [E1 _].
      rewrite get_root, (get_gi sig gi Ht) in E1; dlia. }
    pose proof (rvn_ag (radj_n W) K M d (get _ (cnt t gi) L) HL (Is_true_s_intro Hρ) (pay_step sig gi Ht Bo Hg y)
                  (mk_var (var_raw w) (tv_ok w)) 0 E0 ltac:(rewrite Nat.add_0_r; exact HL) ltac:(intros _; lia)) as R.
    cbn [var_raw dge pay_step] in R; rewrite down0 in R.
    exact (rvn_cast _ _ _ _ _ _ _ _ _ (Nat.add_0_r d) R).
Qed.

Lemma lawbase_rv M r r' : lawbase r r' -> rv_le M r r'.
Proof. intros [H|[H|H]]; [apply matbase_rv|apply nbase_rv|apply vbase_rv]; exact H. Qed.

Lemma rv_le_pay M (W W' : radj P) :
  (forall v, drel lawbase (rapply W v) (rapply W' v)) -> (forall v, rv_le M (rapply W v) (rapply W' v)) ->
  forall n0 ρ u, rdepth ρ < n0 -> rv_le M (inr (u, rcompose W ρ)) (inr (u, rcompose W' ρ)).
Proof.
  intros HW IHW n0; induction n0 as [|n0 IH]; intros ρ u Hn; [lia|].
  assert (Wf : rwf M (inr (u, rcompose W ρ)) = true -> rwf M (inr (u, rcompose W' ρ)) = true).
  { change (scoped (projT1 u) M (rcompose W ρ) = true -> scoped (projT1 u) M (rcompose W' ρ) = true).
    intros Hs; apply scoped_spec in Hs as [Ht' Hv']; apply scoped_spec; split.
    - intros i Hi; specialize (Ht' i Hi); rewrite rapply_compose in Ht' |- *.
      destruct (rapply ρ (mk_rvar None i)) as [w|[u' ρ']] eqn:E; [|discriminate].
      exact (drel_inl _ _ (HW w) _ Ht').
    - intros v Hv0; specialize (Hv' v Hv0); rewrite rapply_compose in Hv' |- *.
      destruct (rapply ρ v) as [w|[u' ρ']] eqn:E; [apply (proj1 (IHW w)), Hv'|].
      apply (proj1 (IH ρ' u' ltac:(pose proof (rdepth_payload ρ v u' ρ' E); lia))), Hv'. }
  split; [exact Wf|].
  intros d L HL Hg tm [Hρ ->]; cbn [lower] in *.
  assert (Hρ' : aok (projT1 u) M (radj_n (rcompose W' ρ)) = true)
    by (rewrite aok_scoped; apply Wf; change (aok (projT1 u) M (radj_n (rcompose W ρ)) = true) in Hρ;
        rewrite aok_scoped in Hρ; exact Hρ).
  exists Hρ'.
  apply nsub_ext; intros K' L' d' v.
  destruct (outer_dec (vd (dext _ _ _ _ d')) (var_raw v)) as [Hout|Hin].
  - pose proof (rvn_ag (radj_n (rcompose W ρ)) (projT1 u) M d _ HL (Is_true_s_intro Hρ) d' v _ eq_refl
                  (W_HL M d (dext _ _ _ _ d') HL) Hout) as R1.
    pose proof (rvn_ag (radj_n (rcompose W' ρ)) (projT1 u) M d _ HL (Is_true_s_intro Hρ') d' v _ eq_refl
                  (W_HL M d (dext _ _ _ _ d') HL) Hout) as R2.
    rewrite <- lower_rapply, rapply_compose in R1, R2.
    destruct (rapply ρ (rdown (vd (dext _ _ _ _ d')) (var_raw v))) as [w|[u' ρ']] eqn:E.
    + exact (rvn_det _ _ _ _ _ _ _ _ _ _ (proj2 (IHW w) _ _ _ _ _ R1) R2).
    + exact (rvn_det _ _ _ _ _ _ _ _ _ _
               (proj2 (IH ρ' u' ltac:(pose proof (rdepth_payload ρ _ u' ρ' E); lia)) _ _ _ _ _ R1) R2).
  - destruct (not_outer _ _ Hin) as [El Hl]; pose proof (W_inner _ _ El Hl) as Hw.
    exact (eq_trans (ag_inner sig gi Ht Bo cs ks _ _ _ _ _ _ _ _ v Hw El Hl) (eq_sym (ag_inner sig gi Ht Bo cs ks _ _ _ _ _ _ _ _ v Hw El Hl))).
Qed.

Lemma drel_rv M r r' : drel lawbase r r' -> rv_le M r r'.
Proof.
  induction 1 as [r|r r' Hb|u W W' ρ HW IH|r r' r'' _ IH1 _ IH2].
  - apply rv_le_refl.
  - apply lawbase_rv, Hb.
  - apply (rv_le_pay M W W' HW IH (S (rdepth ρ))); exact (Nat.lt_succ_diag_r _).
  - exact (rv_le_trans M _ _ _ IH1 IH2).
Qed.

(** ** The laws *)

Theorem sub_rel {N M} (a a' : adj term N M) :
  (forall v : var N, drel lawbase (rapply (adj_raw a) (var_raw v)) (rapply (adj_raw a') (var_raw v))) ->
  forall tm, lsub N M a tm = lsub N M a' tm.
Proof. intros H; apply (asub_rv (Own gi) kl (kl_all_get sig ks cs HA gi)); intros v; apply drel_rv, H. Qed.

Theorem sub_res {N N' M} (a : adj term N M) (v : var N) (a' : adj term N' M) (v' : var N') :
  drel lawbase (rapply (adj_raw a) (var_raw v)) (rapply (adj_raw a') (var_raw v')) ->
  lsub N M a (tv N v) = lsub N' M a' (tv N' v').
Proof.
  intros H; destruct (drel_rv M _ _ H) as [_ Hrv].
  exact (rvn_det _ _ _ _ _ _ _ _ _ _ (Hrv _ _ _ _ _ (sub_tv_rvn a v)) (sub_tv_rvn a' v')).
Qed.

Theorem sub_var {N M} (a : adj term N M) (v : var N) :
  lsub N M a (tv N v) = Indexed.eval (tv M) (fun K ρ u => lsub K M ρ u) a v.
Proof.
  pose proof (sub_tv_rvn a v) as R.
  unfold Indexed.eval, Indexed.apply_var.
  generalize (apply_wf a v); unfold Indexed.apply.
  revert R; destruct (rapply (adj_raw a) (var_raw v)) as [w|[u ρ]] eqn:E; intros R H; cbn [lower] in R.
  - destruct R as [H' ->]; unfold tv; f_equal; apply var_eq; cbn [var_raw]; apply up0.
  - destruct R as [Hρ ->].
    rewrite (lroot (mk_adj (T := term) (N := projT1 u) (M := M) ρ (Is_true_s_intro H)) (root_ge M) (root_HL M) (Is_true_s_intro Hρ)).
    apply shraw_root.
Qed.

Definition subst_law : SubstLaw term tv lsub :=
  {| sl_var := @sub_var; sl_rel := @sub_rel; sl_res := @sub_res; sl_id := @root_sub_id; sl_comp := @root_sub_comp |}.

(** Another family [G] having the sort. *)
Section Fam.
Context (R : fref n).
Local Notation G := (rfam sig R).
Context (kG : klt sig G) (HG : kl_laws sig ks cs G kG).

Definition fsub (N M : nat) (a : adj term N M) (tm : f_fam G @ restr (f_mask G) n (upd n gi N Bo))
  : f_fam G @ restr (f_mask G) n (upd n gi M Bo) := kG gi _ _ (asub a R) tm.

Lemma fam_rel {N M} (a a' : adj term N M) :
  (forall v : var N, drel lawbase (rapply (adj_raw a) (var_raw v)) (rapply (adj_raw a') (var_raw v))) ->
  forall tm, fsub N M a tm = fsub N M a' tm.
Proof. intros H; apply (asub_rv R kG HG); intros v; apply drel_rv, H. Qed.

Lemma fam_id {N} tm : fsub N N identity tm = tm.
Proof. exact (asub_id sig gi Ht Bo cs ks HA R kG HG tm). Qed.

Lemma fam_comp {N M P'} (a : adj term M P') (b : adj term N M) tm : fsub M P' a (fsub N M b tm) = fsub N P' (compose a b) tm.
Proof. exact (asub_comp sig gi Ht Bo cs ks HA Hv a b G kG HG _ _ _ tm). Qed.

Definition fam_law : FamLaw subst_law (fun k => f_fam G @ restr (f_mask G) n (upd n gi k Bo)) fsub :=
  {| fl_rel := @fam_rel; fl_id := @fam_id; fl_comp := @fam_comp |}.

End Fam.

End NLaws.

(** ** Another family, at its own scopes

    Substitution by [gsub]: the payloads at [Bi]'s scopes, the family's
    other sorts at [KG]'s. *)
Section GFam.
Context {n : nat} (sig : list (fam n)) (gi : nat).
Local Notation Fi := (rfam sig (Own gi)).
Local Notation t := (f_mask Fi).
Context (Ht : Is_true_s (nthb gi t)) (Bi : vec (cnt t n)) (cs : ctors sig 0) (ks : klts sig sig) (HA : kl_all sig ks cs)
  (Hv : kl_vars sig ks cs).
Local Notation kl := (kget sig sig gi ks).
Local Notation Bo := (ext_vec t n Bi (zeros n)).
Local Notation term := (pterm sig gi Bo).
Context (R : fref n).
Local Notation G := (rfam sig R).
Context (kG : klt sig G) (HG : kl_laws sig ks cs G kG) (KG : vec (cnt (f_mask G) n)).
Local Notation V := (ext_vec t n Bi (ext_vec (f_mask G) n KG (zeros n))).

Definition gfsub (N M : nat) (a : adj term N M) (tm : f_fam G @ restr (f_mask G) n (upd n gi N V)) : f_fam G @ restr (f_mask G) n (upd n gi M V) :=
  kG gi _ _ (@gsub _ sig gi Ht Bi cs kl _ _ a R KG) tm.

Lemma gfam_rel {N M} (a a' : adj term N M) :
  (forall v : var N, drel (lawbase (tv sig gi Ht Bo cs) (lsub sig gi Ht Bo cs ks)) (rapply (adj_raw a) (var_raw v)) (rapply (adj_raw a') (var_raw v))) ->
  forall tm, gfsub N M a tm = gfsub N M a' tm.
Proof.
  intros H tm; unfold gfsub, gsub.
  apply (asub_rv_x sig gi Ht Bo cs ks HA G kG HG a a'); intros v; apply (drel_rv sig gi Ht Bo cs ks HA Hv), H.
Qed.

Lemma gfam_id {N} tm : gfsub N N identity tm = tm.
Proof. exact (asub_id_x sig gi Ht Bo cs ks HA G kG HG _ tm). Qed.

Lemma gfam_comp {N M P'} (a : adj term M P') (b : adj term N M) tm : gfsub M P' a (gfsub N M b tm) = gfsub N P' (compose a b) tm.
Proof. exact (asub_comp sig gi Ht Bo cs ks HA Hv a b G kG HG _ _ _ tm). Qed.

Definition gfam_law : FamLaw (subst_law sig gi Ht Bo cs ks HA Hv) (fun k => f_fam G @ restr (f_mask G) n (upd n gi k V)) gfsub :=
  {| fl_rel := @gfam_rel; fl_id := @gfam_id; fl_comp := @gfam_comp |}.

End GFam.

(** [cbn] unfolds [gfsub … a t] (what [subst_on a t] computes to) to the
    family's function along [gsub], as the user writes it, even when the
    function is stuck on [t]. *)
Arguments gfsub n sig gi Ht Bi cs ks R kG KG N M a tm /.

