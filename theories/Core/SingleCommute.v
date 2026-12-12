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
Local Abbreviation Fg := (fnth sig g).
Local Abbreviation t := (f_mask Fg).
Context (Ht : Is_true_s (nthb g t)) (Bo : vec n) (cs : ctors sig 0) (ks : klts sig sig) (HA : kl_all sig ks cs)
  (Hv : kl_vars sig ks cs).
Local Abbreviation kl := (kget sig sig g ks).
Local Abbreviation ag := (ag0 sig g Ht Bo cs kl).
Local Abbreviation dext := (SingleSubst.dext sig g Bo).
Local Abbreviation dstep := (dstep sig g Bo).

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
  exists w', @var_at _ _ o _ _ _ (rsub S xs) Ho cc w = cc L w' /\ var_raw w' = shc (cS o) (dsc_depth _ (cnt (f_mask (fnth sig o)) o) xs) (var_raw w).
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

(** ** A substitution of a sort over any bases *)

(** All sorts but [g] (positions from [p]) shifted, [g] active: the root
    step from [B] to [M]. *)
Fixpoint lex (g : nat) (m p : nat) : vec m -> vec m -> bool :=
  match m with
  | 0 => fun _ _ => true
  | S m => fun B M => ((if Nat.eqb p g then true else Nat.leb (first B) (first M)) && lex g m (S p) (second B) (second M))%bool
  end.

Lemma lex_intro g m : forall p B M, (forall o, o < m -> o + p <> g -> get m o B <= get m o M) -> lex g m p B M = true.
Proof.
  induction m as [|m IH]; intros p B M H; [reflexivity|]; cbn [lex].
  apply andb_true_intro; split.
  - destruct (Nat.eqb_spec p g); [reflexivity|]; apply Nat.leb_le, (H 0); lia.
  - apply IH; intros o Ho Hne; exact (H (S o) ltac:(lia) ltac:(lia)).
Qed.

Fixpoint ramod (g : nat) (t : list bool) (m p : nat) {struct m} :
  forall (B M : vec m), Is_true_s (lex g m p B M) ->
  dsc (restrM t m (amodes g p m)) (cnt t m) (restr t m B) (restr t m M) (restr t m B) (restr t m M).
Proof.
  destruct m as [|m]; intros B M H; [exact tt|].
  cbn [cnt restr restrM lex amodes hd hdm tlm first second] in *; destruct (hd t).
  - exact (pair (match Nat.eqb p g as b
                       return Is_true_s ((if b then true else Nat.leb (first B) (first M)) && lex g m (S p) (second B) (second M))%bool ->
                              sc (if b then Act else Shf) (first B) (first M) (first B) (first M) with
                 | true => fun _ => act ext_here
                 | false => fun H => shf ext_here (Is_true_s_andl _ _ H)
                 end H)
                (ramod g (tl t) m (S p) (second B) (second M) (Is_true_s_andr _ _ H))).
  - exact (ramod g (tl t) m (S p) (second B) (second M) (Is_true_s_andr _ _ H)).
Defined.

Section BRaw.
Context {n : nat} (sig : list (fam n)) (gj : nat).
Local Abbreviation Fj := (fnth sig gj).
Local Abbreviation tj := (f_mask Fj).
Context (Htj : Is_true_s (nthb gj tj)) (Bo : vec n) (cs : ctors sig 0) (kl : klt sig Fj).
Context {N M : nat} (b : adj (pterm sig gj Bo) N M).

(** [b] over bases [B] to [Mb]: its sort's from past [N] to as far past [M]. *)
Definition bok (B Mb : vec n) : bool :=
  (Nat.leb N (get n gj B) && Nat.eqb (get n gj Mb) (get n gj B - N + M) && geb gj tj n 0 Bo (restr tj n Mb))%bool.

Section Step.
Context {B Mb : vec n} (H : Is_true_s (bok B Mb)) {K L : vec (cnt tj n)} (x : kdesc tj (amodes gj 0 n) B Mb K L).

Lemma bok_spec : N <= get n gj B /\ get n gj Mb = get n gj B - N + M /\ geb gj tj n 0 Bo (restr tj n Mb) = true.
Proof.
  pose proof (Is_true_s_elim H) as H0; unfold bok in H0.
  rewrite !Bool.andb_true_iff, Nat.leb_le, Nat.eqb_eq in H0; tauto.
Qed.

Lemma bmode : nthm gj (amodes gj 0 n) = Act.
Proof.
  rewrite nthm_amodes, Nat.add_0_r, Nat.eqb_refl.
  pose proof (gi_lt2 sig gj Htj) as Hl; apply Nat.ltb_lt in Hl; rewrite Hl; reflexivity.
Qed.

Lemma b_K : Is_true_s (Nat.eqb (get _ (cnt tj gj) K) ((dsc_depth _ (cnt tj gj) x + (get n gj B - N)) + N)).
Proof.
  destruct bok_spec as [H1 _]; apply Is_true_s_intro, Nat.eqb_eq.
  rewrite (proj1 (kd_eqs tj x gj (Is_true_s_elim Htj) (gi_lt2 sig gj Htj))); lia.
Qed.

Lemma b_L : Is_true_s (Nat.eqb (get _ (cnt tj gj) L) ((dsc_depth _ (cnt tj gj) x + (get n gj B - N)) + M)).
Proof.
  destruct bok_spec as [H1 [H2 _]]; apply Is_true_s_intro, Nat.eqb_eq.
  rewrite (proj2 (kd_eqs tj x gj (Is_true_s_elim Htj) (gi_lt2 sig gj Htj))), bmode; cbn [mout]; lia.
Qed.

Lemma b_ge : Is_true_s (geb gj tj n 0 Bo L).
Proof.
  destruct bok_spec as [_ [_ H3]]; pose proof (proj1 (geb_spec _ _ _ _ _ _) H3) as G.
  apply Is_true_s_intro, geb_spec; intros o Ho Hto Hne; specialize (G o Ho Hto Hne).
  rewrite get_restr in G by exact Hto.
  rewrite (proj2 (kd_eqs tj x o Hto Ho)), nthm_amodes, Nat.add_0_r; rewrite Nat.add_0_r in Hne.
  apply Nat.eqb_neq in Hne; rewrite Hne; apply Nat.ltb_lt in Ho; rewrite Ho; cbn [mout]; lia.
Qed.

Definition bstep : dstep sig gj Bo N M K L := mkd (mkvext (dsc_depth _ (cnt tj gj) x + (get n gj B - N)) b_K b_L) b_ge.

End Step.

Definition braw (B Mb : vec n) (H : Is_true_s (bok B Mb)) : raw sig gj :=
  mkraw (amodes gj 0 n) B Mb (fun K L x v => amorph sig gj Htj Bo cs kl b K L (bstep H x) v) (only_amodes gj n).

End BRaw.

(** Shifting past [dd], from a cut [dd + e]. *)
Lemma shc_outer c dd e rv : outer (dd + e) rv ->
  outer (dd + e + c) (shc c dd rv) /\ rdown (dd + e + c) (shc c dd rv) = rdown (dd + e) rv.
Proof.
  unfold outer, shc, rdown; destruct rv as [[y|] i]; cbn [v_label v_index]; intros H; [split; [discriminate|reflexivity]|].
  specialize (H eq_refl). destruct (Nat.ltb_spec i dd); [lia|]; cbn [v_label v_index]; split; [intros _; lia|f_equal; lia].
Qed.

Lemma shc_outer' c dd e x y rv : x = dd + e + c -> y = dd + e -> outer y rv ->
  outer x (shc c dd rv) /\ rdown x (shc c dd rv) = rdown y rv.
Proof. intros -> ->; apply shc_outer. Qed.

Lemma shc_not_outer c dd e rv : ~ outer (dd + e) rv -> ~ outer (dd + e + c) (shc c dd rv).
Proof.
  intros H; destruct (not_outer _ _ H) as [El Hl]; destruct rv as [[y|] i]; cbn [v_label v_index] in *; [discriminate|].
  unfold outer, shc; cbn [v_label v_index]; destruct (Nat.ltb_spec i dd); cbn [v_label v_index]; intros X; specialize (X eq_refl); lia.
Qed.

Lemma shc_in' c c' dd dd' e x y rv : c' = c -> dd' = dd -> x = dd + e + c -> y = dd + e -> ~ outer y rv ->
  shc c dd rv = shc c' dd' rv /\ ~ outer x (shc c dd rv).
Proof. intros -> -> -> -> H; split; [reflexivity|apply shc_not_outer, H]. Qed.

Lemma shc_two c1 c2 c d1 d2 d rv : d1 = d -> d2 = d -> c = c1 + c2 -> shc c d rv = shc c1 d1 (shc c2 d2 rv).
Proof. intros -> -> ->; symmetry; apply shc_shc. Qed.

Lemma dstep_eq0 {n} {sig : list (fam n)} {gi Bo Kx L0 K L} (d1 d2 : dstep sig gi Bo Kx L0 K L) : vd (de d1) = vd (de d2) -> d1 = d2.
Proof. destruct d1 as [[v1 a1 b1] g1], d2 as [[v2 a2 b2] g2]; cbn; intros ->; reflexivity. Qed.

(** [a] lifted past [d] binders. *)
Fixpoint liftn {T : nat -> Type} (d : nat) {N M} (a : adj T N M) : adj T (d + N) (d + M) :=
  match d with 0 => a | S d => lift (liftn d a) end.

Section LiftN.
Context {n : nat} (sig : list (fam n)) (gi : nat).
Local Abbreviation Fi := (fnth sig gi).
Local Abbreviation t := (f_mask Fi).
Context (Ht : Is_true_s (nthb gi t)) (cs : ctors sig 0) (ks : klts sig sig) (HA : kl_all sig ks cs) (Hv : kl_vars sig ks cs).
Local Abbreviation kl := (kget sig sig gi ks).

Section Bo.
Context (Bo : vec n).
Local Abbreviation dstep := (dstep sig gi Bo).
Local Abbreviation dext := (SingleSubst.dext sig gi Bo).
Local Abbreviation pres := (pres sig gi Ht Bo kl).
Local Abbreviation vres := (vres sig gi cs).
Local Abbreviation amorph := (amorph sig gi Ht Bo cs kl).
Local Abbreviation apres_ext := (apres_ext sig gi Ht Bo cs ks HA).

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
  - cbn [liftn]; change (0 + N) with N in d2; change (0 + M) with M in d2; rewrite (dstep_eq0 d1 d2 E); reflexivity.
  - cbn [liftn].
    transitivity (amorph (liftn d b) K L (dlift d2) v).
    + apply IH; unfold dlift; cbn [de vd]; match goal with |- _ = _ + S ?x => match type of E with _ = _ + ?y => change x with y end end; lia.
    + exact (gtop_lift2 _ _ dstep dext _ vres pres apres_ext (liftn d b) (dlift d2) d2 eq_refl (fun u m => eq_refl) v).
Qed.

End Bo.
End LiftN.

(** ** Substituting [a] for [gi], then [b] for [gj] *)
Section Comm.
Context {n : nat} (sig : list (fam n)) (gi gj : nat).
Local Abbreviation Fi := (fnth sig gi).
Local Abbreviation ti := (f_mask Fi).
Local Abbreviation Fj := (fnth sig gj).
Local Abbreviation tj := (f_mask Fj).
Context (Hti : Is_true_s (nthb gi ti)) (Htj : Is_true_s (nthb gj tj)) (Hij : gi <> gj) (Hfr : nthb gi tj = false).
Context (cs : ctors sig 0) (ks : klts sig sig) (HA : kl_all sig ks cs) (Hv : kl_vars sig ks cs).
Local Abbreviation kli := (kget sig sig gi ks).
Local Abbreviation klj := (kget sig sig gj ks).

(** [b]'s payloads at [Bb]; [a]'s at [Ba], and at [Ba'] once [b] is
    applied to them: as far past [M] in [gj] as [Ba] is past [N], past
    [Ba] elsewhere. *)
Context (Bb Ba Ba' : vec n) {N M : nat} (b : adj (pterm sig gj Bb) N M).
Context (Hn : N <= get n gj Ba) (Hj : get n gj Ba' = get n gj Ba - N + M)
  (Hle : forall o, o <> gj -> get n o Ba <= get n o Ba')
  (Hbb : forall o, nthb o tj = true -> o <> gj -> get n o Bb <= get n o Ba).

Lemma bok_k k : Is_true_s (bok sig gj Bb (N := N) (M := M) (upd n gi k Ba) (upd n gi k Ba')).
Proof.
  apply Is_true_s_intro; unfold bok; rewrite !Bool.andb_true_iff, Nat.leb_le, Nat.eqb_eq, !get_upd.
  assert (E : Nat.eqb gj gi = false) by (apply Nat.eqb_neq; auto); rewrite E.
  split; [split; [exact Hn|exact Hj]|].
  apply geb_spec; intros o Ho Hto Hne; rewrite Nat.add_0_r in Hne; rewrite get_restr, get_upd by exact Hto.
  destruct (Nat.eqb_spec o gi) as [->|Hoi]; [rewrite Hfr in Hto; discriminate|].
  pose proof (Hbb o Hto Hne); pose proof (Hle o Hne); lia.
Qed.

Lemma lex_k k : Is_true_s (lex gj n 0 (upd n gi k Ba) (upd n gi k Ba')).
Proof.
  apply Is_true_s_intro, lex_intro; intros o Ho Hne; rewrite Nat.add_0_r in Hne; rewrite !get_upd.
  destruct (Nat.eqb o gi); [lia|exact (Hle o Hne)].
Qed.

Definition braw_k (k : nat) : raw sig gj := braw sig gj Htj Bb cs klj b (upd n gi k Ba) (upd n gi k Ba') (bok_k k).

(** [b] on a payload of [a]. *)
Definition bmap (k : nat) (u : pterm sig gi Ba k) : pterm sig gi Ba' k :=
  kli gj _ _ (rsub (braw_k k) (ramod gj ti n 0 (upd n gi k Ba) (upd n gi k Ba') (lex_k k))) u.

Local Abbreviation ag Bx := (ag0 sig gi Hti Bx cs kli).
Local Abbreviation dext Bx := (SingleSubst.dext sig gi Bx).
Local Abbreviation dstep Bx := (dstep sig gi Bx).
Local Abbreviation arawb := (araw sig gj Htj Bb cs klj b).

Lemma braw_mode_o k o : o <> gj -> nthm o (rS (braw_k k)) = (if Nat.ltb o n then Shf else Pas).
Proof. intros Hne; cbn [braw_k braw rS]; rewrite nthm_amodes, Nat.add_0_r; apply Nat.eqb_neq in Hne; rewrite Hne; reflexivity. Qed.

Lemma comm_gen m : forall ρ, nnest ρ < m -> forall Kx Mx s L01 L02 HL01 HL02 Hx Hx' K Lm Lm' L
    (d1 : dstep Ba Kx L01 K Lm) (xg : kdesc ti (actat gj) (upd n gj N Bb) (upd n gj M Bb) Lm L)
    (d2 : dstep Ba' Kx L02 Lm' L) v w,
  var_raw v = var_raw w -> vd (dext Ba _ _ _ _ d1) = vd (dext Ba' _ _ _ _ d2) ->
  kli gj Lm L (rsub arawb xg) (ag Ba ρ Kx Mx s L01 HL01 Hx K Lm d1 v) = ag Ba' (nmap (pmapf bmap) ρ) Kx Mx s L02 HL02 Hx' Lm' L d2 w.
Proof.
  induction m as [|m IH]; intros ρ Hnn Kx Mx s L01 L02 HL01 HL02 Hx Hx' K Lm Lm' L d1 xg d2 v w Er Dd; [lia|].
  pose proof (Is_true_s_elim Hx) as Hx0.
  pose proof (Is_true_s_elim Hti) as Hgi; pose proof (gi_lt2 sig gi Hti) as Hgin; apply Nat.ltb_lt in Hgin as Hgin'.
  pose proof (Is_true_s_elim Htj) as Hgj; pose proof (gi_lt2 sig gj Htj) as Hgjn; apply Nat.ltb_lt in Hgjn as Hgjn'.
  (* [b] leaves a variable of [gi] alone *)
  assert (Bv : forall (w0 : var (get _ (cnt ti gi) Lm)) (H1 : Is_true_s (wf_var (get _ (cnt ti gi) L) (var_raw w0))),
             kli gj Lm L (rsub arawb xg) (cg sig cs gi Lm w0) = cg sig cs gi L (mk_var (var_raw w0) H1)).
  { intros w0 H1; rewrite (kl_var_o sig cs ks Hv _ Hti).
    destruct (asub_var_o sig gj Htj Bb cs ks b xg Hti (cg sig cs gi) w0 Hij) as (w1 & E1 & R1).
    rewrite E1; f_equal; apply var_eq; exact R1. }
  destruct (option_cases (v_label (var_raw v))) as [[y El]|El];
    [|destruct (lt_dec (v_index (var_raw v)) (vd (dext Ba _ _ _ _ d1))) as [Hi|Hi]].
  2: { pose proof (W_inner (dext Ba _ _ _ _ d1) _ El Hi) as H.
       assert (H' : Is_true_s (wf_var (get _ (cnt ti gi) L) (var_raw w))).
       { rewrite <- Er. apply (W_inner (dext Ba' _ _ _ _ d2)); [exact El|rewrite <- Dd; exact Hi]. }
       rewrite (ag_inner sig gi Hti Ba cs ks _ _ _ _ _ _ _ d1 v H El Hi).
       assert (El2 : v_label (var_raw w) = None) by (rewrite <- Er; exact El).
       assert (Hi2 : v_index (var_raw w) < vd (dext Ba' _ _ _ _ d2)) by (rewrite <- Er, <- Dd; exact Hi).
       rewrite (ag_inner sig gi Hti Ba' cs ks _ _ _ _ _ _ _ d2 w H' El2 Hi2).
       assert (H'' : Is_true_s (wf_var (get _ (cnt ti gi) L) (var_raw v))) by (rewrite Er; exact H').
       unfold SingleSubst.vres; rewrite (Bv (mk_var (var_raw v) H) H''); f_equal; apply var_eq; exact Er. }
  all: assert (Hr1 : outer (vd (dext Ba _ _ _ _ d1)) (var_raw v)) by (unfold outer; intros; first [lia|congruence]).
  all: assert (Hr2 : outer (vd (dext Ba' _ _ _ _ d2)) (var_raw w)) by (rewrite <- Er, <- Dd; exact Hr1).
  all: assert (Ed : rdown (vd (dext Ba' _ _ _ _ d2)) (var_raw w) = rdown (vd (dext Ba _ _ _ _ d1)) (var_raw v)) by (rewrite Er, Dd; reflexivity).
  all: pose proof (outer_down_wf (dext Ba _ _ _ _ d1) v Hr1) as Hv'.
  all: pose proof (napply_nmap (pmapf bmap) ρ (rdown (vd (dext Ba' _ _ _ _ d2)) (var_raw w))) as En; rewrite Ed in En.
  all: destruct (napply ρ (rdown (vd (dext Ba _ _ _ _ d1)) (var_raw v))) as [w'|[u ρ']] eqn:E; cbn [resmap] in En; rewrite <- Ed in En.
  1,3: assert (H : Is_true_s (wf_var (get _ (cnt ti gi) Lm) (rup (s + vd (dext Ba _ _ _ _ d1)) w')))
         by (apply Is_true_s_intro, (pay_var_wf ρ Kx Mx s L01 (dext Ba _ _ _ _ d1) (rdown (vd (dext Ba _ _ _ _ d1)) (var_raw v)) w' Hx0);
             [apply Nat.eqb_eq, Is_true_s_elim, HL01|exact Hv'|exact E]);
       assert (H' : Is_true_s (wf_var (get _ (cnt ti gi) L) (rup (s + vd (dext Ba' _ _ _ _ d2)) w')))
         by (apply Is_true_s_intro, (pay_var_wf (nmap (pmapf bmap) ρ) Kx Mx s L02 (dext Ba' _ _ _ _ d2) (rdown (vd (dext Ba' _ _ _ _ d2)) (var_raw w)) w');
             [rewrite aok_nmap; exact Hx0|apply Nat.eqb_eq, Is_true_s_elim, HL02|exact (outer_down_wf (dext Ba' _ _ _ _ d2) w Hr2)|exact En]);
       rewrite (ag_var sig gi Hti Ba cs ks HA _ _ _ _ _ _ _ d1 v w' H Hr1 E);
       rewrite (ag_var sig gi Hti Ba' cs ks HA _ _ _ _ _ _ _ d2 w w' H' Hr2 En);
       assert (H'' : Is_true_s (wf_var (get _ (cnt ti gi) L) (rup (s + vd (dext Ba _ _ _ _ d1)) w'))) by (rewrite Dd; exact H');
       unfold SingleSubst.vres; rewrite (Bv (mk_var _ H) H''); f_equal; apply var_eq; cbn [var_raw]; rewrite Dd; reflexivity.
  all: pose proof (napply_depth_aok _ _ _ _ _ _ Hx0 E) as Hdep.
  all: assert (Hρ : Is_true_s (aok (projT1 u) Mx ρ')) by (apply Is_true_s_intro, (pay_payload_ok ρ Kx Mx _ u ρ' Hx0 Hv' E)).
  all: assert (Hρ'' : Is_true_s (aok (projT1 u) Mx (nmap (pmapf bmap) ρ'))) by (apply Is_true_s_intro; rewrite aok_nmap; exact (Is_true_s_elim Hρ)).
  all: pose proof (W_HL Mx s (dext Ba' _ _ _ _ d2) HL02) as HL2; pose proof (W_HL Mx s (dext Ba _ _ _ _ d1) HL01) as HL1.
  all: rewrite (ag_pay sig gi Hti Ba cs ks HA _ _ _ _ _ _ _ d1 v u ρ' HL1 Hρ Hr1 E).
  all: rewrite (ag_pay sig gi Hti Ba' cs ks HA _ _ _ _ _ _ _ d2 w (pmapf bmap u) (nmap (pmapf bmap) ρ') HL2 Hρ'' Hr2 En).
  all: unfold SingleSubst.pres; cbn [projT1 projT2 pmapf]; unfold bmap.
  all: assert (HL1' : Is_true_s (Nat.eqb (get _ (cnt ti gi) Lm) ((s + vd (dext Ba' _ _ _ _ d2)) + Mx))) by (rewrite <- Dd; exact HL1).
  all: rewrite (ag_s_eq sig gi Hti Ba cs ks ρ' (projT1 u) Mx _ (s + vd (dext Ba _ _ _ _ d1)) (s + vd (dext Ba' _ _ _ _ d2)) ltac:(rewrite Dd; reflexivity) HL1 HL1').
  all: set (m1 := ag Ba ρ' (projT1 u) Mx (s + vd (dext Ba' _ _ _ _ d2)) (get _ (cnt ti gi) Lm) HL1' Hρ).
  all: set (m2 := ag Ba' (nmap (pmapf bmap) ρ') (projT1 u) Mx (s + vd (dext Ba' _ _ _ _ d2)) (get _ (cnt ti gi) L) HL2 Hρ'').
  all: refine (kl_sq _ _ _ _ _ (kl_all_get sig ks cs HA gi) gi gj gj gi
                 (sraw (nsub sig gi Hti Ba (projT1 u) (dge d1) m1)) arawb (braw_k (projT1 u)) (sraw (nsub sig gi Hti Ba' (projT1 u) (dge d2) m2))
                 _ _ _ _ _ _ _ _ _ _).
  all: intros o Ho Hb K'' Lm'' Lm''' L'' yf yg yf' yg' v0.
  all: cbn [sraw rS rB rM SingleSubst.nsub sS sB sM] in yf, yg'; cbn [braw_k braw rS rB rM] in yf'; cbn [SingleSubst.araw rS rB rM] in yg.
  all: pose proof (f_mask_lt _ _ (Is_true_s_elim Hb)) as Hon; apply Nat.ltb_lt in Hon as Hon'.
  all: destruct (Nat.eq_dec o gi) as [->|Hoi].
  (* the sort of [a]: the induction hypothesis *)
  1,3: rewrite (nsub_var_gi sig gi Hti Ba (dge d1));
       assert (Hm : isact (nthm gi (sS (rsub (braw_k (projT1 u)) yf'))) = false)
         by (cbn [rsub sS]; rewrite braw_mode_o, Hgin' by exact Hij; reflexivity);
       destruct (at_var_ren sig (rsub (braw_k (projT1 u)) yf') Hb (cg sig cs gi) v0 Hm) as (w1 & E1 & R1);
       rewrite E1, (kl_var_o sig cs ks Hv _ Hti), (nsub_var_gi sig gi Hti Ba' (dge d2));
       assert (Ngij : Nat.eqb gi gj = false) by (apply Nat.eqb_neq; exact Hij);
       apply (IH ρ'); [lia| |];
       [ rewrite R1; cbn [rsub sS sB sM braw_k braw rS rB rM]; rewrite nthm_amodes, Nat.add_0_r, Ngij, Hgin', !get_upd, Nat.eqb_refl, Hgin', Nat.sub_diag, shc_0; reflexivity
       | cbn [SingleSubst.dext de pay_step vd];
         destruct (kd_eqs _ yf gi Hgi Hgin) as [F1 _]; destruct (kd_eqs _ yf' gi Hgi Hgin) as [P1 P2]; destruct (kd_eqs _ yg' gi Hgi Hgin) as [G1 _];
         rewrite nthm_amodes, Nat.add_0_r, Ngij, Hgin' in P2; cbn [mout] in P2; rewrite !get_upd, Nat.eqb_refl, Hgin' in F1, P1, P2, G1; lia ].
  (* the other sorts: facts about the steps *)
  all: assert (Ngi : Nat.eqb o gi = false) by (apply Nat.eqb_neq; exact Hoi).
  all: pose proof (Is_true_s_elim Hb) as Hbo.
  all: destruct (kd_eqs _ yf o Hbo Hon) as [F1 F2]; destruct (kd_eqs _ yf' o Hbo Hon) as [P1 P2];
       destruct (kd_eqs _ yg' o Hbo Hon) as [G1 _]; destruct (kd_eqs _ yg o Hbo Hon) as [Y1 _];
       destruct (kd_eqs _ xg o Ho Hon) as [X1 X2].
  all: rewrite nthm_amodes, Nat.add_0_r, Ngi, Hon' in F2; cbn [mout] in F2; rewrite get_ext_vec, Ho in F2.
  all: rewrite !get_upd, Ngi in F1, P1, P2; rewrite (get_upd n gi o (projT1 u) Ba'), Ngi in G1.
  all: pose proof (proj1 (geb_spec _ _ _ _ _ _) (Is_true_s_elim (dge d2)) o Hon Ho ltac:(lia)) as Q2.
  all: pose proof (proj1 (geb_spec _ _ _ _ _ _) (Is_true_s_elim (dge d1)) o Hon Ho ltac:(lia)) as Q1.
  all: destruct (nsub_var_o sig gi Hti Ba (dge d1) m1 yf Hb (cg sig cs o) v0 Hoi Ho) as (w1 & E1 & R1).
  all: rewrite E1, (kl_var_o sig cs ks Hv _ Hb).
  all: destruct (Nat.eq_dec o gj) as [->|Hoj].
  (* the sort of [b]: its morphism, then the shift *)
  1,3: rewrite (asub_var_gi sig gj Htj Bb cs ks);
       rewrite (at_var_act sig (rsub (braw_k (projT1 u)) yf') Hb (cg sig cs gj) v0)
         by (cbn [rsub sS braw_k braw rS]; exact (bmode sig gj Htj));
       cbn [rsub sp sx braw_k braw rp]; symmetry;
       rewrite nthm_amodes, Nat.add_0_r, Nat.eqb_refl, Hgjn' in P2; cbn [mout] in P2; rewrite get_upd, Ngi in P2;
       rewrite nthm_actat, Nat.eqb_refl in X2; cbn [mout] in X2; rewrite !get_upd, Nat.eqb_refl, Hgjn' in X1, X2, Y1;
       refine (shift_gen sig gj Htj Bb cs ks HA Hv (sraw (nsub sig gi Hti Ba' (projT1 u) (dge d2) m2)) _ _ _
                 (S (nnest (radj_n (adj_raw b)))) (radj_n (adj_raw b)) ltac:(lia) N M 0 0 M M top_HL top_HL (top_aok b)
                 Lm'' K'' Lm''' L'' (top_step sig gj Htj Bb yg) (bstep sig gj Htj Bb (bok_k (projT1 u)) yf') yg' w1 v0 _ _ _ _);
       [ intros o' Ho'; cbn [sraw rS SingleSubst.nsub sS]; rewrite nthm_amodes, Nat.add_0_r;
         destruct (Nat.eqb_spec o' gi) as [->|_]; [rewrite Hfr in Ho'; discriminate|destruct (Nat.ltb o' n); reflexivity]
       | intros o' Ho' _; cbn [sraw rB rM SingleSubst.nsub sB sM]; rewrite get_ext_vec;
         destruct (nthb o' ti) eqn:Eo'; [|lia];
         destruct (Nat.eqb_spec o' gi) as [->|Hne']; [rewrite Hfr in Ho'; discriminate|];
         rewrite get_upd; apply Nat.eqb_neq in Hne' as Hne''; rewrite Hne'';
         exact (proj1 (geb_spec _ _ _ _ _ _) (Is_true_s_elim (dge d2)) o' (f_mask_lt _ _ Ho') Eo' ltac:(lia))
       | intros o' Ho' Hne'; cbn [sraw rB SingleSubst.nsub sB]; rewrite get_upd;
         destruct (Nat.eqb_spec o' gi) as [->|_]; [rewrite Hfr in Ho'; discriminate|];
         pose proof (Hbb o' Ho' Hne'); pose proof (Hle o' Hne'); lia
       | cbn [SingleSubst.dext de top_step bstep vd]; unfold cS; cbn [sraw rS rB rM SingleSubst.nsub sS sB sM];
         rewrite nthm_amodes, Nat.add_0_r, Ngi, Hgjn', get_ext_vec, Ho, !get_upd, Ngi; lia
       | cbn [SingleSubst.dext de bstep vd sraw rS rB rM SingleSubst.nsub sS sB sM]; rewrite get_upd, Ngi; lia
       | intros Hw; rewrite R1; cbn [SingleSubst.dext de top_step bstep vd] in Hw |- *; rewrite get_upd, Ngi in Hw |- *;
         eapply (shc_outer' _ _ (get n gj Ba - N)); [lia|lia|exact Hw]
       | intros Hw; rewrite R1; cbn [SingleSubst.dext de top_step bstep vd] in Hw |- *; rewrite get_upd, Ngi in Hw; unfold cS;
         cbn [sraw rS rB rM SingleSubst.nsub sS sB sM]; rewrite nthm_amodes, Nat.add_0_r, Ngi, Hgjn', get_ext_vec, Ho, !get_upd, Ngi;
         refine (shc_in' _ _ _ _ (get n gj Ba - N) _ _ _ _ _ _ _ Hw); [pose proof Hj; pose proof Hn; lia|match goal with |- ?a = ?c => match type of G1 with _ = ?b + _ => match type of F1 with _ = ?d + _ => change (b = d) end end end;
          pose proof (eq_trans (eq_sym G1) P2) as Z1; pose proof (eq_trans (eq_sym F1) P1) as Z2;
          match type of Z1 with _ = ?e + _ => match type of Z2 with ?f + ?g = _ + ?h => change (f + g = e + h) in Z2 end end; lia
         | pose proof (eq_trans (eq_sym Y1) F2) as Z3;
           match goal with |- _ = _ + ?e + ?c => match type of Z3 with ?a' + _ = ?d' + _ => change (a' = d' + e + c) end end; lia
         | pose proof (eq_trans (eq_sym F1) P1) as Z4;
           match goal with |- _ + ?e = _ + ?e => match type of Z4 with ?d' + _ = ?a' + _ => change (a' + e = d' + e) end end; lia ] ].
  (* the remaining sorts: shifts, which compose *)
  all: destruct (asub_var_o sig gj Htj Bb cs ks b yg Hb (cg sig cs o) w1 Hoj) as (w2 & E2 & R2); rewrite E2.
  all: assert (Ngj : Nat.eqb o gj = false) by (apply Nat.eqb_neq; exact Hoj).
  all: assert (Hm' : isact (nthm o (sS (rsub (braw_k (projT1 u)) yf'))) = false)
         by (cbn [rsub sS]; rewrite braw_mode_o, Hon' by exact Hoj; reflexivity).
  all: destruct (at_var_ren sig (rsub (braw_k (projT1 u)) yf') Hb (cg sig cs o) v0 Hm') as (w3 & E3 & R3).
  all: rewrite E3, (kl_var_o sig cs ks Hv _ Hb).
  all: destruct (nsub_var_o sig gi Hti Ba' (dge d2) m2 yg' Hb (cg sig cs o) w3 Hoi Ho) as (w4 & E4 & R4); rewrite E4.
  all: f_equal; apply var_eq; rewrite R2, R1, R4, R3.
  all: cbn [rsub sS sB sM sx braw_k braw rS rB rM]; rewrite nthm_amodes, Nat.add_0_r, Ngj, Hon', !get_upd, Ngi.
  all: rewrite nthm_actat, Ngj in X2; cbn [mout] in X2; rewrite !get_upd, Ngj in X1, X2.
  all: rewrite nthm_amodes, Nat.add_0_r, Ngj, Hon' in P2; cbn [mout] in P2; rewrite get_upd, Ngi in P2.
  all: pose proof (Hle o Hoj); apply shc_two;
       [ pose proof (eq_trans (eq_sym G1) P2) as Z1; pose proof (eq_trans (eq_sym F1) P1) as Z2;
         match type of Z1 with ?a + _ = ?d1 + _ => match type of Z2 with ?b + _ = ?d2 + _ =>
           change (a = b); change d2 with d1 in Z2 end end; lia
       | pose proof (eq_trans (eq_sym F1) P1) as Z2; match type of Z2 with ?b + _ = ?a + _ => change (a = b) end; lia
       | lia ].
Qed.

(** Substituting [a] for [gi] then [b] for [gj] is substituting [b],
    then [a] with [b] on its payloads. *)
Theorem asub_commute (F : fam n) (k : klt sig F) (HF : kl_laws sig ks cs F k) {Na Ma} (a : adj (pterm sig gi Ba) Na Ma) {K Lm Lm' L}
    (x1 : kdesc (f_mask F) (actat gi) (upd n gi Na Ba) (upd n gi Ma Ba) K Lm)
    (x2 : kdesc (f_mask F) (actat gj) (upd n gj N Bb) (upd n gj M Bb) Lm L)
    (x3 : kdesc (f_mask F) (actat gj) (upd n gj N Bb) (upd n gj M Bb) K Lm')
    (x4 : kdesc (f_mask F) (actat gi) (upd n gi Na Ba') (upd n gi Ma Ba') Lm' L) tm :
  k gj Lm L (rsub arawb x2) (k gi K Lm (rsub (araw sig gi Hti Ba cs kli a) x1) tm)
  = k gi Lm' L (rsub (araw sig gi Hti Ba' cs kli (pmap bmap a)) x4) (k gj K Lm' (rsub arawb x3) tm).
Proof.
  refine (kl_sq _ _ _ _ _ HF gi gj gj gi (araw sig gi Hti Ba cs kli a) arawb arawb (araw sig gi Hti Ba' cs kli (pmap bmap a))
            _ K Lm Lm' L x1 x2 x3 x4 tm).
  intros o Ho Hb K' Lm1 Lm2 L1 y1 y2 y3 y4 v.
  pose proof (f_mask_lt _ _ (Is_true_s_elim Hb)) as Hon; pose proof (Is_true_s_elim Hb) as Hbo.
  destruct (Nat.eq_dec o gi) as [->|Hoi].
  - rewrite (asub_var_gi sig gi Hti Ba cs ks a y1).
    destruct (asub_var_o sig gj Htj Bb cs ks b y3 Hb (cg sig cs gi) v Hij) as (w & Ew & Rw).
    rewrite Ew, (kl_var_o sig cs ks Hv _ Hti), (asub_var_gi sig gi Hti Ba' cs ks (pmap bmap a) y4).
    refine (comm_gen (S (nnest (radj_n (adj_raw a)))) (radj_n (adj_raw a)) ltac:(lia) Na Ma 0 Ma Ma top_HL top_HL (top_aok a) (top_aok (pmap bmap a))
              K' Lm1 Lm2 L1 (top_step sig gi Hti Ba y1) y2 (top_step sig gi Hti Ba' y4) v w (eq_sym Rw) _).
    cbn [SingleSubst.dext de top_step vd].
    destruct (kd_eqs _ y1 gi Hbo Hon) as [A1 _]; destruct (kd_eqs _ y4 gi Hbo Hon) as [A4 _]; destruct (kd_eqs _ y3 gi Hbo Hon) as [A3 A3'].
    cbn [araw rS rB rM] in A1, A4, A3, A3'; rewrite nthm_actat in A3'.
    assert (Ngij : Nat.eqb gi gj = false) by (apply Nat.eqb_neq; exact Hij); rewrite Ngij in A3'; cbn [mout] in A3'.
    rewrite !(get_gi sig gi Hti) in A1, A4.
    pose proof (eq_trans A3 (eq_sym A3')) as Z.
    match goal with |- ?d1 = ?d4 => match type of A1 with _ = ?e1 + _ => match type of A4 with _ = ?e4 + _ =>
      change (e1 = e4) end end end; lia.
  - destruct (Nat.eq_dec o gj) as [->|Hoj].
    + destruct (asub_var_o sig gi Hti Ba cs ks a y1 Hb (cg sig cs gj) v (fun E => Hij (eq_sym E))) as (w & Ew & Rw).
      rewrite Ew, (kl_var_o sig cs ks Hv _ Htj), (asub_var_gi sig gj Htj Bb cs ks b y2).
      rewrite (asub_var_gi sig gj Htj Bb cs ks b y3).
      assert (Hpas : allpas (n := n) (f_mask (fnth sig gj)) (actat gi)).
      { intros j _ Hj'; rewrite nthm_actat; destruct (Nat.eqb_spec j gi) as [->|]; [rewrite Hfr in Hj'; discriminate|reflexivity]. }
      pose proof (allpas_eq y1 Hpas) as E1; pose proof (allpas_eq y4 Hpas) as E4; subst Lm1 Lm2.
      rewrite (kl_id _ _ _ _ _ (kl_all_get sig ks cs HA gj) gi (araw sig gi Hti Ba' cs kli (pmap bmap a)) L1 y4 Hpas).
      assert (Ey : y2 = y3) by apply dsc_unique. subst y3.
      assert (Evw : w = v) by (apply var_eq; exact Rw). subst w; reflexivity.
    + destruct (asub_var_o sig gi Hti Ba cs ks a y1 Hb (cg sig cs o) v Hoi) as (w1 & E1 & R1).
      rewrite E1, (kl_var_o sig cs ks Hv _ Hb).
      destruct (asub_var_o sig gj Htj Bb cs ks b y2 Hb (cg sig cs o) w1 Hoj) as (w2 & E2 & R2).
      destruct (asub_var_o sig gj Htj Bb cs ks b y3 Hb (cg sig cs o) v Hoj) as (w3 & E3 & R3).
      rewrite E2, E3, (kl_var_o sig cs ks Hv _ Hb).
      destruct (asub_var_o sig gi Hti Ba' cs ks (pmap bmap a) y4 Hb (cg sig cs o) w3 Hoi) as (w4 & E4 & R4).
      rewrite E4; f_equal; apply var_eq; rewrite R2, R1, R4, R3; reflexivity.
Qed.

(** When [a]'s payloads are at [b]'s scope in [gj], and [b] changes no
    other: [b] on a payload is [b]'s substitution. *)
Lemma bmap_asub (HN : get n gj Ba = N) (Hsame : forall o, o <> gj -> get n o Ba' = get n o Ba) k u
    (x : kdesc ti (actat gj) (upd n gj N Bb) (upd n gj M Bb) (restr ti n (upd n gi k Ba)) (restr ti n (upd n gi k Ba'))) :
  bmap k u = kli gj _ _ (rsub arawb x) u.
Proof.
  unfold bmap; apply (kl_eq sig ks cs HA (kl_all_get sig ks cs HA gi)).
  intros o Ho Hb K' Lm y1 y2 v.
  pose proof (f_mask_lt _ _ (Is_true_s_elim Hb)) as Hon; pose proof (Is_true_s_elim Hb) as Hbo.
  assert (Ngij : Nat.eqb gj gi = false) by (apply Nat.eqb_neq; auto).
  destruct (Nat.eq_dec o gj) as [->|Hoj].
  - rewrite (at_var_act sig (rsub (braw_k k) y1) Hb (cg sig cs gj) v) by (cbn [rsub sS braw_k braw rS]; exact (bmode sig gj Htj)).
    rewrite (asub_var_gi sig gj Htj Bb cs ks b y2).
    cbn [rsub sp sx braw_k braw rp].
    rewrite (dstep_eq0 (bstep sig gj Htj Bb (bok_k k) y1) (top_step sig gj Htj Bb y2)); [reflexivity|].
    cbn [bstep top_step de vd].
    rewrite get_upd, Ngij, HN, Nat.sub_diag, Nat.add_0_r.
    apply (kd_depth_eq _ y1 y2 gj Hbo Hon); cbn [braw_k braw araw rB]; rewrite !get_upd, Ngij, Nat.eqb_refl.
    apply Nat.ltb_lt in Hon; rewrite Hon; exact HN.
  - assert (Hm : isact (nthm o (sS (rsub (braw_k k) y1))) = false)
      by (cbn [rsub sS braw_k braw rS]; rewrite nthm_amodes, Nat.add_0_r; apply Nat.eqb_neq in Hoj; rewrite Hoj; destruct (Nat.ltb o n); reflexivity).
    destruct (at_var_ren sig (rsub (braw_k k) y1) Hb (cg sig cs o) v Hm) as (w1 & E1 & R1).
    destruct (asub_var_o sig gj Htj Bb cs ks b y2 Hb (cg sig cs o) v Hoj) as (w2 & E2 & R2).
    rewrite E1, E2; f_equal; apply var_eq; rewrite R1, R2.
    cbn [rsub sS sB sM braw_k braw rS rB rM]; rewrite nthm_amodes, Nat.add_0_r.
    apply Nat.eqb_neq in Hoj as Hoj'; rewrite Hoj'.
    destruct (Nat.ltb o n); [|reflexivity].
    rewrite !get_upd; destruct (Nat.eqb o gi); [rewrite Nat.sub_diag, shc_0; reflexivity|].
    rewrite (Hsame o Hoj), Nat.sub_diag, shc_0; reflexivity.
Qed.

(** When [a]'s payloads are [d] past [b]'s scope in [gj]: [b] on a
    payload is [b] lifted [d] times. *)
Lemma bmap_liftn d (HN : get n gj Ba = d + N) (Hsame : forall o, o <> gj -> get n o Ba' = get n o Ba) k u
    (x : kdesc ti (actat gj) (upd n gj (d + N) Bb) (upd n gj (d + M) Bb) (restr ti n (upd n gi k Ba)) (restr ti n (upd n gi k Ba'))) :
  bmap k u = kli gj _ _ (rsub (araw sig gj Htj Bb cs klj (liftn d b)) x) u.
Proof.
  unfold bmap; apply (kl_eq sig ks cs HA (kl_all_get sig ks cs HA gi)).
  intros o Ho Hb K' Lm y1 y2 v.
  pose proof (f_mask_lt _ _ (Is_true_s_elim Hb)) as Hon; pose proof (Is_true_s_elim Hb) as Hbo.
  assert (Ngij : Nat.eqb gj gi = false) by (apply Nat.eqb_neq; auto).
  destruct (Nat.eq_dec o gj) as [->|Hoj].
  - rewrite (at_var_act sig (rsub (braw_k k) y1) Hb (cg sig cs gj) v) by (cbn [rsub sS braw_k braw rS]; exact (bmode sig gj Htj)).
    rewrite (asub_var_gi sig gj Htj Bb cs ks (liftn d b) y2).
    cbn [rsub sp sx braw_k braw rp].
    apply (amorph_liftn sig gj Htj cs ks HA Bb d); cbn [bstep top_step de vd].
    rewrite get_upd, Ngij, HN.
    pose proof (kd_depth_eq _ y1 y2 gj Hbo Hon) as Ed.
    cbn [braw_k braw araw rB] in Ed; rewrite !get_upd, Ngij, Nat.eqb_refl in Ed.
    apply Nat.ltb_lt in Hon as Hon'; rewrite Hon' in Ed. specialize (Ed HN).
    match type of Ed with ?x = ?y => match goal with |- ?x' + _ = _ + ?y' => change x' with x; change y' with y end end.
    lia.
  - assert (Hm : isact (nthm o (sS (rsub (braw_k k) y1))) = false)
      by (cbn [rsub sS braw_k braw rS]; rewrite nthm_amodes, Nat.add_0_r; apply Nat.eqb_neq in Hoj; rewrite Hoj; destruct (Nat.ltb o n); reflexivity).
    destruct (at_var_ren sig (rsub (braw_k k) y1) Hb (cg sig cs o) v Hm) as (w1 & E1 & R1).
    destruct (asub_var_o sig gj Htj Bb cs ks (liftn d b) y2 Hb (cg sig cs o) v Hoj) as (w2 & E2 & R2).
    rewrite E1, E2; f_equal; apply var_eq; rewrite R1, R2.
    cbn [rsub sS sB sM braw_k braw rS rB rM]; rewrite nthm_amodes, Nat.add_0_r.
    apply Nat.eqb_neq in Hoj as Hoj'; rewrite Hoj'.
    destruct (Nat.ltb o n); [|reflexivity].
    rewrite !get_upd; destruct (Nat.eqb o gi); [rewrite Nat.sub_diag, shc_0; reflexivity|].
    rewrite (Hsame o Hoj), Nat.sub_diag, shc_0; reflexivity.
Qed.

(** When neither sort's payloads have the other's sort: the two
    substitutions swap, neither changing the other's payloads. *)
Theorem asub_swap (Hfr' : nthb gj ti = false) (F : fam n) (k : klt sig F) (HF : kl_laws sig ks cs F k) {Na Ma}
    (a : adj (pterm sig gi Ba) Na Ma) {K Lm Lm' L}
    (x1 : kdesc (f_mask F) (actat gi) (upd n gi Na Ba) (upd n gi Ma Ba) K Lm)
    (x2 : kdesc (f_mask F) (actat gj) (upd n gj N Bb) (upd n gj M Bb) Lm L)
    (x3 : kdesc (f_mask F) (actat gj) (upd n gj N Bb) (upd n gj M Bb) K Lm')
    (x4 : kdesc (f_mask F) (actat gi) (upd n gi Na Ba) (upd n gi Ma Ba) Lm' L) tm :
  k gj Lm L (rsub arawb x2) (k gi K Lm (rsub (araw sig gi Hti Ba cs kli a) x1) tm)
  = k gi Lm' L (rsub (araw sig gi Hti Ba cs kli a) x4) (k gj K Lm' (rsub arawb x3) tm).
Proof.
  refine (kl_sq _ _ _ _ _ HF gi gj gj gi (araw sig gi Hti Ba cs kli a) arawb arawb (araw sig gi Hti Ba cs kli a)
            _ K Lm Lm' L x1 x2 x3 x4 tm).
  intros o Ho Hb K' Lm1 Lm2 L1 y1 y2 y3 y4 v.
  pose proof (f_mask_lt _ _ (Is_true_s_elim Hb)) as Hon; pose proof (Is_true_s_elim Hb) as Hbo.
  assert (Ngij : Nat.eqb gi gj = false) by (apply Nat.eqb_neq; exact Hij).
  destruct (Nat.eq_dec o gi) as [->|Hoi].
  - (* [b] passive on [gi]'s family *)
    assert (Hpas : allpas (n := n) ti (actat gj)).
    { intros j _ Hj'; rewrite nthm_actat; destruct (Nat.eqb_spec j gj) as [->|]; [rewrite Hfr' in Hj'; discriminate|reflexivity]. }
    rewrite (asub_var_gi sig gi Hti Ba cs ks a y1).
    destruct (asub_var_o sig gj Htj Bb cs ks b y3 Hb (cg sig cs gi) v Hij) as (w & Ew & Rw).
    rewrite Ew, (kl_var_o sig cs ks Hv _ Hti).
    pose proof (allpas_eq y2 Hpas) as E2; pose proof (allpas_eq y3 Hpas) as E3; subst Lm1 Lm2.
    rewrite (kl_id _ _ _ _ _ (kl_all_get sig ks cs HA gi) gj arawb L1 y2 Hpas).
    rewrite (asub_var_gi sig gi Hti Ba cs ks a y4).
    assert (Evw : w = v) by (apply var_eq; exact Rw). subst w.
    rewrite (dstep_eq0 (top_step sig gi Hti Ba y1) (top_step sig gi Hti Ba y4)); [reflexivity|].
    cbn [top_step de vd]; apply (kd_depth_eq _ y1 y4 gi Hbo Hon); reflexivity.
  - destruct (Nat.eq_dec o gj) as [->|Hoj].
    + (* [a] passive on [gj]'s family *)
      assert (Hpas : allpas (n := n) (f_mask (fnth sig gj)) (actat gi)).
      { intros j _ Hj'; rewrite nthm_actat; destruct (Nat.eqb_spec j gi) as [->|]; [rewrite Hfr in Hj'; discriminate|reflexivity]. }
      destruct (asub_var_o sig gi Hti Ba cs ks a y1 Hb (cg sig cs gj) v (fun E => Hij (eq_sym E))) as (w & Ew & Rw).
      rewrite Ew, (kl_var_o sig cs ks Hv _ Htj), (asub_var_gi sig gj Htj Bb cs ks b y2).
      rewrite (asub_var_gi sig gj Htj Bb cs ks b y3).
      pose proof (allpas_eq y1 Hpas) as E1; pose proof (allpas_eq y4 Hpas) as E4; subst Lm1 Lm2.
      rewrite (kl_id _ _ _ _ _ (kl_all_get sig ks cs HA gj) gi (araw sig gi Hti Ba cs kli a) L1 y4 Hpas).
      assert (Evw : w = v) by (apply var_eq; exact Rw). subst w.
      rewrite (dstep_eq0 (top_step sig gj Htj Bb y2) (top_step sig gj Htj Bb y3)); [reflexivity|].
      cbn [top_step de vd]; apply (kd_depth_eq _ y2 y3 gj Hbo Hon); reflexivity.
    + destruct (asub_var_o sig gi Hti Ba cs ks a y1 Hb (cg sig cs o) v Hoi) as (w1 & E1 & R1).
      rewrite E1, (kl_var_o sig cs ks Hv _ Hb).
      destruct (asub_var_o sig gj Htj Bb cs ks b y2 Hb (cg sig cs o) w1 Hoj) as (w2 & E2 & R2).
      destruct (asub_var_o sig gj Htj Bb cs ks b y3 Hb (cg sig cs o) v Hoj) as (w3 & E3 & R3).
      rewrite E2, E3, (kl_var_o sig cs ks Hv _ Hb).
      destruct (asub_var_o sig gi Hti Ba cs ks a y4 Hb (cg sig cs o) w3 Hoi) as (w4 & E4 & R4).
      rewrite E4; f_equal; apply var_eq; rewrite R2, R1, R4, R3; reflexivity.
Qed.

End Comm.
