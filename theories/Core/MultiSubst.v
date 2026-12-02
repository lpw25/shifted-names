(** * Substitution of a sort by an adjustment, on [Multi]

    [ggapply] applies a raw adjustment along any kind of step [D], read
    for the substituted sort by [dext] (a depth of binders crossed, with
    what it says of the scopes), into any results [Res]: a variable
    result built by [vres], a payload result by [pres] from the payload's
    own morphism.  It is instantiated below for a family's sort. *)

From Stdlib Require Import PArith Arith List Lia Bool StrictProp Eqdep_dec.
From ShiftedNames.Core Require Import Trie Label Var Counts Based Skew ATrie Repr Point Deep Compose
  Lookup Adjustment Laws Scoped Indexed Syntax GApply Multi MultiLaws.
Import ListNotations.

(** ** Shifting past binders *)

(** Moving a variable out over [k] more binders of its sort, at depth [dd]. *)
Definition shc (k dd : nat) (w : rvar) : rvar :=
  match v_label w with
  | None => if Nat.ltb (v_index w) dd then w else mk_rvar None (k + v_index w)
  | Some _ => w
  end.

Lemma shc_wf k G H dd w : H = k + G -> wf_var (dd + G) w = true -> wf_var (dd + H) (shc k dd w) = true.
Proof.
  intros ->; destruct w as [[x|] j]; unfold shc, wf_var; cbn [v_label v_index]; [reflexivity|].
  intros Hj; apply Nat.ltb_lt in Hj.
  destruct (Nat.ltb_spec j dd); cbn [v_label v_index]; apply Nat.ltb_lt; lia.
Qed.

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

(** A shift past [c] more binders after one by [c] at the cut. *)
Lemma shc_comm k c dd w : shc k (c + dd) (shc c dd w) = shc c dd (shc k dd w).
Proof.
  destruct w as [[x|] j]; unfold shc; cbn [v_label v_index]; [reflexivity|].
  destruct (Nat.ltb_spec j dd); cbn [v_label v_index].
  - destruct (Nat.ltb_spec j (c + dd)); [|lia].
    apply Nat.ltb_lt in H; rewrite H; reflexivity.
  - destruct (Nat.ltb_spec (c + j) (c + dd)); [lia|].
    destruct (Nat.ltb_spec (k + j) dd); [lia|]; f_equal; lia.
Qed.

(** ** Vectors and masks *)

Fixpoint allT (n : nat) : list bool := match n with 0 => [] | S n => true :: allT n end.

Fixpoint single (g : nat) : list bool := match g with 0 => [true] | S g => false :: single g end.

Fixpoint tabulate (n : nat) : (nat -> nat) -> vec n :=
  match n with 0 => fun _ => tt | S n => fun f => pair (f 0) (tabulate n (fun g => f (S g))) end.

(** A family's scopes [L], put back among all the sorts' [B]. *)
Fixpoint ext_vec (t : list bool) (n : nat) : vec (cnt t n) -> vec n -> vec n :=
  match n with
  | 0 => fun _ B => B
  | S n =>
      match hd t as b return vec (if b then S (cnt (tl t) n) else cnt (tl t) n) -> vec (S n) -> vec (S n) with
      | true => fun L B => pair (first L) (ext_vec (tl t) n (second L) (second B))
      | false => fun L B => pair (first B) (ext_vec (tl t) n L (second B))
      end
  end.

(** At the root: every sort active, nothing gone under. *)
Fixpoint rhere_all (t : list bool) (n : nat) {struct n} :
  forall (B : vec n) (L : vec (cnt t n)),
  dsc (restrS t n (allT n)) (cnt t n) (restr t n B) (restr t n (ext_vec t n L B)) (restr t n B) L.
Proof.
  destruct n as [|n]; intros B L; [exact tt|].
  cbn [cnt restr restrS ext_vec allT hd tl] in *; revert L; destruct (hd t); intros L.
  - exact (pair (act ext_here) (rhere_all (tl t) n (second B) (second L))).
  - exact (rhere_all (tl t) n (second B) L).
Defined.

(** At the root, for a family: as [here]. *)
Fixpoint rhere (t S0 : list bool) (n : nat) {struct n} :
  forall (B M : vec n),
  dsc (restrS t n S0) (cnt t n) (restr t n B) (restr t n M) (restr t n B) (restr t n (merge S0 n B M)).
Proof.
  destruct n as [|n]; intros B M; [exact tt|].
  cbn [cnt restr restrS merge hd tl first second] in *; destruct (hd t).
  - exact (pair (match hd S0 as b return sc b (first B) (first M) (first B) (if b then first M else first B) with
                 | true => act ext_here | false => pas ext_here end)
                (rhere (tl t) (tl S0) n (second B) (second M))).
  - exact (rhere (tl t) (tl S0) n (second B) (second M)).
Defined.

(** At the root, nothing active. *)
Fixpoint rhere0 (t : list bool) (n : nat) {struct n} :
  forall (B : vec n), dsc (restrS t n []) (cnt t n) (restr t n B) (restr t n B) (restr t n B) (restr t n B).
Proof.
  destruct n as [|n]; intros B; [exact tt|].
  cbn [cnt restr restrS hd tl] in *; destruct (hd t).
  - exact (pair (pas ext_here) (rhere0 (tl t) n (second B))).
  - exact (rhere0 (tl t) n (second B)).
Defined.

(** At the root, the sort [g] alone active, from [N] to [M]. *)
Fixpoint rhere1 (t : list bool) (n g : nat) {struct n} :
  forall (N M : nat) (B : vec n),
  dsc (restrS t n (single g)) (cnt t n) (restr t n (upd n g N B)) (restr t n (upd n g M B))
      (restr t n (upd n g N B)) (restr t n (upd n g M B)).
Proof.
  destruct n as [|n]; intros N M B; [exact tt|].
  destruct g as [|g]; cbn [cnt restr restrS upd single hd tl first second] in *; destruct (hd t).
  - exact (pair (act ext_here) (rhere0 (tl t) n (second B))).
  - exact (rhere0 (tl t) n (second B)).
  - exact (pair (pas ext_here) (rhere1 (tl t) n g N M (second B))).
  - exact (rhere1 (tl t) n g N M (second B)).
Defined.

Definition sc_depth {b B M K L} (c : sc b B M K L) : nat :=
  match c with act e => ext_depth e | pas e => ext_depth e end.

(** The binders gone under of the sort at [p]. *)
Fixpoint dsc_depth (m p : nat) : forall {S0 B M K L}, dsc S0 m B M K L -> nat :=
  match m with
  | 0 => fun _ _ _ _ _ _ => 0
  | S m => fun S0 B M K L x => match p with 0 => sc_depth (first x) | S p => dsc_depth m p (second x) end
  end.

(** Each sort is in its own family. *)
Fixpoint wfs {n} (sig : list (fam n)) (o : nat) : bool :=
  match sig with [] => true | s :: sig => (nthb o (f_mask s) && wfs sig (S o))%bool end.

(** *** Facts *)

Lemma sc_eqs {b B M K L} (c : sc b B M K L) : K = sc_depth c + B /\ L = sc_depth c + (if b then M else B).
Proof. destruct c as [B M K L e|B M K e]; cbn; split; first [apply ext_depth_K|apply ext_depth_L]. Qed.

Lemma dsc_eqs m : forall p S0 B M K L (x : dsc S0 m B M K L),
  get m p K = dsc_depth m p x + get m p B
  /\ get m p L = dsc_depth m p x + (if nthb p S0 then get m p M else get m p B).
Proof.
  induction m as [|m IH]; intros p S0 B M K L x; [cbn; destruct (nthb p S0); auto|].
  destruct p as [|p]; cbn [get dsc_depth nthb].
  - apply sc_eqs.
  - apply IH.
Qed.

Lemma get_past m : forall p (V : vec m), m <= p -> get m p V = 0.
Proof. induction m as [|m IH]; intros p V H; [reflexivity|]; destruct p; [lia|]; cbn; apply IH; lia. Qed.

Lemma cnt_le t n p : n <= p -> cnt t n <= cnt t p.
Proof.
  revert t p; induction n as [|n IH]; intros t p H; [cbn; lia|].
  destruct p as [|p]; [lia|]; cbn; destruct (hd t); specialize (IH (tl t) p ltac:(lia)); lia.
Qed.

Lemma get_restr t n : forall p (V : vec n), nthb p t = true -> get (cnt t n) (cnt t p) (restr t n V) = get n p V.
Proof.
  revert t; induction n as [|n IH]; intros t p V H; [reflexivity|].
  destruct p as [|p]; cbn [nthb] in H.
  - cbn [cnt restr get]; rewrite H; reflexivity.
  - cbn [cnt restr get]; destruct (hd t); cbn [get]; apply IH, H.
Qed.

Lemma get_ext_vec t n : forall p (L : vec (cnt t n)) (B : vec n),
  get n p (ext_vec t n L B) = if nthb p t then get (cnt t n) (cnt t p) L else get n p B.
Proof.
  revert t; induction n as [|n IH]; intros t p L B.
  - cbn; destruct (nthb p t); reflexivity.
  - destruct p as [|p]; cbn [nthb cnt get ext_vec] in *; revert L; destruct (hd t); intros L; cbn [get]; try reflexivity.
    + apply IH.
    + apply IH.
Qed.

Lemma get_merge S0 n : forall p (B M : vec n), get n p (merge S0 n B M) = if nthb p S0 then get n p M else get n p B.
Proof.
  revert S0; induction n as [|n IH]; intros S0 p B M; [cbn; destruct (nthb p S0); reflexivity|].
  destruct p as [|p]; cbn [get merge nthb]; [reflexivity|apply IH].
Qed.

Lemma get_upd n : forall p q k (V : vec n), get n q (upd n p k V) = if Nat.eqb q p then (if Nat.ltb q n then k else 0) else get n q V.
Proof.
  induction n as [|n IH]; intros p q k V; [cbn; destruct (Nat.eqb q p); reflexivity|].
  destruct p as [|p], q as [|q]; cbn [get upd Nat.eqb]; try reflexivity.
  apply IH.
Qed.

Lemma get_tabulate n : forall f p, p < n -> get n p (tabulate n f) = f p.
Proof. induction n as [|n IH]; intros f p H; [lia|]; destruct p; cbn; [reflexivity|apply (IH (fun g => f (S g))); lia]. Qed.

Lemma nthb_single g gi : nthb g (single gi) = Nat.eqb g gi.
Proof.
  revert g; induction gi as [|gi IH]; intros [|g]; cbn [single nthb hd tl Nat.eqb]; try reflexivity.
  - rewrite nthb_nil; destruct g; reflexivity.
  - apply IH.
Qed.

Lemma nthb_allT n p : p < n -> nthb p (allT n) = true.
Proof. revert p; induction n as [|n IH]; intros [|p] H; cbn [allT nthb hd tl]; try lia; try reflexivity; apply IH; lia. Qed.

Lemma Is_true_s_andl a b : Is_true_s (a && b)%bool -> Is_true_s a.
Proof. destruct a; [intros; exact stt|intros []]. Qed.

Lemma Is_true_s_andr a b : Is_true_s (a && b)%bool -> Is_true_s b.
Proof. destruct a; [intros H; exact H|intros []]. Qed.

(** Which sorts' output scopes ([M] if active, else [B]) are [sh] past
    [Bo] (all but [S1]'s, among [t]'s). *)
Fixpoint dinvs (m : nat) (S1 t S0 : list bool) : vec m -> vec m -> vec m -> vec m -> bool :=
  match m with
  | 0 => fun _ _ _ _ => true
  | S m => fun B M sh Bo =>
      (implb (negb (hd S1) && hd t) (Nat.eqb (if hd S0 then first M else first B) (first sh + first Bo))
       && dinvs m (tl S1) (tl t) (tl S0) (second B) (second M) (second sh) (second Bo))%bool
  end.

Lemma dinvs_spec m : forall S1 t S0 (B M sh Bo : vec m),
  dinvs m S1 t S0 B M sh Bo = true <->
  (forall g, g < m -> nthb g S1 = false -> nthb g t = true ->
     (if nthb g S0 then get m g M else get m g B) = get m g sh + get m g Bo).
Proof.
  induction m as [|m IH]; intros S1 t S0 B M sh Bo; [split; [intros _ g H; lia|reflexivity]|].
  cbn [dinvs]; rewrite Bool.andb_true_iff, IH; split.
  - intros [H1 H2] [|g] Hg E1 Et; cbn [nthb get] in *.
    + rewrite E1, Et in H1; cbn in H1; apply Nat.eqb_eq, H1.
    + apply H2; first [lia|assumption].
  - intros H; split.
    + destruct (hd S1) eqn:E1, (hd t) eqn:Et; cbn; try reflexivity.
      apply Nat.eqb_eq, (H 0); cbn; first [lia|assumption].
    + intros g Hg E1 Et; apply (H (S g)); cbn; first [lia|assumption].
Qed.

Section ASub.
Context {n : nat} (sig : list (fam n)).

(** *** Morphisms with one sort's part given, the others' built *)

Definition opart (S0 : list bool) (B M : vec n) (GI : nat) : Type :=
  forall s g, ctor s g -> nthb g (f_mask s) = true -> g <> GI -> part s g S0 B M (lbit s g S0).

Lemma lt_ne {o GI} : GI < o -> o <> GI.
Proof. lia. Qed.

Lemma lt_S {o GI} : GI < o -> GI < S o.
Proof. lia. Qed.

Lemma eq_lt {o GI} : GI = plus_r o 0 -> GI < S o.
Proof. cbn; lia. Qed.

Lemma ne_r {o i GI} : GI = plus_r (S o) i -> o <> GI.
Proof. rewrite plus_r_spec; lia. Qed.

Definition wf_hd {s : fam n} {l o} (hw : Is_true_s (wfs (s :: l) o)) : nthb o (f_mask s) = true :=
  Is_true_s_elim (Is_true_s_andl _ _ hw).

Definition wf_tl {s : fam n} {l o} (hw : Is_true_s (wfs (s :: l) o)) : Is_true_s (wfs l (S o)) :=
  Is_true_s_andr _ _ hw.

Fixpoint fparts (l : list (fam n)) (o : nat) {S0 B M GI} (f : opart S0 B M GI) {struct l} :
    ctors l o -> Is_true_s (wfs l o) -> GI < o -> morphs l o S0 B M :=
  match l with
  | [] => fun _ _ _ => tt
  | s :: l => fun cs hw H => pair (f s o (first cs) (wf_hd hw) (lt_ne H)) (fparts l (S o) f (second cs) (wf_tl hw) (lt_S H))
  end.

Fixpoint aparts (l : list (fam n)) (o i : nat) {S0 B M GI} (f : opart S0 B M GI) {struct l} :
    GI = plus_r o i -> part (fnth l i) (plus_r o i) S0 B M (lbit (fnth l i) (plus_r o i) S0) ->
    ctors l o -> Is_true_s (wfs l o) -> morphs l o S0 B M :=
  match l with
  | [] => fun _ _ _ _ => tt
  | s :: l => fun EG p cs hw =>
      match i as i0 return GI = plus_r o i0 -> part (fnth (s :: l) i0) (plus_r o i0) S0 B M (lbit (fnth (s :: l) i0) (plus_r o i0) S0) -> morphs (s :: l) o S0 B M with
      | 0 => fun EG p => pair p (fparts l (S o) f (second cs) (wf_tl hw) (eq_lt EG))
      | S i => fun EG p => pair (f s o (first cs) (wf_hd hw) (ne_r EG)) (aparts l (S o) i f EG p (second cs) (wf_tl hw))
      end EG p
  end.

(** *** What the relations on morphisms say of these *)

Lemma mid_fparts (u : list bool) l : forall o S0 B M GI (f : opart S0 B M GI) cs hw H,
  (forall s g c Hg Hne, nthb g u = true -> nthb g S0 = true -> partid s g c (f s g c Hg Hne)) ->
  mid l o u cs (fparts l o f cs hw H).
Proof.
  induction l as [|s l IH]; intros o S0 B M GI f cs hw H Hf; [exact I|].
  split; [apply Hf|apply IH, Hf].
Qed.

Lemma mid_aparts (u : list bool) l : forall o i S0 B M GI (f : opart S0 B M GI) EG p cs hw,
  (forall s g c Hg Hne, nthb g u = true -> nthb g S0 = true -> partid s g c (f s g c Hg Hne)) ->
  (nthb (plus_r o i) u = true -> nthb (plus_r o i) S0 = true -> partid (fnth l i) (plus_r o i) (cget l o i cs) p) ->
  mid l o u cs (aparts l o i f EG p cs hw).
Proof.
  induction l as [|s l IH]; intros o i S0 B M GI f EG p cs hw Hf Hp; [exact I|].
  destruct i as [|i]; split.
  - exact Hp.
  - apply mid_fparts, Hf.
  - apply Hf.
  - apply IH; [exact Hf|exact Hp].
Qed.

Lemma mext_fparts (u : list bool) l : forall o S1 B1 M1 S2 B2 M2 GI (f1 : opart S1 B1 M1 GI) (f2 : opart S2 B2 M2 GI) cs hw H,
  (forall s g c Hg Hne, nthb g u = true -> partext s g (f1 s g c Hg Hne) (f2 s g c Hg Hne)) ->
  mext l o u (fparts l o f1 cs hw H) (fparts l o f2 cs hw H).
Proof.
  induction l as [|s l IH]; intros o S1 B1 M1 S2 B2 M2 GI f1 f2 cs hw H Hf; [exact I|].
  split; [apply Hf|apply IH, Hf].
Qed.

Lemma mext_aparts (u : list bool) l : forall o i S1 B1 M1 S2 B2 M2 GI (f1 : opart S1 B1 M1 GI) (f2 : opart S2 B2 M2 GI) EG p1 p2 cs hw,
  (forall s g c Hg Hne, nthb g u = true -> partext s g (f1 s g c Hg Hne) (f2 s g c Hg Hne)) ->
  (nthb (plus_r o i) u = true -> partext (fnth l i) (plus_r o i) p1 p2) ->
  mext l o u (aparts l o i f1 EG p1 cs hw) (aparts l o i f2 EG p2 cs hw).
Proof.
  induction l as [|s l IH]; intros o i S1 B1 M1 S2 B2 M2 GI f1 f2 EG p1 p2 cs hw Hf Hp; [exact I|].
  destruct i as [|i]; split.
  - exact Hp.
  - apply mext_fparts, Hf.
  - apply Hf.
  - apply IH; [exact Hf|exact Hp].
Qed.

(** *** A morphism's parts *)

Lemma mpart_fparts l : forall o q S0 B M GI (f : opart S0 B M GI) cs hw H, q < length l ->
  exists Hg Hne, mpart l o q (fparts l o f cs hw H) = f (fnth l q) (plus_r o q) (cget l o q cs) Hg Hne.
Proof.
  induction l as [|s l IH]; intros o q S0 B M GI f cs hw H Hq; [cbn in Hq; lia|].
  destruct q as [|q]; [eexists; eexists; reflexivity|].
  exact (IH (S o) q S0 B M GI f (second cs) (wf_tl hw) (lt_S H) ltac:(cbn in Hq; lia)).
Qed.

Lemma mpart_aparts_eq l : forall o i S0 B M GI (f : opart S0 B M GI) EG p cs hw, i < length l ->
  mpart l o i (aparts l o i f EG p cs hw) = p.
Proof.
  induction l as [|s l IH]; intros o i S0 B M GI f EG p cs hw Hi; [cbn in Hi; lia|].
  destruct i as [|i]; [reflexivity|].
  exact (IH (S o) i S0 B M GI f EG p (second cs) (wf_tl hw) ltac:(cbn in Hi; lia)).
Qed.

Lemma mpart_aparts_ne l : forall o i q S0 B M GI (f : opart S0 B M GI) EG p cs hw, q < length l -> q <> i ->
  exists Hg Hne, mpart l o q (aparts l o i f EG p cs hw) = f (fnth l q) (plus_r o q) (cget l o q cs) Hg Hne.
Proof.
  induction l as [|s l IH]; intros o i q S0 B M GI f EG p cs hw Hq Hne; [cbn in Hq; lia|].
  destruct q as [|q], i as [|i]; [lia|eexists; eexists; reflexivity| |].
  - exact (mpart_fparts l (S o) q S0 B M GI f (second cs) (wf_tl hw) (eq_lt EG) ltac:(cbn in Hq; lia)).
  - exact (IH (S o) i q S0 B M GI f EG p (second cs) (wf_tl hw) ltac:(cbn in Hq; lia) ltac:(lia)).
Qed.

(** A step's scopes at a sort of the family. *)
Lemma kd_eqs (t : list bool) {S0 B M K L} (y : kdesc t S0 B M K L) g : nthb g t = true -> g < n ->
  get _ (cnt t g) K = dsc_depth _ (cnt t g) y + get n g B
  /\ get _ (cnt t g) L = dsc_depth _ (cnt t g) y + (if nthb g S0 then get n g M else get n g B).
Proof.
  intros Hg Hl; destruct (dsc_eqs _ (cnt t g) _ _ _ _ _ y) as [E1 E2].
  rewrite get_restr in E1 by exact Hg; rewrite nthb_restrS, !get_restr in E2 by assumption.
  split; assumption.
Qed.

Lemma fnth_lt (l : list (fam n)) i g : nthb g (f_mask (fnth l i)) = true -> i < length l.
Proof.
  revert i; induction l as [|s l IH]; intros i H.
  - exfalso; cbn in H; unfold f_mask in H; cbn in H.
    assert (Hz : forall k m p, nthb p (mask_from k m []) = false)
      by (intros k m; revert k; induction m as [|m IHm]; intros k p; [apply nthb_nil|destruct p; [reflexivity|apply IHm]]).
    rewrite Hz in H; discriminate.
  - destruct i as [|i]; cbn; [lia|]; apply IH in H; lia.
Qed.

(** A sort shifted past [k] more binders: its variable, moved out. *)
Lemma shift_ok (s : fam n) g k {S0 B M K L} (x : kdesc (f_mask s) S0 B M K L) (v : var (get _ (cnt (f_mask s) g) K))
  (Hg : nthb g (f_mask s) = true) (E : nthb g S0 = true -> get n g M = k + get n g B) (Hb : Is_true_s (lbit s g S0)) :
  Is_true_s (wf_var (get _ (cnt (f_mask s) g) L) (shc k (dsc_depth _ (cnt (f_mask s) g) x) (var_raw v))).
Proof.
  apply Is_true_s_intro; unfold lbit in Hb; apply Is_true_s_elim in Hb.
  pose proof (f_mask_lt s g Hg) as Hlt.
  destruct (dsc_eqs _ (cnt (f_mask s) g) _ _ _ _ _ x) as [EK EL].
  rewrite Hb, get_restr in EL by exact Hg; rewrite get_restr in EK by exact Hg.
  rewrite nthb_restrS in Hb by assumption.
  pose proof (Is_true_s_elim (var_ok v)) as Hv; rewrite EK in Hv.
  rewrite EL; apply (shc_wf k (get n g B)); [apply E, Hb|exact Hv].
Qed.

Definition shift_part (s : fam n) (g : nat) (c : ctor s g) (k : nat) {S0 B M}
    (Hg : nthb g (f_mask s) = true) (E : nthb g S0 = true -> get n g M = k + get n g B) : part s g S0 B M (lbit s g S0) :=
  fun Hb K L x v => c L (mk_var (shc k (dsc_depth _ (cnt (f_mask s) g) x) (var_raw v)) (shift_ok s g k x v Hg E Hb)).

(** An inactive sort's part, never used. *)
Lemma single_off (s : fam n) g gi (Hg : nthb g (f_mask s) = true) (Hne : g <> gi) (Hb : Is_true_s (lbit s g (single gi))) : False.
Proof.
  apply Is_true_s_elim in Hb; unfold lbit in Hb.
  rewrite nthb_restrS, nthb_single in Hb by first [exact Hg|exact (f_mask_lt s g Hg)].
  apply Nat.eqb_eq in Hb; contradiction.
Qed.

Definition off_part {B M} gi : opart (single gi) B M gi :=
  fun s g _ Hg Hne Hb => False_rect _ (single_off s g gi Hg Hne Hb).

Lemma off_ext {B1 M1 B2 M2} gi s g c Hg Hne :
  partext s g (off_part (B := B1) (M := M1) gi s g c Hg Hne) (off_part (B := B2) (M := M2) gi s g c Hg Hne).
Proof. intros H1; destruct (single_off s g gi Hg Hne H1). Qed.

(** *** Substituting the sort at position [i] *)

Section Inst.
Context (i : nat).
Local Notation Fi := (fnth sig i).
Local Notation gi := (plus_r 0 i).
Local Notation t := (f_mask Fi).
Context (Ht : Is_true_s (nthb gi t)) (Bo : vec n).
Context (Hw : Is_true_s (wfs sig 0)) (cs : ctors sig 0) (kl : klt sig Fi).

(** Payloads: terms of the family, the other sorts' scopes [Bo]. *)
Definition pterm (k : nat) : Type := f_fam Fi @ restr t n (upd n gi k Bo).

Definition dinv (S0 : list bool) (B M sh : vec n) (Kx L0 : nat) : bool :=
  (Nat.eqb (get n gi B) Kx && Nat.eqb (get n gi M) L0 && dinvs n (single gi) t S0 B M sh Bo)%bool.

(** A step of the family, from [Kx] to [L0] in the sort; the others,
    substituted or not, end [dsh] past the payloads' scopes [Bo]. *)
Record dstep (Kx L0 : nat) (K L : vec (cnt t n)) : Type := mkd {
  dS : list bool; dB : vec n; dM : vec n; dsh : vec n;
  dx : kdesc t dS dB dM K L;
  dact : Is_true_s (nthb gi dS);
  dok : Is_true_s (dinv dS dB dM dsh Kx L0) }.
Arguments mkd {Kx L0 K L} dS dB dM dsh dx dact dok.
Arguments dS {Kx L0 K L} _.
Arguments dB {Kx L0 K L} _.
Arguments dM {Kx L0 K L} _.
Arguments dsh {Kx L0 K L} _.
Arguments dx {Kx L0 K L} _.
Arguments dact {Kx L0 K L} _.
Arguments dok {Kx L0 K L} _.

Lemma gi_lt : gi < n.
Proof. exact (f_mask_lt _ _ (Is_true_s_elim Ht)). Qed.

Lemma dok_spec {Kx L0 K L} (d : dstep Kx L0 K L) :
  nthb gi (dS d) = true /\ get n gi (dM d) = L0
  /\ (forall g, g < n -> g <> gi -> nthb g t = true ->
       (if nthb g (dS d) then get n g (dM d) else get n g (dB d)) = get n g (dsh d) + get n g Bo)
  /\ get n gi (dB d) = Kx.
Proof.
  pose proof (Is_true_s_elim (dok d)) as H; unfold dinv in H.
  rewrite !Bool.andb_true_iff, !Nat.eqb_eq, dinvs_spec in H; destruct H as [[H0 H2] H3].
  split; [exact (Is_true_s_elim (dact d))|split; [exact H2|split; [|exact H0]]].
  intros g Hg Hne Ht'; apply H3; [exact Hg| |exact Ht'].
  rewrite nthb_single; apply Nat.eqb_neq, Hne.
Qed.

Lemma dext_K {Kx L0 K L} (d : dstep Kx L0 K L) :
  Is_true_s (Nat.eqb (get _ (cnt t gi) K) (dsc_depth _ (cnt t gi) (dx d) + Kx)).
Proof.
  apply Is_true_s_intro, Nat.eqb_eq; destruct (dsc_eqs _ (cnt t gi) _ _ _ _ _ (dx d)) as [E _].
  destruct (dok_spec d) as [_ [_ [_ H0]]].
  rewrite E, get_restr, H0 by exact (Is_true_s_elim Ht); reflexivity.
Qed.

Lemma dext_L {Kx L0 K L} (d : dstep Kx L0 K L) :
  Is_true_s (Nat.eqb (get _ (cnt t gi) L) (dsc_depth _ (cnt t gi) (dx d) + L0)).
Proof.
  apply Is_true_s_intro, Nat.eqb_eq; destruct (dsc_eqs _ (cnt t gi) _ _ _ _ _ (dx d)) as [_ E].
  destruct (dok_spec d) as [H1 [H2 _]].
  rewrite E, nthb_restrS, H1, get_restr, H2 by first [exact (Is_true_s_elim Ht)|exact gi_lt]; reflexivity.
Qed.

Definition dext Kx L0 K L (d : dstep Kx L0 K L) : vext Kx L0 (get _ (cnt t gi) K) (get _ (cnt t gi) L) :=
  mkvext (dsc_depth _ (cnt t gi) (dx d)) (dext_K d) (dext_L d).

Definition vres (K L : vec (cnt t n)) (rv : rvar) (H : Is_true_s (wf_var (get _ (cnt t gi) L) rv)) : f_fam Fi @ L :=
  cget sig 0 i cs L (mk_var rv H).

(** Under a payload: every sort active; the substituted one by the
    payload's own morphism, the others shifted past what was crossed. *)
Definition sh_of {Kx L0 K L} (d : dstep Kx L0 K L) : vec n :=
  tabulate n (fun g => if Nat.eqb g gi then 0 else if nthb g t then dsc_depth _ (cnt t g) (dx d) + get n g (dsh d) else 0).

Lemma nsub_eq {Kx L0 K L} (d : dstep Kx L0 K L) k g : g < n -> g <> gi ->
  get n g (ext_vec t n L (upd n gi k Bo)) = get n g (sh_of d) + get n g Bo.
Proof.
  intros Hg Hne; unfold sh_of; rewrite get_ext_vec, get_tabulate by exact Hg.
  apply Nat.eqb_neq in Hne as Hne'; rewrite Hne'.
  rewrite get_upd, Hne'.
  destruct (nthb g t) eqn:Et; [|reflexivity].
  destruct (dsc_eqs _ (cnt t g) _ _ _ _ _ (dx d)) as [_ E]; rewrite E.
  rewrite nthb_restrS, !get_restr by first [exact Et|exact Hg].
  destruct (dok_spec d) as [_ [_ [H3 _]]]; rewrite (H3 g Hg Hne Et); lia.
Qed.

(** The shifts [sh] take the payload family's other sorts from [Bo] to [L]. *)
Definition shb (L : vec (cnt t n)) (k : nat) (sh : vec n) : bool :=
  dinvs n (single gi) (allT n) (allT n) Bo (ext_vec t n L (upd n gi k Bo)) sh Bo.

Lemma shb_spec {L k sh} (Hs : Is_true_s (shb L k sh)) g : g < n -> g <> gi ->
  get n g (ext_vec t n L (upd n gi k Bo)) = get n g sh + get n g Bo.
Proof.
  intros Hg Hne; pose proof (proj1 (dinvs_spec _ _ _ _ _ _ _ _) (Is_true_s_elim Hs) g Hg) as H.
  rewrite nthb_single, nthb_allT in H by exact Hg; apply Nat.eqb_neq in Hne; exact (H Hne eq_refl).
Qed.

Lemma sh_ok {Kx L0 K L} (d : dstep Kx L0 K L) k : Is_true_s (shb L k (sh_of d)).
Proof.
  apply Is_true_s_intro, dinvs_spec; intros g Hg E1 _.
  rewrite nthb_allT by exact Hg; rewrite nthb_single in E1; apply Nat.eqb_neq in E1; apply nsub_eq; assumption.
Qed.

Lemma all_act : Is_true_s (nthb gi (allT n)).
Proof. exact (Is_true_s_intro (nthb_allT n gi gi_lt)). Qed.

Lemma single_act : Is_true_s (nthb gi (single gi)).
Proof. apply Is_true_s_intro; rewrite nthb_single; apply Nat.eqb_refl. Qed.

Lemma nsub_ok {L} sh k (Hs : Is_true_s (shb L k sh)) :
  Is_true_s (dinv (allT n) (upd n gi k Bo) (ext_vec t n L (upd n gi k Bo)) sh k (get _ (cnt t gi) L)).
Proof.
  apply Is_true_s_intro; unfold dinv; rewrite !Bool.andb_true_iff, !Nat.eqb_eq, dinvs_spec.
  pose proof gi_lt as Hl; split; [split|].
  - rewrite get_upd, Nat.eqb_refl; apply Nat.ltb_lt in Hl; rewrite Hl; reflexivity.
  - rewrite get_ext_vec, (Is_true_s_elim Ht); reflexivity.
  - intros g Hg E1 Et; rewrite nthb_allT by exact Hg.
    rewrite nthb_single in E1; apply Nat.eqb_neq in E1; apply (shb_spec Hs); assumption.
Qed.

Lemma nsub_E {L} sh k (Hs : Is_true_s (shb L k sh)) g (Hg : g < n) (Hne : g <> gi) :
  nthb g (allT n) = true -> get n g (ext_vec t n L (upd n gi k Bo)) = get n g sh + get n g (upd n gi k Bo).
Proof.
  intros _; rewrite (shb_spec Hs) by assumption; f_equal.
  rewrite get_upd; apply Nat.eqb_neq in Hne; rewrite Hne; reflexivity.
Qed.

(** The payload's substitution: by its morphism [m] and the shifts [sh]. *)
Definition nsub {L} (sh : vec n) (k : nat) (Hs : Is_true_s (shb L k sh))
    (m : forall K' L', dstep k (get _ (cnt t gi) L) K' L' -> var (get _ (cnt t gi) K') -> f_fam Fi @ L')
    : sub sig Fi (restr t n (upd n gi k Bo)) L :=
  mksub (allT n) (upd n gi k Bo) (ext_vec t n L (upd n gi k Bo))
    (aparts sig 0 i
       (fun s g c Hg Hne => shift_part s g c (get n g sh) Hg (nsub_E sh k Hs g (f_mask_lt s g Hg) Hne))
       eq_refl
       (fun _ K' L' x' v => m K' L' (mkd (allT n) (upd n gi k Bo) (ext_vec t n L (upd n gi k Bo)) sh x' all_act (nsub_ok sh k Hs)) v)
       cs Hw)
    (rhere_all t n (upd n gi k Bo) L).

Definition pres Kx L0 K L (d : dstep Kx L0 K L) (u : {k & pterm k})
    (m : forall K' L', dstep (projT1 u) (get _ (cnt t gi) L) K' L' -> var (get _ (cnt t gi) K') -> f_fam Fi @ L')
    : f_fam Fi @ L :=
  kl _ _ (nsub (sh_of d) (projT1 u) (sh_ok d (projT1 u)) m) (projT2 u).

(** The morphism of a raw adjustment, at [s] more binders. *)
Definition ag0 :=
  ggapply0 (term := pterm) (fun K : vec (cnt t n) => get _ (cnt t gi) K) (fun L : vec (cnt t n) => get _ (cnt t gi) L)
    dstep dext (fun K L => f_fam Fi @ L) vres pres.

(** The morphism of a scoped adjustment. *)
Definition amorph {N M} (a : adj pterm N M) :=
  gtop (term := pterm) (fun K : vec (cnt t n) => get _ (cnt t gi) K) (fun L : vec (cnt t n) => get _ (cnt t gi) L)
    dstep dext (fun K L => f_fam Fi @ L) vres pres a.

Definition zeros : vec n := tabulate n (fun _ => 0).

Lemma top_ok N M : Is_true_s (dinv (single gi) (upd n gi N Bo) (upd n gi M Bo) zeros N M).
Proof.
  apply Is_true_s_intro; unfold dinv; rewrite !Bool.andb_true_iff, !Nat.eqb_eq, dinvs_spec.
  pose proof gi_lt as Hl; apply Nat.ltb_lt in Hl as Hl'; split; [split|].
  - rewrite get_upd, Nat.eqb_refl, Hl'; reflexivity.
  - rewrite get_upd, Nat.eqb_refl, Hl'; reflexivity.
  - intros g Hg E1 _; rewrite E1; unfold zeros; rewrite get_tabulate by exact Hg.
    rewrite nthb_single in E1; rewrite get_upd, E1; reflexivity.
Qed.

(** Substitution by [a], on any family, along a step [x] from its scopes. *)
Definition asub_at {N M} (a : adj pterm N M) (F : fam n) {K L}
    (x : kdesc (f_mask F) (single gi) (upd n gi N Bo) (upd n gi M Bo) K L) : sub sig F K L :=
  mksub (single gi) (upd n gi N Bo) (upd n gi M Bo)
    (aparts sig 0 i (off_part gi) eq_refl
       (fun _ K L x v => amorph a K L (mkd (single gi) (upd n gi N Bo) (upd n gi M Bo) zeros x single_act (top_ok N M)) v) cs Hw)
    x.

(** Substitution by [a], on any family. *)
Definition asub {N M} (a : adj pterm N M) (F : fam n) :
    sub sig F (restr (f_mask F) n (upd n gi N Bo)) (restr (f_mask F) n (upd n gi M Bo)) :=
  asub_at a F (rhere1 (f_mask F) n gi N M Bo).

(** *** The laws *)

Context (ks : klts sig sig) (HL : kl_laws sig ks cs Fi kl).

(** A payload's result depends on its morphism only through its values. *)
Lemma apres_ext Kx L0 K L (d : dstep Kx L0 K L) u m1 m2 :
  (forall K' L' d' v', m1 K' L' d' v' = m2 K' L' d' v') -> pres Kx L0 K L d u m1 = pres Kx L0 K L d u m2.
Proof.
  intros E; unfold pres; apply (kl_ext _ _ _ _ _ HL); split; [reflexivity|].
  apply mext_aparts; [intros; apply partext_same; reflexivity|].
  intros _ H1 H2 K' L' x1 x2 v.
  assert (Ex : x1 = x2) by apply dsc_unique. subst x2; apply E.
Qed.

Lemma amorph_ag0 {N M} (a : adj pterm N M) : amorph a = ag0 (radj_n (adj_raw a)) N M 0 M top_HL (top_aok a).
Proof. reflexivity. Qed.

Lemma ag0_inner x Kx Mx s L0 HL0 Hx {K L} (d : dstep Kx L0 K L) v H :
  v_label (var_raw v) = None -> v_index (var_raw v) < vd (dext _ _ _ _ d) ->
  ag0 x Kx Mx s L0 HL0 Hx K L d v = vres K L (var_raw v) H.
Proof. exact (ggapply0_inner (term := pterm) (fun K : vec (cnt t n) => get _ (cnt t gi) K) (fun L : vec (cnt t n) => get _ (cnt t gi) L) dstep dext (fun K L => f_fam Fi @ L) vres pres x Kx Mx s L0 HL0 Hx d v H). Qed.

Lemma ag0_var x Kx Mx s L0 HL0 Hx {K L} (d : dstep Kx L0 K L) v w H :
  outer (vd (dext _ _ _ _ d)) (var_raw v) -> napply x (rdown (vd (dext _ _ _ _ d)) (var_raw v)) = inl w ->
  ag0 x Kx Mx s L0 HL0 Hx K L d v = vres K L (rup (s + vd (dext _ _ _ _ d)) w) H.
Proof. exact (ggapply0_var (term := pterm) (fun K : vec (cnt t n) => get _ (cnt t gi) K) (fun L : vec (cnt t n) => get _ (cnt t gi) L) dstep dext (fun K L => f_fam Fi @ L) vres pres apres_ext x Kx Mx s L0 HL0 Hx d v w H). Qed.

Lemma ag0_pay x Kx Mx s L0 HL0 Hx {K L} (d : dstep Kx L0 K L) v u ρ HL' Hρ :
  outer (vd (dext _ _ _ _ d)) (var_raw v) -> napply x (rdown (vd (dext _ _ _ _ d)) (var_raw v)) = inr (u, ρ) ->
  ag0 x Kx Mx s L0 HL0 Hx K L d v
  = pres Kx L0 K L d u (ag0 ρ (projT1 u) Mx (s + vd (dext _ _ _ _ d)) (get _ (cnt t gi) L) HL' Hρ).
Proof. exact (ggapply0_pay (term := pterm) (fun K : vec (cnt t n) => get _ (cnt t gi) K) (fun L : vec (cnt t n) => get _ (cnt t gi) L) dstep dext (fun K L => f_fam Fi @ L) vres pres apres_ext x Kx Mx s L0 HL0 Hx d v u ρ HL' Hρ). Qed.

Lemma tabulate_ext m : forall f f', (forall g, g < m -> f g = f' g) -> tabulate m f = tabulate m f'.
Proof.
  induction m as [|m IH]; intros f f' E; [reflexivity|]; cbn.
  rewrite (E 0 ltac:(lia)), (IH (fun g => f (S g)) (fun g => f' (S g))); [reflexivity|].
  intros g Hg; apply E; lia.
Qed.

(** A step's depth in a sort of the family, from its scopes. *)
Lemma step_K {S0 Kx M K L} (y : kdesc t S0 (upd n gi Kx Bo) M K L) g : nthb g t = true ->
  get _ (cnt t g) K = dsc_depth _ (cnt t g) y + (if Nat.eqb g gi then Kx else get n g Bo).
Proof.
  intros Hg; destruct (dsc_eqs _ (cnt t g) _ _ _ _ _ y) as [E _].
  rewrite E, get_restr, get_upd by exact Hg.
  destruct (Nat.eqb g gi) eqn:Eg; [|reflexivity].
  apply Nat.eqb_eq in Eg; subst g; pose proof gi_lt as Hl; apply Nat.ltb_lt in Hl; rewrite Hl; reflexivity.
Qed.

Lemma sh_of_eq {Kx L0 Kx' L0' K L L'} (d1 : dstep Kx L0 K L) (d2 : dstep Kx' L0' K L') :
  dsh d1 = dsh d2 -> (forall g, g < n -> g <> gi -> get n g (dB d1) = get n g (dB d2)) -> sh_of d1 = sh_of d2.
Proof.
  intros E EB; unfold sh_of; rewrite E; apply tabulate_ext; intros g Hg.
  destruct (Nat.eqb g gi) eqn:Eg; [reflexivity|].
  destruct (nthb g t) eqn:Et; [|reflexivity].
  apply Nat.eqb_neq in Eg.
  destruct (kd_eqs t (dx d1) g Et Hg) as [E1 _]; destruct (kd_eqs t (dx d2) g Et Hg) as [E2 _].
  rewrite (EB g Hg Eg) in E1; lia.
Qed.

(** The shifts of a step are where its output scopes are past [Bo]. *)
Lemma sh_of_L {Kx L0 K L} (d : dstep Kx L0 K L) g : g < n -> g <> gi -> nthb g t = true ->
  get _ (cnt t g) L = get n g (sh_of d) + get n g Bo.
Proof.
  intros Hg Hne Ht'; unfold sh_of; rewrite get_tabulate by exact Hg.
  apply Nat.eqb_neq in Hne as Hne'; rewrite Hne', Ht'.
  destruct (kd_eqs t (dx d) g Ht' Hg) as [_ E]; rewrite E.
  destruct (dok_spec d) as [_ [_ [H3 _]]]; rewrite (H3 g Hg (proj1 (Nat.eqb_neq _ _) Hne') Ht'); lia.
Qed.

Lemma sh_of_eqL {Kx L0 Kx' L0' K K' L} (d1 : dstep Kx L0 K L) (d2 : dstep Kx' L0' K' L) : sh_of d1 = sh_of d2.
Proof.
  unfold sh_of; apply tabulate_ext; intros g Hg.
  destruct (Nat.eqb g gi) eqn:Eg; [reflexivity|].
  destruct (nthb g t) eqn:Et; [|reflexivity].
  apply Nat.eqb_neq in Eg.
  pose proof (sh_of_L d1 g Hg Eg Et) as E1; pose proof (sh_of_L d2 g Hg Eg Et) as E2.
  unfold sh_of in E1, E2; rewrite get_tabulate in E1, E2 by exact Hg.
  apply Nat.eqb_neq in Eg; rewrite Eg, Et in E1, E2; lia.
Qed.

Lemma pres_eqsh {Kx L0 Kx' L0' K K' L} (d1 : dstep Kx L0 K L) (d2 : dstep Kx' L0' K' L) u m :
  sh_of d1 = sh_of d2 -> pres Kx L0 K L d1 u m = pres Kx' L0' K' L d2 u m.
Proof. intros E; unfold pres; generalize (sh_ok d1 (projT1 u)) (sh_ok d2 (projT1 u)); rewrite E; intros; reflexivity. Qed.

Lemma ag0_s_eq x Kx Mx L0 s s' (E : s = s') HL0 HL0' Hx : ag0 x Kx Mx s L0 HL0 Hx = ag0 x Kx Mx s' L0 HL0' Hx.
Proof. subst; reflexivity. Qed.


(** Under a binder of the sort: the lifted adjustment. *)
Theorem asub_lift {N M} (a : adj pterm N M) (F : fam n) (k : klt sig F) (HF : kl_laws sig ks cs F k) {K L}
    (x1 : kdesc (f_mask F) (single gi) (upd n gi N Bo) (upd n gi M Bo) K L)
    (x2 : kdesc (f_mask F) (single gi) (upd n gi (S N) Bo) (upd n gi (S M) Bo) K L) t :
  k K L (asub_at a F x1) t = k K L (asub_at (lift a) F x2) t.
Proof.
  apply (kl_ext _ _ _ _ _ HF); split; [reflexivity|]; cbn [asub_at sf].
  apply mext_aparts; [intros; apply off_ext|].
  intros _ H1 H2 K' L' y1 y2 v; unfold amorph.
  apply (gtop_lift2 _ _ dstep dext _ vres pres apres_ext).
  - cbn [dext vd dx dS dB dM dsh]; pose proof (step_K y1 gi (Is_true_s_elim Ht)) as E1; pose proof (step_K y2 gi (Is_true_s_elim Ht)) as E2.
    rewrite Nat.eqb_refl in E1, E2; rewrite E1 in E2; lia.
  - intros u m; apply pres_eqsh, sh_of_eqL.
Qed.

(** Substitution by the identity. *)
Theorem asub_id {N} (F : fam n) (k : klt sig F) (HF : kl_laws sig ks cs F k) t :
  k _ _ (asub (N := N) identity F) t = t.
Proof.
  apply (kl_id _ _ _ _ _ HF); unfold idsub; cbn [asub sf].
  apply mid_aparts.
  - intros s g c Hg Hne _ Hs; rewrite nthb_single in Hs; apply Nat.eqb_eq in Hs; contradiction.
  - intros _ _ H K' L' x v H'; unfold amorph.
    exact (gtop_identity _ _ dstep dext _ vres pres apres_ext _ v H').
Qed.

End Inst.

(** ** Several sorts at once

    A substitution of the sorts [S0], from scopes [V] to [W]: for each
    active sort an entry, its adjustment between its own scopes, its
    payloads at scopes [Bo] (the other sorts where the substitution
    leaves them). The morphism is built position by position; a check
    ([mok]) says the entries fit the scopes. *)
Section MSub.
Context (Hw : Is_true_s (wfs sig 0)) (cs : ctors sig 0) (ks : klts sig sig) (S0 : list bool).

Record sdat (s : fam n) (g : nat) : Type := mksd {
  sd_Bo : vec n; sd_N : nat; sd_M : nat;
  sd_a : adj (fun k => f_fam s @ restr (f_mask s) n (upd n g k sd_Bo)) sd_N sd_M }.
Arguments mksd {s g} sd_Bo sd_N sd_M sd_a.
Arguments sd_Bo {s g} _.
Arguments sd_N {s g} _.
Arguments sd_M {s g} _.
Arguments sd_a {s g} _.

(** An entry if the sort is active. *)
Definition ent (b : bool) (s : fam n) (g : nat) : Type := if b then sdat s g else unit.

(** One entry per active sort, by position. *)
Fixpoint mdata (l : list (fam n)) (o : nat) : Type :=
  match l with [] => unit | s :: l => both (ent (nthb o S0) s o) (mdata l (S o)) end.

Definition dsdat (s : fam n) (g : nat) : sdat s g := mksd zeros 0 0 identity.

Fixpoint mdget (l : list (fam n)) (o i : nat) {struct l} : mdata l o -> ent (nthb (plus_r o i) S0) (fnth l i) (plus_r o i).
Proof.
  destruct l as [|s l]; intros d.
  - unfold ent; cbn [fnth]; destruct (nthb (plus_r o i) S0); [exact (dsdat _ _)|exact tt].
  - destruct i as [|i]; [exact (first d)|exact (mdget l (S o) i (second d))].
Defined.

(** The entries fit: each its family's sort, between the scopes of [V]
    and [W], its payloads where the others end. *)
Definition eok (s : fam n) (g : nat) (V W : vec n) (e : sdat s g) : bool :=
  (nthb g (f_mask s)
   && (nthb g S0 && (Nat.eqb (get n g V) (sd_N e) && Nat.eqb (get n g W) (sd_M e)
       && dinvs n (single g) (f_mask s) S0 V W zeros (sd_Bo e))))%bool.

(** No sort active from [o] on. *)
Fixpoint allf (l : list bool) : bool := match l with [] => true | b :: l => (negb b && allf l)%bool end.
Fixpoint dropb (o : nat) (l : list bool) : list bool := match o with 0 => l | S o => dropb o (tl l) end.
Definition offfrom (o : nat) : bool := allf (dropb o S0).

Fixpoint mok (l : list (fam n)) (o : nat) (V W : vec n) : mdata l o -> bool :=
  match l with
  | [] => fun _ => offfrom o
  | s :: l => fun d =>
      ((match nthb o S0 as b return ent b s o -> bool with
        | true => fun e => eok s o V W e | false => fun _ => true end) (first d)
       && mok l (S o) V W (second d))%bool
  end.

Definition okb (b : bool) (s : fam n) (g : nat) (V W : vec n) : ent b s g -> SProp :=
  match b as b0 return ent b0 s g -> SProp with
  | true => fun e => Is_true_s (eok s g V W e) | false => fun _ => sUnit end.

Definition okq (q : nat) (V W : vec n) : ent (nthb (plus_r 0 q) S0) (fnth sig q) (plus_r 0 q) -> SProp :=
  okb (nthb (plus_r 0 q) S0) (fnth sig q) (plus_r 0 q) V W.

Lemma allf_nthb l : Is_true_s (allf l) -> forall p, nthb p l = false.
Proof.
  induction l as [|b l IH]; intros H p; [apply nthb_nil|].
  cbn [allf] in H; destruct p as [|p]; cbn [nthb hd tl].
  - destruct b; [destruct (Is_true_s_andl _ _ H)|reflexivity].
  - exact (IH (Is_true_s_andr _ _ H) p).
Qed.

Lemma offfrom_spec o : Is_true_s (offfrom o) -> forall q, o <= q -> nthb q S0 = false.
Proof.
  unfold offfrom; generalize S0; induction o as [|o IH]; intros l H q Hq; [exact (allf_nthb l H q)|].
  destruct q as [|q]; [lia|]; cbn [dropb] in H; cbn [nthb]; apply (IH (tl l) H q); lia.
Qed.

Lemma mok_get_gen l : forall o V W (d : mdata l o), Is_true_s (mok l o V W d) -> forall q,
  okb (nthb (plus_r o q) S0) (fnth l q) (plus_r o q) V W (mdget l o q d).
Proof.
  induction l as [|s l IH]; intros o V W d H q.
  - cbn [mok] in H; cbn [mdget fnth]; unfold okb, ent.
    rewrite (offfrom_spec o H (plus_r o q)) by (rewrite plus_r_spec; lia); exact stt.
  - destruct q as [|q].
    + cbn [mdget plus_r fnth]; cbn [mok] in H; revert H; unfold okb; generalize (first d); destruct (nthb o S0); intros e H;
        [exact (Is_true_s_andl _ _ H)|exact stt].
    + exact (IH (S o) V W (second d) (Is_true_s_andr _ _ H) q).
Qed.

Lemma mok_get V W (d : mdata sig 0) (H : Is_true_s (mok sig 0 V W d)) q : okq q V W (mdget sig 0 q d).
Proof. exact (mok_get_gen sig 0 V W d H q). Qed.

(** A morphism given position by position. *)
Fixpoint mbuild (l : list (fam n)) (o : nat) {B M} (f : forall q, part (fnth l q) (plus_r o q) S0 B M (lbit (fnth l q) (plus_r o q) S0))
    : morphs l o S0 B M :=
  match l as l0 return (forall q, part (fnth l0 q) (plus_r o q) S0 B M (lbit (fnth l0 q) (plus_r o q) S0)) -> morphs l0 o S0 B M with
  | [] => fun _ => tt
  | s :: l => fun f => pair (f 0) (mbuild l (S o) (fun q => f (S q)))
  end f.

Lemma mpart_mbuild l : forall o B M f q, q < length l -> mpart l o q (mbuild l o (B := B) (M := M) f) = f q.
Proof.
  induction l as [|s l IH]; intros o B M f q Hq; [cbn in Hq; lia|].
  destruct q as [|q]; [reflexivity|exact (IH (S o) B M (fun q => f (S q)) q ltac:(cbn in Hq; lia))].
Qed.

Lemma restrS_none m : forall k S1, restrS (mask_from k m []) m S1 = [].
Proof. induction m as [|m IH]; intros k S1; [reflexivity|exact (IH (S k) (tl S1))]. Qed.

Lemma lbit_dfam g S1 : lbit (dfam n) g S1 = false.
Proof. unfold lbit, dfam, f_mask; cbn [f_idx]; rewrite restrS_none; apply nthb_nil. Qed.

Lemma fnth_none (l : list (fam n)) : forall q, length l <= q -> fnth l q = dfam n.
Proof. induction l as [|s l IH]; intros q Hq; [reflexivity|destruct q; [cbn in Hq; lia|apply IH; cbn in Hq; lia]]. Qed.

Lemma wfs_nth' (l : list (fam n)) : forall o q, Is_true_s (wfs l o) -> q < length l -> nthb (plus_r o q) (f_mask (fnth l q)) = true.
Proof.
  induction l as [|s l IH]; intros o q H Hq; [cbn in Hq; lia|].
  destruct q as [|q]; [exact (wf_hd H)|exact (IH (S o) q (wf_tl H) ltac:(cbn in Hq; lia))].
Qed.

(** An inactive sort's part is never used. *)
Lemma lbit_off q : q < length sig -> nthb (plus_r 0 q) S0 = false -> lbit (fnth sig q) (plus_r 0 q) S0 = false.
Proof.
  intros Hq Eb; pose proof (wfs_nth' sig 0 q Hw Hq) as Hm; unfold lbit.
  rewrite nthb_restrS by first [exact Hm|exact (f_mask_lt _ _ Hm)]; exact Eb.
Qed.

Lemma pof_off q : nthb (plus_r 0 q) S0 = false -> Is_true_s (lbit (fnth sig q) (plus_r 0 q) S0) -> False.
Proof.
  intros Eb Hb; apply Is_true_s_elim in Hb.
  destruct (Nat.ltb_spec q (length sig)) as [Hq|Hq].
  - rewrite (lbit_off q Hq Eb) in Hb; discriminate.
  - rewrite (fnth_none sig q Hq), lbit_dfam in Hb; discriminate.
Qed.

(** An entry's part: its adjustment's morphism; none for an inactive sort. *)
Definition pofb (q : nat) {V W} (b : bool) (Eb : nthb (plus_r 0 q) S0 = b) :
    forall e : ent b (fnth sig q) (plus_r 0 q), okb b (fnth sig q) (plus_r 0 q) V W e ->
    part (fnth sig q) (plus_r 0 q) S0 V W (lbit (fnth sig q) (plus_r 0 q) S0) :=
  match b as b0 return nthb (plus_r 0 q) S0 = b0 -> forall e : ent b0 (fnth sig q) (plus_r 0 q),
      okb b0 (fnth sig q) (plus_r 0 q) V W e -> part (fnth sig q) (plus_r 0 q) S0 V W (lbit (fnth sig q) (plus_r 0 q) S0) with
  | true => fun Eb e H _ K L x v =>
      amorph q (Is_true_s_andl _ _ H) (sd_Bo e) Hw cs (kget sig sig q ks) (sd_a e) K L
        {| dS := S0; dB := V; dM := W; dsh := zeros; dx := x; dact := Is_true_s_andl _ _ (Is_true_s_andr _ _ H); dok := Is_true_s_andr _ _ (Is_true_s_andr _ _ H) |} v
  | false => fun Eb _ _ Hb => False_rect _ (pof_off q Eb Hb)
  end Eb.

Definition pof (q : nat) {V W} (e : ent (nthb (plus_r 0 q) S0) (fnth sig q) (plus_r 0 q)) (H : okq q V W e) :
    part (fnth sig q) (plus_r 0 q) S0 V W (lbit (fnth sig q) (plus_r 0 q) S0) :=
  pofb q (nthb (plus_r 0 q) S0) eq_refl e H.

(** An active entry's part is its adjustment's morphism. *)
Definition ecast {b s g} (E : true = b) (e : ent b s g) : sdat s g :=
  match E in _ = b0 return ent b0 s g -> ent true s g with eq_refl => fun e => e end e.

Lemma pofb_char q V W b Eb (Ebt : true = b) e H Hb K L x v
    (Ht' : Is_true_s (nthb (plus_r 0 q) (f_mask (fnth sig q)))) (Ha : Is_true_s (nthb (plus_r 0 q) S0))
    (Hd : Is_true_s (dinv q (sd_Bo (ecast Ebt e)) S0 V W zeros (sd_N (ecast Ebt e)) (sd_M (ecast Ebt e)))) :
  pofb q (V := V) (W := W) b Eb e H Hb K L x v
  = amorph q Ht' (sd_Bo (ecast Ebt e)) Hw cs (kget sig sig q ks) (sd_a (ecast Ebt e)) K L
      {| dS := S0; dB := V; dM := W; dsh := zeros; dx := x; dact := Ha; dok := Hd |} v.
Proof. destruct Ebt; reflexivity. Qed.

(** The substitution, along a step [x] from its scopes. *)
Definition msub_at (V W : vec n) (d : mdata sig 0) (Hok : Is_true_s (mok sig 0 V W d)) (F : fam n) {K L}
    (x : kdesc (f_mask F) S0 V W K L) : sub sig F K L :=
  mksub S0 V W (mbuild sig 0 (fun q => pof q (mdget sig 0 q d) (mok_get V W d Hok q))) x.

(** At the root. *)
Definition msub (V W : vec n) (d : mdata sig 0) (Hok : Is_true_s (mok sig 0 V W d)) (F : fam n) :
    sub sig F (restr (f_mask F) n V) (restr (f_mask F) n (merge S0 n V W)) :=
  msub_at V W d Hok F (rhere (f_mask F) S0 n V W).

(** *** Laws *)

(** What every active entry satisfies. *)
Fixpoint mall (P : forall s g, sdat s g -> Prop) (l : list (fam n)) (o : nat) : mdata l o -> Prop :=
  match l with
  | [] => fun _ => True
  | s :: l => fun d =>
      (match nthb o S0 as b return ent b s o -> Prop with true => P s o | false => fun _ => True end) (first d)
      /\ mall P l (S o) (second d)
  end.

Lemma mall_get P l : forall o d, mall P l o d -> forall q (E : true = nthb (plus_r o q) S0), q < length l ->
  P _ _ (ecast E (mdget l o q d)).
Proof.
  induction l as [|s l IH]; intros o d H q E Hq; [cbn in Hq; lia|].
  destruct q as [|q].
  - destruct H as [H1 _]; cbn [mdget plus_r fnth] in *; revert H1 E; unfold ecast; generalize (first d).
    destruct (nthb o S0); intros e H1 E; [rewrite (UIP_dec Bool.bool_dec E eq_refl); exact H1|discriminate E].
  - exact (IH (S o) (second d) (proj2 H) q E ltac:(cbn in Hq; lia)).
Qed.

Lemma okb_cast b s g V W (e : ent b s g) (H : okb b s g V W e) (E : true = b) : Is_true_s (eok s g V W (ecast E e)).
Proof. destruct E; exact H. Qed.

(** Every substituted sort by the identity: nothing changes. *)
Theorem msub_id (HLs : forall q, q < length sig -> kl_laws sig ks cs (fnth sig q) (kget sig sig q ks))
    V W d Hok (Hid : mall (fun s g e => adj_raw (sd_a e) = ridentity) sig 0 d)
    (F : fam n) (k : klt sig F) (HF : kl_laws sig ks cs F k) {K} (x : kdesc (f_mask F) S0 V W K K) t :
  k K K (msub_at V W d Hok F x) t = t.
Proof.
  apply (kl_id _ _ _ _ _ HF); unfold idsub; cbn [msub_at sf sS sB sM sx].
  apply mid_intro; intros q Hq _ Hs; rewrite mpart_mbuild by exact Hq.
  intros H K' L' y v H'; unfold pof.
  assert (Ebt : true = nthb (plus_r 0 q) S0) by (symmetry; exact Hs).
  pose proof (okb_cast _ _ _ V W _ (mok_get V W d Hok q) Ebt) as Hc.
  rewrite (pofb_char q V W _ eq_refl Ebt _ _ H K' L' y v (Is_true_s_andl _ _ Hc)
             (Is_true_s_andl _ _ (Is_true_s_andr _ _ Hc)) (Is_true_s_andr _ _ (Is_true_s_andr _ _ Hc))).
  unfold amorph.
  exact (gtop_ridentity _ _ (dstep q _) (dext q _ _) _ (vres q cs) (pres q _ _ Hw cs _)
           (apres_ext q _ _ Hw cs _ ks (HLs q Hq)) _ (mall_get _ sig 0 d Hid q Ebt Hq) _ v H').
Qed.

(** The entry at position [j], changed by [f]. *)
Fixpoint dupd (l : list (fam n)) (o j : nat) (f : sdat (fnth l j) (plus_r o j) -> sdat (fnth l j) (plus_r o j)) {struct l} :
    mdata l o -> mdata l o.
Proof.
  destruct l as [|s l]; intros d; [exact d|].
  destruct j as [|j].
  - exact (pair (match nthb o S0 as b return ent b s o -> ent b s o with true => f | false => fun e => e end (first d)) (second d)).
  - exact (pair (first d) (dupd l (S o) j f (second d))).
Defined.

Lemma ecast_dupd l : forall o j f d (E : true = nthb (plus_r o j) S0), j < length l ->
  ecast E (mdget l o j (dupd l o j f d)) = f (ecast E (mdget l o j d)).
Proof.
  induction l as [|s l IH]; intros o j f d E Hj; [cbn in Hj; lia|].
  destruct j as [|j]; [|exact (IH (S o) j f (second d) E ltac:(cbn in Hj; lia))].
  cbn [dupd mdget plus_r fnth] in *; revert E; unfold ecast; generalize (first d).
  destruct (nthb o S0); intros e E; [rewrite (UIP_dec Bool.bool_dec E eq_refl); reflexivity|discriminate E].
Qed.

Lemma mdget_dupd l : forall o j q f d, q <> j -> mdget l o q (dupd l o j f d) = mdget l o q d.
Proof.
  induction l as [|s l IH]; intros o j q f d Hq; [reflexivity|].
  destruct j as [|j], q as [|q]; try reflexivity; [lia|].
  exact (IH (S o) j q f (second d) ltac:(lia)).
Qed.

Definition liftE {s g} (e : sdat s g) : sdat s g :=
  {| sd_Bo := sd_Bo e; sd_N := S (sd_N e); sd_M := S (sd_M e); sd_a := lift (sd_a e) |}.

(** An active entry's part, along a step of the substitution. *)
Lemma pof_act q V W (e : ent (nthb (plus_r 0 q) S0) (fnth sig q) (plus_r 0 q)) H Hb K L x v (Ebt : true = nthb (plus_r 0 q) S0) :
  pof q (V := V) (W := W) e H Hb K L x v
  = amorph q (Is_true_s_andl _ _ (okb_cast _ _ _ V W e H Ebt)) (sd_Bo (ecast Ebt e)) Hw cs (kget sig sig q ks) (sd_a (ecast Ebt e)) K L
      {| dS := S0; dB := V; dM := W; dsh := zeros; dx := x;
         dact := Is_true_s_andl _ _ (Is_true_s_andr _ _ (okb_cast _ _ _ V W e H Ebt));
         dok := Is_true_s_andr _ _ (Is_true_s_andr _ _ (okb_cast _ _ _ V W e H Ebt)) |} v.
Proof. apply pofb_char. Qed.

(** Under a binder of an active sort [j]: its entry lifted. *)
Theorem msub_lift (HLs : forall q, q < length sig -> kl_laws sig ks cs (fnth sig q) (kget sig sig q ks))
    j (Hj : true = nthb (plus_r 0 j) S0) V W d Hok Hok' (F : fam n) (k : klt sig F) (HF : kl_laws sig ks cs F k) {K L}
    (x1 : kdesc (f_mask F) S0 V W K L)
    (x2 : kdesc (f_mask F) S0 (upd n (plus_r 0 j) (S (get n (plus_r 0 j) V)) V) (upd n (plus_r 0 j) (S (get n (plus_r 0 j) W)) W) K L) t :
  k K L (msub_at V W d Hok F x1) t
  = k K L (msub_at _ _ (dupd sig 0 j liftE d) Hok' F x2) t.
Proof.
  apply (kl_ext _ _ _ _ _ HF); split; [reflexivity|]; cbn [msub_at sf sS sB sM sx].
  apply mext_intro; intros q Hq _; rewrite !mpart_mbuild by exact Hq.
  intros H1 H2 K' L' y1 y2 v.
  destruct (nthb (plus_r 0 q) S0) eqn:Eb.
  2: { exfalso; exact (pof_off q Eb H1). }
  assert (Ebt : true = nthb (plus_r 0 q) S0) by (symmetry; exact Eb).
  rewrite (pof_act q _ _ _ _ H1 K' L' y1 v Ebt), (pof_act q _ _ _ _ H2 K' L' y2 v Ebt).
  repeat match goal with |- context [okb_cast ?a ?b ?c ?d ?e ?f ?g ?h] =>
    let Hc := fresh "Hc" in generalize (okb_cast a b c d e f g h); intros Hc end.
  pose proof (wfs_nth' sig 0 q Hw Hq) as Hgm; pose proof (f_mask_lt _ _ Hgm) as Hgn.
  destruct (Nat.eq_dec q j) as [->|Hqj].
  - revert Hc Hc0; rewrite (ecast_dupd sig 0 j liftE d Ebt Hq); intros Hc Hc0; unfold amorph, liftE; cbn [sd_Bo sd_a sd_N sd_M].
    apply (gtop_lift2 _ _ (dstep j _) (dext j _ _) _ (vres j cs) (pres j _ _ Hw cs _) (apres_ext j _ _ Hw cs _ ks (HLs j Hq))).
    + cbn [dext vd dx dS dB dM dsh].
      destruct (kd_eqs _ y1 _ Hgm Hgn) as [E1 _]; destruct (kd_eqs _ y2 _ Hgm Hgn) as [E2 _].
      rewrite get_upd, Nat.eqb_refl in E2; apply Nat.ltb_lt in Hgn; rewrite Hgn in E2; lia.
    + intros u m; apply pres_eqsh, sh_of_eqL.
  - revert Hc Hc0; rewrite (mdget_dupd sig 0 j q liftE d Hqj); intros Hc Hc0; unfold amorph.
    apply (gtop_eqd _ _ (dstep q _) (dext q _ _) _ (vres q cs) (pres q _ _ Hw cs _) (apres_ext q _ _ Hw cs _ ks (HLs q Hq))).
    + cbn [dext vd dx dS dB dM dsh].
      destruct (kd_eqs _ y1 _ Hgm Hgn) as [E1 _]; destruct (kd_eqs _ y2 _ Hgm Hgn) as [E2 _].
      assert (Hne : plus_r 0 q <> plus_r 0 j) by (rewrite !plus_r_spec; cbn; lia).
      apply Nat.eqb_neq in Hne; rewrite get_upd, Hne in E2; lia.
    + intros u m; apply pres_eqsh, sh_of_eqL.
Qed.

(** Entries given position by position. *)
Fixpoint mfrom (l : list (fam n)) (o : nat) (f : forall q, ent (nthb (plus_r o q) S0) (fnth l q) (plus_r o q)) {struct l} : mdata l o.
Proof.
  destruct l as [|s l]; [exact tt|].
  exact (pair (f 0) (mfrom l (S o) (fun q => f (S q)))).
Defined.

Lemma mdget_mfrom l : forall o f q, q < length l -> mdget l o q (mfrom l o f) = f q.
Proof.
  induction l as [|s l IH]; intros o f q Hq; [cbn in Hq; lia|].
  destruct q as [|q]; [reflexivity|exact (IH (S o) (fun q => f (S q)) q ltac:(cbn in Hq; lia))].
Qed.

End MSub.

(** ** One sort: [asub] is a substitution of the one sort *)
Section One.
Context (Hw : Is_true_s (wfs sig 0)) (cs : ctors sig 0) (ks : klts sig sig).

Fixpoint dfill (S0 : list bool) (l : list (fam n)) (o : nat) {struct l} : mdata S0 l o.
Proof.
  destruct l as [|s l]; [exact tt|].
  exact (pair (match nthb o S0 as b return ent b s o with true => dsdat s o | false => tt end) (dfill S0 l (S o))).
Defined.

(** The entry [e] at position [i], none elsewhere. *)
Fixpoint adata (S0 : list bool) (l : list (fam n)) (o i : nat) (e : sdat (fnth l i) (plus_r o i)) {struct l} : mdata S0 l o.
Proof.
  destruct l as [|s l]; [exact tt|].
  destruct i as [|i].
  - exact (pair (match nthb o S0 as b return ent b s o with true => e | false => tt end) (dfill S0 l (S o))).
  - exact (pair (match nthb o S0 as b return ent b s o with true => dsdat s o | false => tt end) (adata S0 l (S o) i e)).
Defined.

Lemma mdget_adata S0 l : forall o i e, i < length l ->
  mdget S0 l o i (adata S0 l o i e) = match nthb (plus_r o i) S0 as b return ent b (fnth l i) (plus_r o i) with true => e | false => tt end.
Proof.
  induction l as [|s l IH]; intros o i e Hi; [cbn in Hi; lia|].
  destruct i as [|i]; [reflexivity|exact (IH (S o) i e ltac:(cbn in Hi; lia))].
Qed.

Lemma mok_dfill gi l : forall o V W, gi < o -> Is_true_s (mok (single gi) l o V W (dfill (single gi) l o)).
Proof.
  induction l as [|s l IH]; intros o V W Ho; cbn [mok dfill].
  - apply Is_true_s_intro; unfold offfrom.
    assert (Hn : forall k, dropb k [] = []) by (induction k; [reflexivity|exact IHk]).
    revert gi Ho; induction o as [|o IHo]; intros gi Ho; [lia|].
    destruct gi as [|gi]; cbn [dropb single tl].
    + rewrite Hn; reflexivity.
    + apply IHo; lia.
  - destruct (nthb o (single gi)) eqn:E.
    + exfalso; rewrite nthb_single in E; apply Nat.eqb_eq in E; lia.
    + apply Is_true_s_intro; cbn; apply Is_true_s_elim, IH; lia.
Qed.

Lemma mok_adata l : forall o i e V W, i < length l ->
  Is_true_s (eok (single (plus_r o i)) (fnth l i) (plus_r o i) V W e) ->
  Is_true_s (mok (single (plus_r o i)) l o V W (adata (single (plus_r o i)) l o i e)).
Proof.
  induction l as [|s l IH]; intros o i e V W Hi He; [cbn in Hi; lia|].
  destruct i as [|i]; cbn [adata mok].
  - cbn [plus_r fnth] in *; revert He; generalize e; rewrite nthb_single, Nat.eqb_refl; intros e' He.
    apply Is_true_s_intro, Bool.andb_true_iff; split; [exact (Is_true_s_elim He)|apply Is_true_s_elim, mok_dfill; lia].
  - assert (Hlt : o < plus_r o (S i)) by (rewrite plus_r_spec; lia).
    destruct (nthb o (single (plus_r o (S i)))) eqn:E.
    + exfalso; rewrite nthb_single in E; apply Nat.eqb_eq in E; lia.
    + apply Is_true_s_intro, Bool.andb_true_iff; split; [reflexivity|exact (Is_true_s_elim (IH (S o) i e V W ltac:(cbn in Hi; lia) He))].
Qed.

Context (i : nat) (Ht : Is_true_s (nthb (plus_r 0 i) (f_mask (fnth sig i)))) (Bo : vec n).
Local Notation gi := (plus_r 0 i).

Lemma i_lt : i < length sig.
Proof. exact (fnth_lt sig i gi (Is_true_s_elim Ht)). Qed.

Definition aone {N M} (a : adj (pterm i Bo) N M) : mdata (single gi) sig 0 :=
  adata (single gi) sig 0 i {| sd_Bo := Bo; sd_N := N; sd_M := M; sd_a := a |}.

Lemma aone_ok {N M} (a : adj (pterm i Bo) N M) :
  Is_true_s (mok (single gi) sig 0 (upd n gi N Bo) (upd n gi M Bo) (aone a)).
Proof.
  apply mok_adata; [exact i_lt|].
  apply Is_true_s_intro; unfold eok; rewrite (Is_true_s_elim Ht), nthb_single, Nat.eqb_refl; cbn [andb].
  exact (Is_true_s_elim (top_ok i Ht Bo N M)).
Qed.

(** [asub] is the substitution of the one sort. *)
Theorem asub_msub {N M} (a : adj (pterm i Bo) N M) (F : fam n) (k : klt sig F) (HF : kl_laws sig ks cs F k) {K L}
    (x : kdesc (f_mask F) (single gi) (upd n gi N Bo) (upd n gi M Bo) K L) t :
  k K L (asub_at i Ht Bo Hw cs (kget sig sig i ks) a F x) t
  = k K L (msub_at Hw cs ks (single gi) (upd n gi N Bo) (upd n gi M Bo) (aone a) (aone_ok a) F x) t.
Proof.
  apply (kl_ext _ _ _ _ _ HF); split; [reflexivity|]; cbn [asub_at msub_at sf sS sB sM sx].
  apply mext_intro; intros q Hq _; rewrite mpart_mbuild by exact Hq.
  destruct (Nat.eq_dec q i) as [->|Hqi].
  - rewrite mpart_aparts_eq by exact Hq.
    intros H1 H2 K' L' x1 x2 v.
    assert (Ex : x1 = x2) by apply dsc_unique; subst x2.
    unfold pof; generalize (mok_get (single gi) (upd n gi N Bo) (upd n gi M Bo) (aone a) (aone_ok a) i).
    unfold aone; rewrite mdget_adata by exact Hq; intros Hm.
    assert (Ebt : true = nthb gi (single gi)) by (rewrite nthb_single, Nat.eqb_refl; reflexivity).
    pose proof (aone_ok a) as Hok.
    set (e := match nthb gi (single gi) as b return ent b (fnth sig i) gi with
              | true => {| sd_Bo := Bo; sd_N := N; sd_M := M; sd_a := a |} | false => tt end).
    assert (Ee : ecast Ebt e = {| sd_Bo := Bo; sd_N := N; sd_M := M; sd_a := a |}).
    { unfold ecast, e; generalize Ebt; rewrite <- Ebt; intros E; rewrite (UIP_dec Bool.bool_dec E eq_refl); reflexivity. }
    assert (Hd : Is_true_s (dinv i (sd_Bo _ _ (ecast Ebt e)) (single gi) (upd n gi N Bo) (upd n gi M Bo) zeros
                              (sd_N _ _ (ecast Ebt e)) (sd_M _ _ (ecast Ebt e)))) by (rewrite Ee; exact (top_ok i Ht Bo N M)).
    rewrite (pofb_char Hw cs ks (single gi) i _ _ _ eq_refl Ebt e Hm H2 K' L' x1 v Ht (single_act i) Hd).
    revert Hd; rewrite Ee; intros Hd; reflexivity.
  - pose proof (wfs_nth' sig 0 q Hw Hq) as Hqm.
    assert (Hgi : plus_r 0 q <> gi) by (intros Eq; rewrite !plus_r_spec in Eq; cbn in Eq; contradiction).
    intros H1; exfalso; exact (single_off _ _ gi Hqm Hgi H1).
Qed.

End One.

End ASub.

Arguments mksd {n s g} sd_Bo sd_N sd_M sd_a.

(** The check on a concrete substitution, by computation. *)
Ltac msub_ok := apply Is_true_s_intro; cbn; repeat rewrite Nat.eqb_refl; reflexivity.
