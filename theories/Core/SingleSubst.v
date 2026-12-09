(** * Substitution of a sort by an adjustment, on one-sort substitutions

    [asub] substitutes sort [gi] by an adjustment of its own family's
    terms: its part is the adjustment's morphism ([gtop]).  A payload is
    substituted by one pass of the family's function, active on [gi] (the
    payload's own adjustment, nested) and shifted on every other sort
    (out past the binders crossed since the payload's scopes [Bo]). *)

From Stdlib Require Import PArith Arith List Lia Bool StrictProp Eqdep_dec.
From ShiftedNames.Core Require Import Trie Label Var Counts Based Skew ATrie Repr Point Deep Compose
  Lookup Adjustment Laws Scoped Indexed Syntax GApply Single SingleLaws.
Import ListNotations.

(** ** Vectors *)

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

Lemma get_upd n : forall p q k (V : vec n), get n q (upd n p k V) = if Nat.eqb q p then (if Nat.ltb q n then k else 0) else get n q V.
Proof.
  induction n as [|n IH]; intros p q k V; [cbn; destruct (Nat.eqb q p); reflexivity|].
  destruct p as [|p], q as [|q]; cbn [get upd Nat.eqb]; try reflexivity.
  apply IH.
Qed.

Lemma Is_true_s_andl a b : Is_true_s (a && b)%bool -> Is_true_s a.
Proof. destruct a; [intros; exact stt|intros []]. Qed.

Lemma Is_true_s_andr a b : Is_true_s (a && b)%bool -> Is_true_s b.
Proof. destruct a; [intros H; exact H|intros []]. Qed.

(** ** Modes *)

(** [g] active, the others passive. *)
Fixpoint actat (g : nat) : list mode := match g with 0 => [Act] | S g => Pas :: actat g end.

(** [g] active, the others shifted (positions from [p]). *)
Fixpoint amodes (g p m : nat) : list mode :=
  match m with 0 => [] | S m => (if Nat.eqb p g then Act else Shf) :: amodes g (S p) m end.

Lemma nthm_actat g o : nthm o (actat g) = if Nat.eqb o g then Act else Pas.
Proof.
  revert o; induction g as [|g IH]; intros [|o]; cbn [actat nthm hdm tlm Nat.eqb]; try reflexivity.
  - rewrite nthm_nil; destruct o; reflexivity.
  - apply IH.
Qed.

Lemma nthm_amodes g m : forall p o, nthm o (amodes g p m) = if Nat.ltb o m then (if Nat.eqb (o + p) g then Act else Shf) else Pas.
Proof.
  induction m as [|m IH]; intros p o; [cbn [amodes]; rewrite nthm_nil; destruct o; reflexivity|].
  destruct o as [|o]; cbn [amodes nthm hdm tlm]; [reflexivity|].
  rewrite IH; replace (o + S p) with (S o + p) by lia; reflexivity.
Qed.

Lemma noact_nthm S0 n : (forall o, o < n -> isact (nthm o S0) = false) -> noact S0 n = true.
Proof.
  revert S0; induction n as [|n IH]; intros S0 H; [reflexivity|].
  cbn [noact]; pose proof (H 0 ltac:(lia)) as H0; cbn [nthm] in H0; rewrite H0; cbn.
  apply IH; intros o Ho; exact (H (S o) ltac:(lia)).
Qed.

Lemma only_nthm g S0 n : (forall o, o < n -> o <> g -> isact (nthm o S0) = false) -> only g S0 n = true.
Proof.
  revert g S0; induction n as [|n IH]; intros g S0 H; [reflexivity|].
  destruct g as [|g]; cbn [only].
  - apply noact_nthm; intros o Ho; exact (H (S o) ltac:(lia) ltac:(lia)).
  - pose proof (H 0 ltac:(lia) ltac:(lia)) as H0; cbn [nthm] in H0; rewrite H0; cbn.
    apply IH; intros o Ho Hne; exact (H (S o) ltac:(lia) ltac:(lia)).
Qed.

Lemma only_actat g n : Is_true_s (only g (actat g) n).
Proof.
  apply Is_true_s_intro, only_nthm; intros o _ Hne; rewrite nthm_actat.
  apply Nat.eqb_neq in Hne; rewrite Hne; reflexivity.
Qed.

Lemma only_amodes g n : Is_true_s (only g (amodes g 0 n) n).
Proof.
  apply Is_true_s_intro, only_nthm; intros o _ Hne; rewrite nthm_amodes, Nat.add_0_r.
  apply Nat.eqb_neq in Hne; rewrite Hne; destruct (Nat.ltb o n); reflexivity.
Qed.

(** ** Steps *)

Definition sc_depth {md B M K L} (c : sc md B M K L) : nat :=
  match c with act e => ext_depth e | pas e => ext_depth e | shf e _ => ext_depth e end.

(** The binders gone under of the sort at [p]. *)
Fixpoint dsc_depth (m p : nat) : forall {S0 B M K L}, dsc S0 m B M K L -> nat :=
  match m with
  | 0 => fun _ _ _ _ _ _ => 0
  | S m => fun S0 B M K L x => match p with 0 => sc_depth (first x) | S p => dsc_depth m p (second x) end
  end.

Definition mout (md : mode) (B M : nat) : nat := match md with Pas => B | _ => M end.

Lemma sc_eqs {md B M K L} (c : sc md B M K L) : K = sc_depth c + B /\ L = sc_depth c + mout md B M.
Proof. destruct c; cbn; split; first [apply ext_depth_K|apply ext_depth_L]. Qed.

Lemma dsc_eqs m : forall p S0 B M K L (x : dsc S0 m B M K L), p < m ->
  get m p K = dsc_depth m p x + get m p B /\ get m p L = dsc_depth m p x + mout (nthm p S0) (get m p B) (get m p M).
Proof.
  induction m as [|m IH]; intros p S0 B M K L x Hp; [lia|].
  destruct p as [|p]; cbn [get dsc_depth nthm]; [exact (sc_eqs (first x))|apply IH; lia].
Qed.

Section Kd.
Context {n : nat}.

Lemma kd_eqs (t : list bool) {S0 B M K L} (y : kdesc (n := n) t S0 B M K L) g : nthb g t = true -> g < n ->
  get _ (cnt t g) K = dsc_depth _ (cnt t g) y + get n g B
  /\ get _ (cnt t g) L = dsc_depth _ (cnt t g) y + mout (nthm g S0) (get n g B) (get n g M).
Proof.
  intros Ht Hg; destruct (dsc_eqs _ (cnt t g) _ _ _ _ _ y (cnt_lt t n g Hg Ht)) as [E1 E2].
  rewrite get_restr in E1, E2 by exact Ht; rewrite get_restr in E2 by exact Ht.
  rewrite nthm_restrM in E2 by assumption; split; assumption.
Qed.

(** Two steps from the same scopes, from the same base in a sort, have
    gone under the same binders of it. *)
Lemma kd_depth_eq (t : list bool) {S1 B1 M1 S2 B2 M2 K L1 L2} (x1 : kdesc (n := n) t S1 B1 M1 K L1) (x2 : kdesc (n := n) t S2 B2 M2 K L2) g :
  nthb g t = true -> g < n -> get n g B1 = get n g B2 -> dsc_depth _ (cnt t g) x1 = dsc_depth _ (cnt t g) x2.
Proof.
  intros Ht Hg EB; destruct (kd_eqs t x1 g Ht Hg) as [E1 _]; destruct (kd_eqs t x2 g Ht Hg) as [E2 _]; lia.
Qed.

End Kd.

(** The depth of the same step, written with different (convertible)
    indices in different places, written alike, for [lia]. *)
Ltac dalign :=
  repeat match goal with
  | H1 : context [@dsc_depth ?m ?p ?S ?B ?M ?K ?L ?x], H2 : context [@dsc_depth ?m ?p ?S2 ?B2 ?M2 ?K2 ?L2 ?x] |- _ =>
      tryif constr_eq (@dsc_depth m p S B M K L x) (@dsc_depth m p S2 B2 M2 K2 L2 x) then fail
      else change (@dsc_depth m p S2 B2 M2 K2 L2 x) with (@dsc_depth m p S B M K L x) in H2
  | H1 : context [@dsc_depth ?m ?p ?S ?B ?M ?K ?L ?x] |- context [@dsc_depth ?m ?p ?S2 ?B2 ?M2 ?K2 ?L2 ?x] =>
      tryif constr_eq (@dsc_depth m p S B M K L x) (@dsc_depth m p S2 B2 M2 K2 L2 x) then fail
      else change (@dsc_depth m p S2 B2 M2 K2 L2 x) with (@dsc_depth m p S B M K L x)
  end.

Ltac dlia := dalign; lia.

(** ** At the root *)

(** Nothing active. *)
Fixpoint rhere0 (t : list bool) (n : nat) {struct n} :
  forall (B : vec n), dsc (restrM t n []) (cnt t n) (restr t n B) (restr t n B) (restr t n B) (restr t n B).
Proof.
  destruct n as [|n]; intros B; [exact tt|].
  cbn [cnt restr restrM hd hdm tlm] in *; destruct (hd t).
  - exact (pair (pas ext_here) (rhere0 (tl t) n (second B))).
  - exact (rhere0 (tl t) n (second B)).
Defined.

(** The sort [g] alone active, from [N] to [M]. *)
Fixpoint rhere1 (t : list bool) (n g : nat) {struct n} :
  forall (N M : nat) (B : vec n),
  dsc (restrM t n (actat g)) (cnt t n) (restr t n (upd n g N B)) (restr t n (upd n g M B))
      (restr t n (upd n g N B)) (restr t n (upd n g M B)).
Proof.
  destruct n as [|n]; intros N M B; [exact tt|].
  destruct g as [|g]; cbn [cnt restr restrM upd actat hd hdm tlm first second] in *; destruct (hd t).
  - exact (pair (act ext_here) (rhere0 (tl t) n (second B))).
  - exact (rhere0 (tl t) n (second B)).
  - exact (pair (pas ext_here) (rhere1 (tl t) n g N M (second B))).
  - exact (rhere1 (tl t) n g N M (second B)).
Defined.

(** A family's scopes [K], with sort [g]'s set to [k]. *)
Fixpoint kset (t : list bool) (n g k : nat) {struct n} : vec (cnt t n) -> vec (cnt t n) :=
  match n with
  | 0 => fun K => K
  | S n =>
      match hd t as b return vec (if b then S (cnt (tl t) n) else cnt (tl t) n) -> vec (if b then S (cnt (tl t) n) else cnt (tl t) n) with
      | true => fun K => match g with 0 => pair k (second K) | S g => pair (first K) (kset (tl t) n g k (second K)) end
      | false => fun K => match g with 0 => K | S g => kset (tl t) n g k K end
      end
  end.

(** The sort [g] alone active, from [N] to [M]; the others passive, from
    scope [0] to [K]'s. *)
Fixpoint rz (t : list bool) (n g : nat) {struct n} :
  forall (N M : nat) (K : vec (cnt t n)),
  dsc (restrM t n (actat g)) (cnt t n) (restr t n (upd n g N (zeros n))) (restr t n (upd n g M (zeros n)))
      (kset t n g N K) (kset t n g M K).
Proof.
  destruct n as [|n]; intros N M K; [exact tt|].
  destruct g as [|g]; cbn [cnt restr restrM upd actat kset zeros hd hdm tlm first second] in *; revert K; destruct (hd t); intros K.
  - exact (pair (act ext_here) (pz (tl t) n (second K))).
  - exact (pz (tl t) n K).
  - exact (pair (pas (ext0 (first K))) (rz (tl t) n g N M (second K))).
  - exact (rz (tl t) n g N M K).
Defined.

(** Every sort passive: those of [ti] at [Bi]'s scopes, the others from
    scope [0] to [KG]'s. *)
Fixpoint rpasv (ti tg : list bool) (n : nat) {struct n} :
  forall (Bi : vec (cnt ti n)) (KG : vec (cnt tg n)),
  dsc (restrM tg n []) (cnt tg n) (restr tg n (ext_vec ti n Bi (zeros n))) (restr tg n (ext_vec ti n Bi (zeros n)))
      (restr tg n (ext_vec ti n Bi (ext_vec tg n KG (zeros n)))) (restr tg n (ext_vec ti n Bi (ext_vec tg n KG (zeros n)))).
Proof.
  destruct n as [|n]; intros Bi KG; [exact tt|].
  cbn [cnt restr restrM ext_vec zeros hd hdm tlm first second] in *; revert Bi KG; destruct (hd ti), (hd tg); intros Bi KG.
  - exact (pair (pas ext_here) (rpasv (tl ti) (tl tg) n (second Bi) (second KG))).
  - exact (rpasv (tl ti) (tl tg) n (second Bi) KG).
  - exact (pair (pas (ext0 (first KG))) (rpasv (tl ti) (tl tg) n Bi (second KG))).
  - exact (rpasv (tl ti) (tl tg) n Bi KG).
Defined.

(** A substitution of sort [gi], its payloads' family's sorts [ti] at
    [Bi]'s scopes, on a family with sorts [tg] at [KG]'s: at the root, the
    other sorts passive, those not the payloads' from scope [0]. *)
Fixpoint rgen (ti tg : list bool) (n gi : nat) {struct n} :
  forall (N M : nat) (Bi : vec (cnt ti n)) (KG : vec (cnt tg n)),
  dsc (restrM tg n (actat gi)) (cnt tg n)
    (restr tg n (upd n gi N (ext_vec ti n Bi (zeros n)))) (restr tg n (upd n gi M (ext_vec ti n Bi (zeros n))))
    (restr tg n (upd n gi N (ext_vec ti n Bi (ext_vec tg n KG (zeros n)))))
    (restr tg n (upd n gi M (ext_vec ti n Bi (ext_vec tg n KG (zeros n))))).
Proof.
  destruct n as [|n]; intros N M Bi KG; [exact tt|].
  destruct gi as [|gi]; cbn [cnt restr restrM upd actat ext_vec zeros hd hdm tlm first second] in *;
    revert Bi KG; destruct (hd ti), (hd tg); intros Bi KG.
  - exact (pair (act ext_here) (rpasv (tl ti) (tl tg) n (second Bi) (second KG))).
  - exact (rpasv (tl ti) (tl tg) n (second Bi) KG).
  - exact (pair (act ext_here) (rpasv (tl ti) (tl tg) n Bi (second KG))).
  - exact (rpasv (tl ti) (tl tg) n Bi KG).
  - exact (pair (pas ext_here) (rgen (tl ti) (tl tg) n gi N M (second Bi) (second KG))).
  - exact (rgen (tl ti) (tl tg) n gi N M (second Bi) KG).
  - exact (pair (pas (ext0 (first KG))) (rgen (tl ti) (tl tg) n gi N M Bi (second KG))).
  - exact (rgen (tl ti) (tl tg) n gi N M Bi KG).
Defined.

(** The others' scopes [L] are past [B] (all but [g]'s; positions from [p]). *)
Fixpoint geb (g : nat) (t : list bool) (n p : nat) : vec n -> vec (cnt t n) -> bool :=
  match n with
  | 0 => fun _ _ => true
  | S n => fun B =>
      match hd t as b return vec (if b then S (cnt (tl t) n) else cnt (tl t) n) -> bool with
      | true => fun L => ((if Nat.eqb p g then true else Nat.leb (first B) (first L)) && geb g (tl t) n (S p) (second B) (second L))%bool
      | false => fun L => geb g (tl t) n (S p) (second B) L
      end
  end.

Lemma geb_nil g n : forall p B L, geb g [] n p B L = true.
Proof. induction n as [|n IH]; intros p B L; [reflexivity|apply IH]. Qed.

Lemma geb_spec g t n : forall p B L,
  geb g t n p B L = true <->
  (forall o, o < n -> nthb o t = true -> o + p <> g -> get n o B <= get (cnt t n) (cnt t o) L).
Proof.
  revert t; induction n as [|n IH]; intros t p B L; [split; [intros _ o Ho; lia|reflexivity]|].
  destruct t as [|b t].
  - split; [intros _ o _ Ho; rewrite nthb_nil in Ho; discriminate|intros _; apply geb_nil].
  - destruct b; cbn [geb hd tl] in *.
    + rewrite Bool.andb_true_iff, IH; split.
      * intros [H1 H2] [|o] Ho Hto Hne; cbn [get cnt nthb hd tl] in *.
        -- apply Nat.eqb_neq in Hne; rewrite Nat.add_0_l in Hne; rewrite Hne in H1. apply Nat.leb_le, H1.
        -- apply H2; [lia|exact Hto|lia].
      * intros H; split.
        -- destruct (Nat.eqb_spec p g); [reflexivity|]. apply Nat.leb_le.
           exact (H 0 ltac:(lia) eq_refl ltac:(lia)).
        -- intros o Ho Hto Hne; exact (H (S o) ltac:(lia) Hto ltac:(lia)).
    + rewrite IH; split.
      * intros H [|o] Ho Hto Hne; cbn [get cnt nthb hd tl] in *; [discriminate|].
        apply H; [lia|exact Hto|lia].
      * intros H o Ho Hto Hne; exact (H (S o) ltac:(lia) Hto ltac:(lia)).
Qed.

(** The sort [g] active from [k] to its scope in [L], the others shifted
    from [B] to theirs. *)
Fixpoint rpay (g : nat) (t : list bool) (n p : nat) {struct n} :
  forall (B : vec n) (L : vec (cnt t n)), Is_true_s (geb g t n p B L) ->
  dsc (restrM t n (amodes g p n)) (cnt t n) (restr t n B) (restr t n (ext_vec t n L B)) (restr t n B) L.
Proof.
  destruct n as [|n]; intros B L H; [exact tt|].
  cbn [cnt restr restrM ext_vec geb amodes hd hdm tlm first second] in *; revert L H; destruct (hd t); intros L H.
  - exact (pair (match Nat.eqb p g as b
                       return Is_true_s ((if b then true else Nat.leb (first B) (first L)) && geb g (tl t) n (S p) (second B) (second L))%bool ->
                              sc (if b then Act else Shf) (first B) (first L) (first B) (first L) with
                 | true => fun _ => act ext_here
                 | false => fun H => shf ext_here (Is_true_s_andl _ _ H)
                 end H)
                (rpay g (tl t) n (S p) (second B) (second L) (Is_true_s_andr _ _ H))).
  - exact (rpay g (tl t) n (S p) (second B) L H).
Defined.

Lemma geb_upd g t n k B L : geb g t n 0 B L = true -> geb g t n 0 (upd n g k B) L = true.
Proof.
  rewrite !geb_spec; intros H o Ho Hto Hne; rewrite Nat.add_0_r in Hne.
  rewrite get_upd; apply Nat.eqb_neq in Hne as Hne'; rewrite Hne'. apply H; [exact Ho|exact Hto|lia].
Qed.

(** ** Substitution by an adjustment *)
Section ASub.
Context {n : nat} (sig : list (fam n)) (gi : nat).
Local Notation Fi := (rfam sig (Own gi)).
Local Notation t := (f_mask Fi).
Context (Ht : Is_true_s (nthb gi t)) (Bo : vec n) (cs : ctors sig 0) (kl : klt sig Fi).

Lemma gi_lt : gi < n.
Proof. exact (f_mask_lt _ _ (Is_true_s_elim Ht)). Qed.

(** Payloads: terms of the family, the other sorts' scopes [Bo]. *)
Definition pterm (k : nat) : Type := f_fam Fi @ restr t n (upd n gi k Bo).

(** What the adjustment's morphism needs of a step: the binders of the
    sort crossed, and the other sorts' scopes past the payloads'. *)
Record dstep (Kx L0 : nat) (K L : vec (cnt t n)) : Type := mkd {
  de : vext Kx L0 (get _ (cnt t gi) K) (get _ (cnt t gi) L);
  dge : Is_true_s (geb gi t n 0 Bo L) }.
Arguments mkd {Kx L0 K L} de dge.
Arguments de {Kx L0 K L} _.
Arguments dge {Kx L0 K L} _.

Definition vres (K L : vec (cnt t n)) (rv : rvar) (H : Is_true_s (wf_var (get _ (cnt t gi) L) rv)) : f_fam Fi @ L :=
  cg sig cs gi L (mk_var rv H).

Lemma get_gi k : get n gi (upd n gi k Bo) = k.
Proof. rewrite get_upd, Nat.eqb_refl; pose proof gi_lt as H; apply Nat.ltb_lt in H; rewrite H; reflexivity. Qed.

(** *** At the top: [gi] from [N] to [M], the others passive *)
Section Top.
Context {N M : nat} {K' L' : vec (cnt t n)} (x : kdesc t (actat gi) (upd n gi N Bo) (upd n gi M Bo) K' L').

Lemma top_K : Is_true_s (Nat.eqb (get _ (cnt t gi) K') (dsc_depth _ (cnt t gi) x + N)).
Proof.
  apply Is_true_s_intro, Nat.eqb_eq; rewrite (proj1 (kd_eqs t x gi (Is_true_s_elim Ht) gi_lt)), get_gi; reflexivity.
Qed.

Lemma top_L : Is_true_s (Nat.eqb (get _ (cnt t gi) L') (dsc_depth _ (cnt t gi) x + M)).
Proof.
  apply Is_true_s_intro, Nat.eqb_eq; rewrite (proj2 (kd_eqs t x gi (Is_true_s_elim Ht) gi_lt)), nthm_actat, Nat.eqb_refl; cbn [mout].
  rewrite get_gi; reflexivity.
Qed.

Lemma top_ge : Is_true_s (geb gi t n 0 Bo L').
Proof.
  apply Is_true_s_intro, geb_spec; intros o Ho Hto Hne; rewrite Nat.add_0_r in Hne.
  rewrite (proj2 (kd_eqs t x o Hto Ho)), nthm_actat; apply Nat.eqb_neq in Hne; rewrite Hne; cbn [mout].
  rewrite get_upd, Hne; lia.
Qed.

Definition top_step : dstep N M K' L' := mkd (mkvext (dsc_depth _ (cnt t gi) x) top_K top_L) top_ge.

End Top.

(** *** Under a payload: [gi] by the payload's own adjustment, the others
    shifted *)
Section Pay.
Context {k : nat} {L : vec (cnt t n)} (Hg : Is_true_s (geb gi t n 0 Bo L)) {K' L' : vec (cnt t n)}
  (x : kdesc t (amodes gi 0 n) (upd n gi k Bo) (ext_vec t n L (upd n gi k Bo)) K' L').

Lemma pay_K : Is_true_s (Nat.eqb (get _ (cnt t gi) K') (dsc_depth _ (cnt t gi) x + k)).
Proof.
  apply Is_true_s_intro, Nat.eqb_eq; rewrite (proj1 (kd_eqs t x gi (Is_true_s_elim Ht) gi_lt)), get_gi; reflexivity.
Qed.

Lemma pay_L : Is_true_s (Nat.eqb (get _ (cnt t gi) L') (dsc_depth _ (cnt t gi) x + get _ (cnt t gi) L)).
Proof.
  apply Is_true_s_intro, Nat.eqb_eq; rewrite (proj2 (kd_eqs t x gi (Is_true_s_elim Ht) gi_lt)), nthm_amodes, Nat.add_0_r, Nat.eqb_refl.
  pose proof gi_lt as H; apply Nat.ltb_lt in H; rewrite H; cbn [mout].
  rewrite get_ext_vec, (Is_true_s_elim Ht); reflexivity.
Qed.

Lemma pay_ge : Is_true_s (geb gi t n 0 Bo L').
Proof.
  pose proof (proj1 (geb_spec _ _ _ _ _ _) (Is_true_s_elim Hg)) as HG.
  apply Is_true_s_intro, geb_spec; intros o Ho Hto Hne; rewrite Nat.add_0_r in *.
  rewrite (proj2 (kd_eqs t x o Hto Ho)), nthm_amodes, Nat.add_0_r; apply Nat.eqb_neq in Hne as Hne'; rewrite Hne'.
  apply Nat.ltb_lt in Ho as Ho'; rewrite Ho'; cbn [mout].
  rewrite get_ext_vec, Hto. specialize (HG o Ho Hto ltac:(lia)); lia.
Qed.

Definition pay_step : dstep k (get _ (cnt t gi) L) K' L' := mkd (mkvext (dsc_depth _ (cnt t gi) x) pay_K pay_L) pay_ge.

End Pay.

(** The payload's substitution: by its morphism [m], the others shifted. *)
Definition nsub {L} (k : nat) (Hg : Is_true_s (geb gi t n 0 Bo L))
    (m : forall K' L', dstep k (get _ (cnt t gi) L) K' L' -> var (get _ (cnt t gi) K') -> f_fam Fi @ L')
    : subm sig t gi (restr t n (upd n gi k Bo)) L :=
  mksub (amodes gi 0 n) (upd n gi k Bo) (ext_vec t n L (upd n gi k Bo))
    (fun K' L' x v => m K' L' (pay_step Hg x) v)
    (rpay gi t n 0 (upd n gi k Bo) L (Is_true_s_intro (geb_upd _ _ _ _ _ _ (Is_true_s_elim Hg))))
    (only_amodes gi n).

Definition pres Kx L0 K L (d : dstep Kx L0 K L) (u : {k & pterm k})
    (m : forall K' L', dstep (projT1 u) (get _ (cnt t gi) L) K' L' -> var (get _ (cnt t gi) K') -> f_fam Fi @ L')
    : f_fam Fi @ L :=
  kl gi _ _ (nsub (projT1 u) (dge d) m) (projT2 u).

Definition dext Kx L0 K L (d : dstep Kx L0 K L) : vext Kx L0 (get _ (cnt t gi) K) (get _ (cnt t gi) L) := de d.

(** The morphism of a raw adjustment, at [s] more binders. *)
Definition ag0 :=
  ggapply0 (term := pterm) (fun K : vec (cnt t n) => get _ (cnt t gi) K) (fun L : vec (cnt t n) => get _ (cnt t gi) L)
    dstep dext (fun K L => f_fam Fi @ L) vres pres.

(** The morphism of a scoped adjustment. *)
Definition amorph {N M} (a : adj pterm N M) :=
  gtop (term := pterm) (fun K : vec (cnt t n) => get _ (cnt t gi) K) (fun L : vec (cnt t n) => get _ (cnt t gi) L)
    dstep dext (fun K L => f_fam Fi @ L) vres pres a.

(** The raw substitution by [a]. *)
Definition araw {N M} (a : adj pterm N M) : raw sig gi :=
  mkraw (actat gi) (upd n gi N Bo) (upd n gi M Bo) (fun K' L' x v => amorph a K' L' (top_step x) v) (only_actat gi n).

(** Substitution by [a], on any family. *)
Definition asub {N M} (a : adj pterm N M) (F : fref n) :
    subr sig F gi (restr (f_mask (rfam sig F)) n (upd n gi N Bo)) (restr (f_mask (rfam sig F)) n (upd n gi M Bo)) :=
  rsub (araw a) (rhere1 (f_mask (rfam sig F)) n gi N M Bo).

End ASub.

Arguments mkd {n sig gi Bo Kx L0 K L} de dge.
Arguments de {n sig gi Bo Kx L0 K L} _.
Arguments dge {n sig gi Bo Kx L0 K L} _.

(** Substitution by [a] on a family [G] at scopes [KG], the payloads at
    [Bi]'s (the other sorts of [G] from scope [0]). *)
Definition gsub {n} (sig : list (fam n)) (gi : nat) (Ht : Is_true_s (nthb gi (f_mask (rfam sig (Own gi)))))
    (Bi : vec (cnt (f_mask (rfam sig (Own gi))) n)) (cs : ctors sig 0) (kl : klt sig (rfam sig (Own gi))) {N M}
    (a : adj (pterm sig gi (ext_vec (f_mask (rfam sig (Own gi))) n Bi (zeros n))) N M) (G : fref n) (KG : vec (cnt (f_mask (rfam sig G)) n)) :
    subr sig G gi
      (restr (f_mask (rfam sig G)) n (upd n gi N (ext_vec (f_mask (rfam sig (Own gi))) n Bi (ext_vec (f_mask (rfam sig G)) n KG (zeros n)))))
      (restr (f_mask (rfam sig G)) n (upd n gi M (ext_vec (f_mask (rfam sig (Own gi))) n Bi (ext_vec (f_mask (rfam sig G)) n KG (zeros n))))) :=
  rsub (araw sig gi Ht (ext_vec (f_mask (rfam sig (Own gi))) n Bi (zeros n)) cs kl a) (rgen (f_mask (rfam sig (Own gi))) (f_mask (rfam sig G)) n gi N M Bi KG).

(** Only the adjustment is explicit: what [cbn] leaves of a
    substitution reads [kl (asub a) t], [kl (gsub a) t]. *)
Arguments asub {n sig gi Ht Bo cs kl N M} a {F}.
Arguments gsub {n sig gi Ht Bi cs kl N M} a {G KG}.

