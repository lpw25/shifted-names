(** * The display means the word

    [HDisplay.display] turns a normal form into an expression with
    shared definitions.  Here: in every comprehension model consistent
    with the facts, the expression means the word, given that each
    shared definition's atom means the definition ([display_sound]).

    Each cell is shown from its step and the rest of its word; the proof
    reads words off the table as [HRefine] does ([RId]), with references
    to shared definitions read through an environment [ρ] that agrees
    with the cells shown before them. *)

From Stdlib Require Import List PArith NArith Bool FMapPositive Arith Lia.
From ShiftedNames.Core Require Import Label Normalise KnownOrder Comp CSound HRefine HConcrete.
From ShiftedNames.Core Require HNorm CNorm HDisplay CRange.
Import ListNotations.

Section Sound.

Variable F : order.
Variable M : cmodel.
Hypothesis HM : ccons F M.

Local Abbreviation U := (cU M).
Local Abbreviation wden := (@wden M).
Local Abbreviation vden := (@vden M).
Local Abbreviation sden := (@sden M).
Local Abbreviation wpre := (CSound.wpre M).

(** Term atoms below [nt], adjustment atoms below [base]: what is read
    off the normal form is in range ([CRange]). *)
Variables (base nt : nat).
Local Abbreviation WOk := (CRange.WOk nt base).
Local Abbreviation SOk := (CRange.SOk nt base).
Local Abbreviation VOk := (CRange.VOk nt base).

Lemma WOk_cons s w : WOk (s :: w) <-> SOk s /\ WOk w.
Proof. split; [intros H; inversion H; split; assumption|intros [H1 H2]; constructor; assumption]. Qed.

(** ** Reading cells *)

Lemma RId_func T i cw cw' : Inv T -> RId T i cw -> RId T i cw' -> cw = cw'.
Proof. intros I H1 H2; apply (proj1 (R_func T I) i cw H1 cw' H2). Qed.

Lemma RId_cell T i s t cw : Inv T -> HDisplay.cell T i = Some (s, t) -> RId T i cw ->
  exists cs ct, cw = cs :: ct /\ RStep T s cs /\ RId T t ct.
Proof.
  intros I E H; unfold HDisplay.cell in E; fold (cellof T i) in E.
  inversion H as [|i0 s0 t0 cs ct Hc Hs Ht]; subst; [destruct (inv_next T I 1 _ E) as [_ N]; contradiction|].
  rewrite E in Hc; injection Hc as <- <-; exists cs, ct; auto.
Qed.

Lemma RId_nocell T i cw : HDisplay.cell T i = None -> RId T i cw -> cw = [].
Proof.
  intros E H; unfold HDisplay.cell in E; fold (cellof T i) in E.
  inversion H as [|i0 s0 t0 cs ct Hc]; subst; [reflexivity|rewrite E in Hc; discriminate].
Qed.

(** ** Showing cells *)

(** References to shared definitions, [base + k], read through [ρ]. *)
Definition upd (ρ : nat -> U -> U) : cmodel :=
  mk_cmodel U (cA M) (@cpop M) (@chd M) (@cpush M) (cpop_push M) (chd_push M) (cpush_pop M)
    (fun n x => if Nat.leb base n then ρ (n - base) x else catom n x) (@cterm M) (@csym M).

Definition dden (ρ : nat -> U -> U) (d : aexp) (c : U) : U := @ca (upd ρ) d c.

Lemma dden_acomp ρ r x c : dden ρ (HDisplay.acomp r x) c = dden ρ x (dden ρ r c).
Proof. destruct r; reflexivity. Qed.

Lemma dden_atom_real ρ a (Y : U) : a < base -> dden ρ (AAtom a) Y = catom a Y.
Proof.
  intros L; unfold dden; cbn [ca upd catom].
  replace (Nat.leb base a) with false by (symmetry; apply Nat.leb_gt, L); reflexivity.
Qed.

Lemma dden_ref ρ k (Y : U) : dden ρ (AAtom (base + k)) Y = ρ k Y.
Proof.
  unfold dden; cbn [ca upd catom].
  replace (Nat.leb base (base + k)) with true by (symmetry; apply Nat.leb_le; lia).
  replace (base + k - base) with k by lia; reflexivity.
Qed.

(** All atoms below [n]: real atoms below [base], references below [n]. *)
Fixpoint alt (n : nat) (d : aexp) : Prop :=
  match d with
  | AId => True
  | AAtom a => a < n
  | ACompose a b => alt n a /\ alt n b
  | AOuter _ a | ALift _ a => alt n a
  | AInner _ t a => tlt n t /\ alt n a
  end
with tlt (n : nat) (t : texp) : Prop :=
  match t with
  | TVarE _ _ _ => True
  | TBindE _ p => alt n p
  | TShiftE _ t => tlt n t
  | TLookE _ _ _ a => alt n a
  end.

Lemma alt_mono n n' : n <= n' ->
  (forall d, alt n d -> alt n' d) /\ (forall t, tlt n t -> tlt n' t).
Proof. intros L; apply exp_mind; cbn; intros; try tauto; lia. Qed.

Lemma alt_acomp n r x : alt n r -> alt n x -> alt n (HDisplay.acomp r x).
Proof. destruct r; cbn; tauto. Qed.

Lemma aok_acomp r x : aok nt r = true -> aok nt x = true -> aok nt (HDisplay.acomp r x) = true.
Proof. intros H1 H2; destruct r; cbn [HDisplay.acomp aok] in *; rewrite ?H1, ?H2; try reflexivity; exact H2. Qed.

(** ** Runs of entries *)

Definition sform_c (ts : list (lexp * nat)) : CNorm.cword :=
  map (fun '(h, u) => CNorm.SE h (CNorm.VTerm u [])) ts.

Lemma wden_wpre w (x : U) : wden w x = wpre w x x.
Proof. induction w as [|t w IH]; cbn; [reflexivity|rewrite IH; reflexivity]. Qed.

Lemma sform_wpre ts cp (c Z : U) :
  wpre (map (fun '(h, u) => CNorm.SE h (CNorm.VTerm u cp)) ts) Z c = wpre (sform_c ts) Z (wden cp c).
Proof.
  induction ts as [|[h u] ts IH]; cbn [map CSound.wpre sform_c]; [reflexivity|].
  rewrite IH; cbn [sden]; rewrite !CSound.vden_term; reflexivity.
Qed.

Lemma lead_pay_spec T p cp : Inv T -> RId T p cp -> forall fuel j cj ts, RId T j cj ->
  HDisplay.lead_pay T fuel j p = Some ts ->
  cj = map (fun '(h, u) => CNorm.SE h (CNorm.VTerm u cp)) ts ++ cp.
Proof.
  intros I Hp; induction fuel as [|f IH]; intros j cj ts Hj E; cbn [HDisplay.lead_pay] in E; [discriminate|].
  destruct (Pos.eqb j p) eqn:Ej.
  - injection E as <-; apply Pos.eqb_eq in Ej; subst j; cbn; apply (RId_func T p _ _ I Hj Hp).
  - unfold HDisplay.cell in E; fold (cellof T j) in E.
    destruct (cellof T j) as [[[h [g k|u q|g k x]|h|a] t]|] eqn:Ec; try discriminate.
    destruct (Pos.eqb q p) eqn:Eq; [|discriminate]; apply Pos.eqb_eq in Eq; subst q.
    destruct (HDisplay.lead_pay T f t p) as [ts'|] eqn:E1; [|discriminate]; injection E as <-.
    inversion Hj as [|j0 s t0 cs cw Hc Hs Ht]; subst; [destruct (inv_next T I 1 _ Ec) as [_ N]; contradiction|].
    rewrite Ec in Hc; injection Hc as <- <-.
    inversion Hs as [h0 v0 cv Hv| |]; subst; inversion Hv as [|u1 p1 cq Hq|]; subst.
    rewrite (RId_func T p _ _ I Hq Hp), (IH t cw ts' Ht E1); reflexivity.
Qed.

Lemma dden_sform ρ ts (Y : U) : dden ρ (HDisplay.sform ts) Y = wden (sform_c ts) Y.
Proof.
  induction ts as [|[h u] ts IH]; [reflexivity|].
  change (cpush h (dden ρ (HDisplay.sform ts) Y) (cterm u Y)
          = cpush h (wden (sform_c ts) Y) (vden (CNorm.VTerm u []) Y)).
  rewrite IH, CSound.vden_term; reflexivity.
Qed.

Lemma alt_sform n ts : alt n (HDisplay.sform ts).
Proof. induction ts as [|[h u] ts IH]; cbn; tauto. Qed.

Lemma aok_sform ts : Forall (fun hu => snd hu < nt) ts -> aok nt (HDisplay.sform ts) = true.
Proof.
  induction ts as [|[h u] ts IH]; intros H; [reflexivity|]; inversion H; subst; cbn in *.
  apply andb_true_iff; split; [apply andb_true_iff; split; [apply Nat.ltb_lt; assumption|reflexivity]|apply IH; assumption].
Qed.

Lemma WOk_app w1 w2 : WOk (w1 ++ w2) <-> WOk w1 /\ WOk w2.
Proof. unfold CRange.WOk; rewrite Forall_app; tauto. Qed.

(** A run read off the cells: its entries, and what the word means. *)
Lemma run_spec T fuel i ci ts p : Inv T -> RId T i ci -> WOk ci ->
  HDisplay.lead_pay T fuel i p = Some ts ->
  exists cp, RId T p cp /\ WOk cp /\ Forall (fun hu => snd hu < nt) ts /\
    forall c, wden ci c = wden (sform_c ts) (wden cp c).
Proof.
  intros I Hi Oi E.
  assert (Hp : exists cp, RId T p cp).
  { clear Oi; revert i ci ts Hi E; induction fuel as [|f IH]; intros i ci ts Hi E; cbn [HDisplay.lead_pay] in E; [discriminate|].
    destruct (Pos.eqb i p) eqn:Ei; [apply Pos.eqb_eq in Ei; subst; exists ci; exact Hi|].
    unfold HDisplay.cell in E; fold (cellof T i) in E.
    destruct (cellof T i) as [[[h [g k|u q|g k x]|h|a] t]|] eqn:Ec; try discriminate.
    destruct (Pos.eqb q p); [|discriminate].
    destruct (HDisplay.lead_pay T f t p) as [ts'|] eqn:E1; [|discriminate].
    inversion Hi as [|j0 s t0 cs cw Hc Hs Ht]; subst; [destruct (inv_next T I 1 _ Ec) as [_ N]; contradiction|].
    rewrite Ec in Hc; injection Hc as <- <-; apply (IH t cw ts' Ht E1). }
  destruct Hp as [cp Hp].
  pose proof (lead_pay_spec T p cp I Hp fuel i ci ts Hi E) as Eci.
  rewrite Eci in Oi; apply WOk_app in Oi as [Oe Oq].
  exists cp; split; [exact Hp|split; [exact Oq|split]].
  - clear Eci E; revert Oe; induction ts as [|[h1 u1] l IHl]; intros Oe; [constructor|].
    cbn in Oe; apply WOk_cons in Oe as [O1 Oe]; constructor; [|apply IHl, Oe].
    inversion O1 as [? ? Ov| |]; subst; inversion Ov; subst; assumption.
  - intros c; rewrite Eci, CSound.wden_app, sform_wpre; symmetry; apply wden_wpre.
Qed.

Section Cells.

Variable T : HNorm.st.
Hypothesis I : Inv T.
Variables (shr : bool) (cnt : PositiveMap.t nat) (grp : PositiveMap.t positive).

Local Abbreviation dref := (HDisplay.dref T base shr cnt grp).
Local Abbreviation dbody := (HDisplay.dbody T base shr cnt grp).
Local Abbreviation dval := (HDisplay.dval T base shr cnt grp).

(** An environment agrees with the shared definitions before [n]. *)
Definition Agree (D : HDisplay.dstate) (ρ : nat -> U -> U) (n : nat) : Prop :=
  forall k i d, nth_error (rev (HDisplay.ddefs D)) k = Some (i, d) -> k < n ->
    forall ci, RId T i ci -> forall c, ρ k c = wden ci c.

(** What a cell is shown as means its word. *)
Definition Shows (D : HDisplay.dstate) (n : nat) (i : positive) (r : aexp) : Prop :=
  alt (base + n) r /\ aok nt r = true /\
  forall ρ, Agree D ρ n -> forall ci, RId T i ci -> forall c, dden ρ r c = wden ci c.

Record DInv (D : HDisplay.dstate) : Prop := {
  di_len : length (HDisplay.ddefs D) = HDisplay.dn D;
  di_defs : forall k i d, nth_error (rev (HDisplay.ddefs D)) k = Some (i, d) -> Shows D k i d;
  di_memo : forall i r, PositiveMap.find i (HDisplay.dmemo D) = Some r -> Shows D (HDisplay.dn D) i r
}.

Definition DExt (D D' : HDisplay.dstate) : Prop :=
  (forall i r, PositiveMap.find i (HDisplay.dmemo D) = Some r -> PositiveMap.find i (HDisplay.dmemo D') = Some r) /\
  HDisplay.dn D <= HDisplay.dn D' /\
  (forall k x, nth_error (rev (HDisplay.ddefs D)) k = Some x -> nth_error (rev (HDisplay.ddefs D')) k = Some x).

Lemma DExt_refl D : DExt D D.
Proof. split; [auto|split; auto]. Qed.

Lemma DExt_trans D1 D2 D3 : DExt D1 D2 -> DExt D2 D3 -> DExt D1 D3.
Proof. intros [M1 [N1 L1]] [M2 [N2 L2]]; split; [auto|split; [lia|auto]]. Qed.

Lemma Agree_mono D D' ρ n n' : DExt D D' -> n <= n' -> Agree D' ρ n' -> Agree D ρ n.
Proof. intros [_ [_ L]] Ln A k i d E Lk; apply (A k i d (L _ _ E)); lia. Qed.

Lemma Shows_mono D D' n n' i r : DExt D D' -> n <= n' -> Shows D n i r -> Shows D' n' i r.
Proof.
  intros X Ln [Ar [Kr Sr]]; split; [apply (proj1 (alt_mono (base + n) (base + n') ltac:(lia))), Ar|split; [exact Kr|]].
  intros ρ A; apply Sr, (Agree_mono D D' ρ n n' X Ln A).
Qed.

(** A memo entry that is not a shared definition. *)
Lemma memo_spec D i d : DInv D -> PositiveMap.find i (HDisplay.dmemo D) = None -> Shows D (HDisplay.dn D) i d ->
  let D' := HDisplay.mk_dstate (PositiveMap.add i d (HDisplay.dmemo D)) (HDisplay.ddefs D) (HDisplay.dn D) in
  DInv D' /\ DExt D D'.
Proof.
  intros [L Ds Ms] N Sd D'.
  assert (X : DExt D D') by (split; [intros i' r E; cbn; rewrite PositiveMap.gso by congruence; exact E|split; cbn; auto]).
  split; [|exact X]; constructor; cbn [D' HDisplay.ddefs HDisplay.dn HDisplay.dmemo]; [exact L| |].
  - intros k i' d' E; apply (Shows_mono D D' k k i' d' X (le_n _)), Ds, E.
  - intros i' r E; destruct (Pos.eq_dec i' i) as [->|Ni].
    + rewrite PositiveMap.gss in E; injection E as <-; apply (Shows_mono D D' _ _ i d X (le_n _) Sd).
    + rewrite PositiveMap.gso in E by exact Ni; apply (Shows_mono D D' _ _ i' r X (le_n _)), Ms, E.
Qed.

(** A new shared definition. *)
Lemma share_spec D i d : DInv D -> PositiveMap.find i (HDisplay.dmemo D) = None -> Shows D (HDisplay.dn D) i d ->
  let r := AAtom (base + HDisplay.dn D) in
  let D' := HDisplay.mk_dstate (PositiveMap.add i r (HDisplay.dmemo D)) ((i, d) :: HDisplay.ddefs D) (S (HDisplay.dn D)) in
  DInv D' /\ DExt D D' /\ Shows D' (HDisplay.dn D') i r.
Proof.
  intros [L Ds Ms] N Sd r D'.
  assert (Lr : length (rev (HDisplay.ddefs D)) = HDisplay.dn D) by (rewrite length_rev; exact L).
  assert (Old : forall k x, nth_error (rev (HDisplay.ddefs D)) k = Some x -> nth_error (rev (HDisplay.ddefs D')) k = Some x).
  { intros k x E; cbn [D' HDisplay.ddefs rev]; rewrite nth_error_app1; [exact E|].
    apply nth_error_Some; rewrite E; discriminate. }
  assert (New : nth_error (rev (HDisplay.ddefs D')) (HDisplay.dn D) = Some (i, d)).
  { cbn [D' HDisplay.ddefs rev]; rewrite nth_error_app2 by lia; rewrite Lr, Nat.sub_diag; reflexivity. }
  assert (X : DExt D D') by (split; [intros i' r' E; cbn; rewrite PositiveMap.gso by congruence; exact E|split; [cbn; lia|exact Old]]).
  assert (Sr : Shows D' (HDisplay.dn D') i r).
  { split; [cbn; lia|split; [reflexivity|]].
    intros ρ A ci H c; unfold r; rewrite dden_ref; apply (A _ i d New); [cbn; lia|exact H]. }
  split; [|split; [exact X|exact Sr]].
  constructor; cbn [D' HDisplay.ddefs HDisplay.dn HDisplay.dmemo]; [cbn; rewrite L; reflexivity| |].
  - intros k i' d' E; destruct (Nat.lt_ge_cases k (HDisplay.dn D)) as [Lk|Lk].
    + assert (E0 : nth_error (rev (HDisplay.ddefs D)) k = Some (i', d')).
      { cbn [rev] in E; rewrite nth_error_app1 in E by lia; exact E. }
      apply (Shows_mono D D' k k i' d' X (le_n _)), Ds, E0.
    + assert (Ek : k = HDisplay.dn D).
      { apply Nat.le_antisymm; [|exact Lk]; apply Nat.lt_succ_r.
        replace (S (HDisplay.dn D)) with (length (rev (HDisplay.ddefs D'))) by (rewrite length_rev; cbn; lia).
        apply nth_error_Some; change (rev ((i, d) :: HDisplay.ddefs D)) with (rev (HDisplay.ddefs D')) in E; rewrite E; discriminate. }
      subst k; change (rev ((i, d) :: HDisplay.ddefs D)) with (rev (HDisplay.ddefs D')) in E; rewrite New in E.
      injection E as <- <-; apply (Shows_mono D D' _ _ i d X (le_n _) Sd).
  - intros i' r' E; destruct (Pos.eq_dec i' i) as [->|Ni].
    + rewrite PositiveMap.gss in E; injection E as <-; exact Sr.
    + rewrite PositiveMap.gso in E by exact Ni; apply (Shows_mono D D' _ _ i' r' X (le_S _ _ (le_n _))), Ms, E.
Qed.

Lemma dref_S f i D : dref (S f) i D =
  match PositiveMap.find i (HDisplay.dmemo D) with
  | Some r => Some (r, D)
  | None =>
      match dbody f i D with
      | Some (d, D1) =>
          match PositiveMap.find i (HDisplay.dmemo D1) with
          | Some r => Some (r, D1)
          | None =>
              if HDisplay.many cnt i then
                if shr && negb (HDisplay.trivial d) then
                  Some (AAtom (base + HDisplay.dn D1),
                        HDisplay.mk_dstate (PositiveMap.add i (AAtom (base + HDisplay.dn D1)) (HDisplay.dmemo D1))
                          ((i, d) :: HDisplay.ddefs D1) (S (HDisplay.dn D1)))
                else Some (d, HDisplay.mk_dstate (PositiveMap.add i d (HDisplay.dmemo D1)) (HDisplay.ddefs D1) (HDisplay.dn D1))
              else Some (d, D1)
          end
      | None => None
      end
  end.
Proof. reflexivity. Qed.

Lemma dbody_S f i D : dbody (S f) i D =
  match HDisplay.cell T i with
  | None => Some (AId, D)
  | Some (HNorm.SA a, t) => match dref f t D with Some (r, D1) => Some (HDisplay.acomp r (AAtom a), D1) | None => None end
  | Some (HNorm.SW h, t) => match dref f t D with Some (r, D1) => Some (HDisplay.acomp r (AOuter h AId), D1) | None => None end
  | Some (HNorm.SE h v, t) =>
      match match PositiveMap.find i grp with
            | Some p => match HDisplay.lead_pay T f i p with Some ((_ :: _) as ts) => Some (ts, p) | _ => None end
            | None => None end with
      | Some (ts, p) => match dref f p D with Some (r, D1) => Some (HDisplay.acomp r (HDisplay.sform ts), D1) | None => None end
      | None =>
          match dval f v D with
          | Some (tv, D1) => match dref f t D1 with Some (r, D2) => Some (AInner h tv r, D2) | None => None end
          | None => None
          end
      end
  end.
Proof. reflexivity. Qed.

Lemma dval_S f v D : dval (S f) v D =
  match v with
  | HNorm.VVar g o j => Some (TVarE g o j, D)
  | HNorm.VTerm u p => match dref f p D with Some (r, D1) => Some (TBindE u r, D1) | None => None end
  | HNorm.VLook g o j x => match dref f x D with Some (r, D1) => Some (TLookE g o j r, D1) | None => None end
  end.
Proof. reflexivity. Qed.

Lemma disp_spec : forall fuel,
  (forall i D r D', DInv D -> (exists ci, RId T i ci /\ WOk ci) -> dref fuel i D = Some (r, D') ->
     DInv D' /\ DExt D D' /\ Shows D' (HDisplay.dn D') i r)
  /\ (forall i D r D', DInv D -> (exists ci, RId T i ci /\ WOk ci) -> dbody fuel i D = Some (r, D') ->
     DInv D' /\ DExt D D' /\ Shows D' (HDisplay.dn D') i r)
  /\ (forall v cv D t D', DInv D -> RVal T v cv -> VOk cv -> dval fuel v D = Some (t, D') ->
     DInv D' /\ DExt D D' /\ tlt (base + HDisplay.dn D') t /\ tok nt t = true /\
     forall ρ, Agree D' ρ (HDisplay.dn D') -> forall c, @ct (upd ρ) t c = vden cv c).
Proof.
  induction fuel as [|f IH]; [repeat split; intros; discriminate|].
  destruct IH as [IHr [IHb IHv]]; split; [|split].
  - (* dref *)
    intros i D r D' DI Hi E; rewrite dref_S in E.
    destruct (PositiveMap.find i (HDisplay.dmemo D)) as [r0|] eqn:Fm.
    + injection E as <- <-; split; [exact DI|split; [apply DExt_refl|apply (di_memo D DI i r0 Fm)]].
    + destruct (dbody f i D) as [[d D1]|] eqn:Eb; [|discriminate].
      destruct (IHb i D d D1 DI Hi Eb) as [DI1 [X1 Sd]].
      destruct (PositiveMap.find i (HDisplay.dmemo D1)) as [r1|] eqn:Fm1.
      * injection E as <- <-; split; [exact DI1|split; [exact X1|apply (di_memo D1 DI1 i r1 Fm1)]].
      * destruct (HDisplay.many cnt i); [destruct (shr && negb (HDisplay.trivial d))|].
        -- injection E as <- <-; destruct (share_spec D1 i d DI1 Fm1 Sd) as [DI2 [X2 S2]].
           split; [exact DI2|split; [apply (DExt_trans _ _ _ X1 X2)|exact S2]].
        -- injection E as <- <-; destruct (memo_spec D1 i d DI1 Fm1 Sd) as [DI2 X2].
           split; [exact DI2|split; [apply (DExt_trans _ _ _ X1 X2)|apply (Shows_mono D1 _ _ _ i d X2 (le_n _) Sd)]].
        -- injection E as <- <-; split; [exact DI1|split; [exact X1|exact Sd]].
  - (* dbody *)
    intros i D r D' DI [ci [Hi Oi]] E; rewrite dbody_S in E.
    destruct (HDisplay.cell T i) as [[s t]|] eqn:Ec.
    2:{ injection E as <- <-; split; [exact DI|split; [apply DExt_refl|split; [exact Logic.I|split; [reflexivity|]]]].
        intros ρ A ci' H c; rewrite (RId_nocell T i ci' Ec H); reflexivity. }
    destruct (RId_cell T i s t ci I Ec Hi) as [cs [cw0 [-> [Hs Ht]]]].
    apply WOk_cons in Oi as [Os Ot].
    assert (Same : forall ci', RId T i ci' -> ci' = cs :: cw0) by (intros ci' H; apply (RId_func T i _ _ I H Hi)).
    destruct s as [h v|h|a].
    + destruct (match PositiveMap.find i grp with
                | Some p => match HDisplay.lead_pay T f i p with Some ((_ :: _) as ts) => Some (ts, p) | _ => None end
                | None => None end) as [[ts p]|] eqn:Eg.
      { destruct (PositiveMap.find i grp) as [p0|]; [|discriminate].
        destruct (HDisplay.lead_pay T f i p0) as [[|t0 ts0]|] eqn:El; try discriminate; injection Eg as <- <-.
        assert (Oi : WOk (cs :: cw0)) by (apply WOk_cons; split; assumption).
        destruct (run_spec T f i _ _ _ I Hi Oi El) as [cp [Hp [Op [Ots Sem]]]].
        destruct (dref f p0 D) as [[r1 D1]|] eqn:Er; [|discriminate]; injection E as <- <-.
        destruct (IHr p0 D r1 D1 DI (ex_intro _ cp (conj Hp Op)) Er) as [DI1 [X1 [A1 [K1 S1]]]].
        split; [exact DI1|split; [exact X1|split; [exact (alt_acomp _ _ _ A1 (alt_sform _ (t0 :: ts0)))|split; [exact (aok_acomp _ _ K1 (aok_sform (t0 :: ts0) Ots))|]]]].
        intros ρ A ci' H c; rewrite (Same ci' H), Sem, dden_acomp, (S1 ρ A cp Hp c); apply (dden_sform ρ (t0 :: ts0)). }
      inversion Hs as [h0 v0 cv Hv| |]; subst; inversion Os as [? ? Ov| |]; subst.
      destruct (dval f v D) as [[tv D1]|] eqn:Ev; [|discriminate].
      destruct (IHv v cv D tv D1 DI Hv Ov Ev) as [DI1 [X1 [At [Kt St]]]].
      destruct (dref f t D1) as [[r1 D2]|] eqn:Er; [|discriminate]; injection E as <- <-.
      destruct (IHr t D1 r1 D2 DI1 (ex_intro _ cw0 (conj Ht Ot)) Er) as [DI2 [X2 [A1 [K1 S1]]]].
      split; [exact DI2|split; [apply (DExt_trans _ _ _ X1 X2)|split]].
      * cbn; split; [|exact A1].
        apply (proj2 (alt_mono (base + HDisplay.dn D1) (base + HDisplay.dn D2) ltac:(pose proof (proj1 (proj2 X2)); lia))), At.
      * split; [cbn [aok]; rewrite Kt, K1; reflexivity|].
        intros ρ A ci' H c; rewrite (Same ci' H).
        change (cpush h (dden ρ r1 c) (@ct (upd ρ) tv c) = cpush h (wden cw0 c) (vden cv c)).
        rewrite (S1 ρ A cw0 Ht c), (St ρ (Agree_mono D1 D2 ρ _ _ X2 (proj1 (proj2 X2)) A) c); reflexivity.
    + inversion Hs; subst.
      destruct (dref f t D) as [[r1 D1]|] eqn:Er; [|discriminate]; injection E as <- <-.
      destruct (IHr t D r1 D1 DI (ex_intro _ cw0 (conj Ht Ot)) Er) as [DI1 [X1 [A1 [K1 S1]]]].
      split; [exact DI1|split; [exact X1|split; [apply alt_acomp; [exact A1|exact Logic.I]|split; [apply aok_acomp; [exact K1|reflexivity]|]]]].
      intros ρ A ci' H c; rewrite (Same ci' H), dden_acomp, (S1 ρ A cw0 Ht c); reflexivity.
    + inversion Hs; subst; inversion Os as [| |? La]; subst.
      destruct (dref f t D) as [[r1 D1]|] eqn:Er; [|discriminate]; injection E as <- <-.
      destruct (IHr t D r1 D1 DI (ex_intro _ cw0 (conj Ht Ot)) Er) as [DI1 [X1 [A1 [K1 S1]]]].
      split; [exact DI1|split; [exact X1|split; [apply alt_acomp; [exact A1|cbn; lia]|split; [apply aok_acomp; [exact K1|reflexivity]|]]]].
      intros ρ A ci' H c; rewrite (Same ci' H), dden_acomp, dden_atom_real by exact La.
      rewrite (S1 ρ A cw0 Ht c); reflexivity.
  - (* dval *)
    intros v cv D t D' DI Hv Ov E; rewrite dval_S in E.
    destruct v as [g o j|u p|g o j x].
    + injection E as <- <-; inversion Hv; subst.
      split; [exact DI|split; [apply DExt_refl|split; [exact Logic.I|split; [reflexivity|intros; reflexivity]]]].
    + inversion Hv as [|u0 p0 cp Hp|]; subst; inversion Ov as [|? ? Lu Op|]; subst.
      destruct (dref f p D) as [[r1 D1]|] eqn:Er; [|discriminate]; injection E as <- <-.
      destruct (IHr p D r1 D1 DI (ex_intro _ cp (conj Hp Op)) Er) as [DI1 [X1 [A1 [K1 S1]]]].
      split; [exact DI1|split; [exact X1|split; [exact A1|split]]].
      * cbn [tok]; rewrite K1; apply andb_true_iff; split; [apply Nat.ltb_lt, Lu|reflexivity].
      * intros ρ A c; rewrite CSound.vden_term; change (cterm u (dden ρ r1 c) = cterm u (wden cp c)).
        rewrite (S1 ρ A cp Hp); reflexivity.
    + inversion Hv as [| |g0 o0 j0 x0 cx Hx]; subst; inversion Ov as [| |? ? ? ? Ox]; subst.
      destruct (dref f x D) as [[r1 D1]|] eqn:Er; [|discriminate]; injection E as <- <-.
      destruct (IHr x D r1 D1 DI (ex_intro _ cx (conj Hx Ox)) Er) as [DI1 [X1 [A1 [K1 S1]]]].
      split; [exact DI1|split; [exact X1|split; [exact A1|split; [exact K1|]]]].
      intros ρ A c; rewrite CSound.vden_look; change (cname g o j (dden ρ r1 c) = cname g o j (wden cx c)).
      rewrite (S1 ρ A cx Hx); reflexivity.
Qed.

Lemma DInv_start : DInv HDisplay.dstart.
Proof.
  constructor; cbn; [reflexivity|intros k i d E; destruct k; discriminate|].
  intros i r E; rewrite PositiveMap.gempty in E; discriminate.
Qed.

End Cells.

(** ** Renesting *)

Lemma lassoc_ca (N : cmodel) :
  (forall d (c : cU N), @ca N (HDisplay.lassoc d) c = @ca N d c
                        /\ forall y, @ca N (HDisplay.lassoc_to d y) c = @ca N y (@ca N d c))
  /\ (forall t (c : cU N), @ct N (HDisplay.tlassoc t) c = @ct N t c).
Proof.
  apply exp_mind; intros; cbn [HDisplay.lassoc HDisplay.lassoc_to HDisplay.tlassoc];
    repeat match goal with H : forall c : cU N, _ /\ _ |- _ =>
             let H1 := fresh "H" in let H2 := fresh "H" in
             assert (H1 := fun c => proj1 (H c)); assert (H2 := fun c => proj2 (H c)); clear H; cbn beta in H1, H2 end;
    repeat split; intros; cbn [ca ct]; try reflexivity;
    repeat match goal with
           | H : forall (_ : cU N) (_ : aexp), _ = _ |- _ => progress rewrite H
           | H : forall _ : cU N, _ = _ |- _ => progress rewrite H
           end; reflexivity.
Qed.

Lemma lassoc_aok :
  (forall d, aok nt d = true -> aok nt (HDisplay.lassoc d) = true
             /\ forall y, aok nt y = true -> aok nt (HDisplay.lassoc_to d y) = true)
  /\ (forall t, tok nt t = true -> tok nt (HDisplay.tlassoc t) = true).
Proof.
  apply exp_mind; intros; cbn [HDisplay.lassoc HDisplay.lassoc_to HDisplay.tlassoc aok tok] in *;
    rewrite ?andb_true_iff in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    repeat match goal with H : ?P -> _, H' : ?P |- _ => specialize (H H') end;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    repeat split; intros; cbn [aok tok]; rewrite ?andb_true_iff; repeat split; eauto.
Qed.

(** ** Lifts shown as such *)

Lemma kd_known g h : HNorm.kd F g h = true -> known_distinct F g h.
Proof.
  unfold HNorm.kd; rewrite lcmp_eq; unfold lcmp_spec; destruct (lexp_eqb g h); [discriminate|].
  destruct (lt_known F g h) eqn:L1; [left; exact L1|].
  destruct (lt_known F h g) eqn:L2; [right; exact L2|discriminate].
Qed.

Lemma cname_pop_same h o i (x : U) : cname h o (S i) x = cname h o i (cpop h x).
Proof.
  unfold cname; cbn [iter]; f_equal; symmetry.
  induction i as [|i IH]; cbn [iter]; [reflexivity|rewrite IH; reflexivity].
Qed.

Lemma cname_pop_kd g h o i (x : U) : known_distinct F g h -> cname g o i (cpop h x) = cname g o i x.
Proof.
  intros D; apply known_distinct_sym in D; unfold cname.
  assert (E : iter i (cpop g) (cpop h x) = cpop h (iter i (cpop g) x)).
  { induction i as [|i IH]; cbn [iter]; [reflexivity|rewrite IH].
    symmetry; apply (proj1 (kd_pops F M HM h g D _)). }
  rewrite E; apply (kd_cvar_pop F M HM g h o (known_distinct_sym F _ _ D)).
Qed.

Lemma untvv_ct h t t' : HDisplay.untvv F h t = Some t' -> forall c : U, @ct M t c = @ct M t' (cpop h c).
Proof.
  destruct t as [g o j| | |]; cbn [HDisplay.untvv]; try discriminate.
  destruct (lexp_eqb g h) eqn:Eh.
  - apply lexp_eqb_eq in Eh; subst; destruct j as [|j]; [discriminate|]; intros E c; injection E as <-.
    cbn [ct]; apply cname_pop_same.
  - destruct (HNorm.kd F g h) eqn:Kd; [|discriminate]; intros E c; injection E as <-.
    cbn [ct]; symmetry; apply cname_pop_kd, kd_known, Kd.
Qed.

Lemma cpast_ca h : forall d d', HDisplay.cpast F h d = Some d' -> forall c : U, cpop h (@ca M d c) = @ca M d' (cpop h c).
Proof.
  induction d as [| |a IHa b IHb|g a IH|g t a IH|g a _]; intros d' E c; cbn [HDisplay.cpast] in E; try discriminate.
  - injection E as <-; reflexivity.
  - destruct (HDisplay.cpast F h a) as [a'|] eqn:Ea; [|discriminate].
    destruct (HDisplay.cpast F h b) as [b'|] eqn:Eb; [|discriminate]; injection E as <-.
    cbn [ca]; rewrite (IHb b' eq_refl), (IHa a' eq_refl); reflexivity.
  - destruct (HNorm.kd F g h) eqn:Kd; [|discriminate].
    destruct (HDisplay.cpast F h a) as [a'|] eqn:Ea; [|discriminate]; injection E as <-.
    cbn [ca]; rewrite (IH a' eq_refl); f_equal.
    symmetry; apply (proj1 (kd_pops F M HM g h (kd_known _ _ Kd) c)).
  - destruct (HNorm.kd F g h) eqn:Kd; [|discriminate].
    destruct (HDisplay.untvv F h t) as [t'|] eqn:Et; [|discriminate].
    destruct (HDisplay.cpast F h a) as [a'|] eqn:Ea; [|discriminate]; injection E as <-.
    cbn [ca]; rewrite (kd_pop_push F M HM h g (known_distinct_sym F _ _ (kd_known _ _ Kd))).
    rewrite (IH a' eq_refl), (untvv_ct h t t' Et c); reflexivity.
Qed.

Lemma cpast_aok h : forall d d', HDisplay.cpast F h d = Some d' -> aok nt d = true -> aok nt d' = true.
Proof.
  induction d as [| |a IHa b IHb|g a IH|g t a IH|g a _]; intros d' E K; cbn [HDisplay.cpast aok] in *; try discriminate.
  - injection E as <-; reflexivity.
  - rewrite andb_true_iff in K; destruct K as [Ka Kb].
    destruct (HDisplay.cpast F h a) as [a'|] eqn:Ea; [|discriminate].
    destruct (HDisplay.cpast F h b) as [b'|] eqn:Eb; [|discriminate]; injection E as <-.
    cbn [aok]; rewrite (IHa a' eq_refl Ka), (IHb b' eq_refl Kb); reflexivity.
  - destruct (HNorm.kd F g h); [|discriminate].
    destruct (HDisplay.cpast F h a) as [a'|] eqn:Ea; [|discriminate]; injection E as <-; apply (IH a' eq_refl K).
  - rewrite andb_true_iff in K; destruct K as [Kt Ka].
    destruct (HNorm.kd F g h); [|discriminate].
    destruct (HDisplay.untvv F h t) as [t'|] eqn:Et; [|discriminate].
    destruct (HDisplay.cpast F h a) as [a'|] eqn:Ea; [|discriminate]; injection E as <-.
    cbn [aok]; rewrite (IH a' eq_refl Ka).
    destruct t as [g0 o0 j0| | |]; cbn [HDisplay.untvv] in Et; try discriminate.
    destruct (lexp_eqb g0 h); [destruct j0; [discriminate|]|destruct (HNorm.kd F g0 h); [|discriminate]];
      injection Et as <-; reflexivity.
Qed.

Lemma unwk_ca h :
  (forall d d', HDisplay.unwk F h d = Some d' -> forall c : U, @ca M d c = @ca M d' (cpop h c))
  /\ (forall t t', HDisplay.untv F h t = Some t' -> forall c : U, @ct M t c = @ct M t' (cpop h c)).
Proof.
  apply exp_mind; intros; cbn [HDisplay.unwk HDisplay.untv] in *; try discriminate.
  - destruct (HDisplay.unwk F h a) as [x'|] eqn:E.
    + specialize (H x' eq_refl); cbn [ca]; rewrite H.
      destruct x'; injection H1 as <-; reflexivity.
    + destruct (HDisplay.cpast F h a) as [a'|] eqn:W; [|discriminate].
      destruct (HDisplay.unwk F h b) as [y'|] eqn:Ey; [|discriminate]; injection H1 as <-.
      cbn [ca]; rewrite (H0 y' eq_refl), (cpast_ca h a a' W c).
      destruct y'; cbn [ca]; reflexivity.
  - destruct (lexp_eqb h0 h) eqn:Eh.
    + apply lexp_eqb_eq in Eh; subst; injection H0 as <-; reflexivity.
    + destruct (HNorm.kd F h0 h) eqn:Kd; [|discriminate].
      destruct (HDisplay.unwk F h a) as [x'|] eqn:E; [|discriminate]; injection H0 as <-.
      cbn [ca]; rewrite (H x' eq_refl); f_equal.
      symmetry; apply (proj1 (kd_pops F M HM h0 h (kd_known _ _ Kd) c)).
  - destruct (HDisplay.untv F h t) as [t1|] eqn:Et; [|discriminate].
    destruct (HDisplay.unwk F h a) as [a1|] eqn:Ea; [|discriminate]; injection H1 as <-.
    cbn [ca]; rewrite (H t1 eq_refl), (H0 a1 eq_refl); reflexivity.
  - destruct (lexp_eqb h0 h) eqn:Eh.
    + apply lexp_eqb_eq in Eh; subst; destruct i as [|i]; [discriminate|]; injection H as <-.
      cbn [ct]; apply cname_pop_same.
    + destruct (HNorm.kd F h0 h) eqn:Kd; [|discriminate]; injection H as <-.
      cbn [ct]; symmetry; apply cname_pop_kd, kd_known, Kd.
  - destruct (HDisplay.unwk F h p) as [p'|] eqn:E; [|discriminate]; injection H0 as <-.
    cbn [ct]; rewrite (H p' eq_refl); reflexivity.
  - destruct (HDisplay.unwk F h a) as [a'|] eqn:E; [|discriminate]; injection H0 as <-.
    cbn [ct]; rewrite (H a' eq_refl); reflexivity.
Qed.

Lemma unwk_small_some h d d' : HDisplay.unwk_small F h d = Some d' -> HDisplay.unwk F h d = Some d'.
Proof. unfold HDisplay.unwk_small; destruct (HDisplay.asmall 64 d); [exact (fun E => E)|discriminate]. Qed.

Lemma unwk_small_ca h d d' : HDisplay.unwk_small F h d = Some d' -> forall c : U, @ca M d c = @ca M d' (cpop h c).
Proof. intros E; apply (proj1 (unwk_ca h) d d' (unwk_small_some h d d' E)). Qed.

Lemma wks_push : forall W hs, HDisplay.wks W = Some hs -> forall g, forallb (HNorm.kd F g) hs = true ->
  forall (y : U) t, @ca M W (cpush g y t) = cpush g (@ca M W y) t.
Proof.
  induction W as [| |a IHa b IHb|h b IHb|h t0 b _|h b _]; intros hs E g K y t; cbn [HDisplay.wks ca] in *; try discriminate.
  - reflexivity.
  - destruct (HDisplay.wks a) as [l1|] eqn:E1; [|discriminate].
    destruct (HDisplay.wks b) as [l2|] eqn:E2; [|discriminate]; injection E as <-.
    rewrite forallb_app, andb_true_iff in K; destruct K as [K1 K2].
    rewrite (IHa l1 eq_refl g K1), (IHb l2 eq_refl g K2); reflexivity.
  - destruct (HDisplay.wks b) as [l|] eqn:E1; [|discriminate]; injection E as <-.
    cbn [forallb] in K; rewrite andb_true_iff in K; destruct K as [K1 K2].
    rewrite (kd_pop_push F M HM h g (known_distinct_sym F _ _ (kd_known _ _ K1))).
    apply (IHb l eq_refl g K2).
Qed.

Lemma pushrun_ca hs W : HDisplay.wks W = Some hs ->
  forall a (c : U), @ca M (HDisplay.pushrun F hs W a) c = @ca M (ACompose a W) c.
Proof.
  intros E a; induction a as [| | | |g t a' IH|]; intros c; cbn [HDisplay.pushrun]; try reflexivity.
  destruct (forallb (HNorm.kd F g) hs) eqn:K; [|reflexivity].
  cbn [ca]; rewrite IH; cbn [ca]; symmetry; apply (wks_push W hs E g K).
Qed.

Lemma pushin_ca x y (c : U) : @ca M (HDisplay.pushin F x y) c = @ca M (ACompose x y) c.
Proof.
  unfold HDisplay.pushin; destruct (HDisplay.wks y) as [hs|] eqn:E; [apply (pushrun_ca hs y E)|reflexivity].
Qed.

Lemma wks_aok : forall W hs, HDisplay.wks W = Some hs -> aok nt W = true.
Proof.
  induction W as [| |a IHa b IHb|h b IHb|h t0 b _|h b _]; intros hs E; cbn [HDisplay.wks aok] in *; try discriminate.
  - reflexivity.
  - destruct (HDisplay.wks a) as [l1|] eqn:E1; [|discriminate].
    destruct (HDisplay.wks b) as [l2|] eqn:E2; [|discriminate].
    rewrite (IHa l1 eq_refl), (IHb l2 eq_refl); reflexivity.
  - destruct (HDisplay.wks b) as [l|] eqn:E1; [|discriminate]; apply (IHb l eq_refl).
Qed.

Lemma pushin_aok x y : aok nt (ACompose x y) = true -> aok nt (HDisplay.pushin F x y) = true.
Proof.
  unfold HDisplay.pushin; destruct (HDisplay.wks y) as [hs|] eqn:E; [|exact (fun K => K)].
  intros K; cbn [aok] in K; rewrite andb_true_iff in K; destruct K as [Kx Ky].
  induction x as [| | | |g t a' IH|]; cbn [HDisplay.pushrun aok] in *; rewrite ?Kx, ?Ky; try reflexivity.
  rewrite andb_true_iff in Kx; destruct Kx as [Kt Ka].
  destruct (forallb (HNorm.kd F g) hs); cbn [aok]; rewrite Kt, ?Ka, ?Ky; [apply IH, Ka|reflexivity].
Qed.

Lemma tlook_ct t (c : U) : @ct M (HDisplay.tlook t) c = @ct M t c.
Proof. destruct t as [| | |h o j [| | | | |]]; reflexivity. Qed.

Lemma tlook_tok t : tok nt t = true -> tok nt (HDisplay.tlook t) = true.
Proof. destruct t as [| | |h o j [| | | | |]]; cbn; auto. Qed.

(** ** Contractions shown with full forms *)

Lemma aeqb_eq : (forall a b, HDisplay.aeqb a b = true -> a = b) /\ (forall t s, HDisplay.teqb t s = true -> t = s).
Proof.
  apply exp_mind; intros;
    match goal with
    | H : HDisplay.aeqb _ ?b = true |- _ => destruct b; cbn [HDisplay.aeqb] in H
    | H : HDisplay.teqb _ ?b = true |- _ => destruct b; cbn [HDisplay.teqb] in H
    end; try discriminate; rewrite ?andb_true_iff in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    repeat match goal with
           | H : lexp_eqb _ _ = true |- _ => apply lexp_eqb_eq in H
           | H : oeqb _ _ = true |- _ => apply oeqb_eq in H
           | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H
           end; subst;
    repeat match goal with
           | IH : forall b : aexp, HDisplay.aeqb ?a b = true -> ?a = b, H : HDisplay.aeqb ?a _ = true |- _ =>
               apply IH in H
           | IH : forall s : texp, HDisplay.teqb ?t s = true -> ?t = s, H : HDisplay.teqb ?t _ = true |- _ =>
               apply IH in H
           end; subst; reflexivity.
Qed.

Lemma cpre_ca : forall X' X R, HDisplay.cpre X X' = Some R -> forall c : U, @ca M X' c = @ca M R (@ca M X c).
Proof.
  induction X' as [| |y1 _ y2 IH| | |]; intros X R E c; cbn [HDisplay.cpre] in E; try discriminate.
  destruct (HDisplay.aeqb X y1) eqn:Q; [apply (proj1 aeqb_eq) in Q; subst; injection E as <-; reflexivity|].
  destruct X as [| |x1 x2| | |]; try discriminate.
  destruct (HDisplay.aeqb x1 y1) eqn:Q1; [|discriminate]; apply (proj1 aeqb_eq) in Q1; subst.
  cbn [ca]; apply (IH x2 R E).
Qed.

Lemma cpre_aok : forall X' X R, HDisplay.cpre X X' = Some R -> aok nt X' = true -> aok nt R = true.
Proof.
  induction X' as [| |y1 _ y2 IH| | |]; intros X R E K; cbn [HDisplay.cpre] in E; try discriminate.
  cbn [aok] in K; rewrite andb_true_iff in K; destruct K as [K1 K2].
  destruct (HDisplay.aeqb X y1); [injection E as <-; exact K2|].
  destruct X as [| |x1 x2| | |]; try discriminate.
  destruct (HDisplay.aeqb x1 y1); [|discriminate]; apply (IH x2 R E K2).
Qed.

Lemma stript_ct X t t' : HDisplay.stript X t = Some t' -> forall c : U, @ct M t c = @ct M t' (@ca M X c).
Proof.
  destruct t as [| | |h o j X']; cbn [HDisplay.stript]; try discriminate.
  destruct (HDisplay.aeqb X X') eqn:Q; [apply (proj1 aeqb_eq) in Q; subst; intros E; injection E as <-; reflexivity|].
  destruct (HDisplay.cpre X X') as [R|] eqn:E1; cbn [option_map]; [|discriminate].
  intros E c; injection E as <-; cbn [ct]; rewrite (cpre_ca X' X R E1 c); reflexivity.
Qed.

Lemma stript_tok X t t' : HDisplay.stript X t = Some t' -> tok nt t = true -> tok nt t' = true.
Proof.
  destruct t as [| | |h o j X']; cbn [HDisplay.stript]; try discriminate.
  destruct (HDisplay.aeqb X X'); [intros E; injection E as <-; reflexivity|].
  destruct (HDisplay.cpre X X') as [R|] eqn:E1; cbn [option_map]; [|discriminate].
  intros E K; injection E as <-; cbn [tok] in *; apply (cpre_aok X' X R E1 K).
Qed.

Lemma strip_ca : forall b X P, HDisplay.strip X b = Some P -> forall c : U, @ca M b c = @ca M P (@ca M X c).
Proof.
  induction b as [| |b1 _ b2 IH| |g t b' IH|]; intros X P E c; cbn [HDisplay.strip] in E;
    (match type of E with (if HDisplay.aeqb X ?b0 then _ else _) = _ => destruct (HDisplay.aeqb X b0) eqn:Q end;
     [apply (proj1 aeqb_eq) in Q; subst; injection E as <-; reflexivity|]);
    try discriminate.
  - destruct (HDisplay.aeqb X b1) eqn:Q1; [apply (proj1 aeqb_eq) in Q1; subst; injection E as <-; reflexivity|].
    destruct X as [| |x1 X'| | |]; try discriminate.
    destruct (HDisplay.aeqb x1 b1) eqn:Q2; [|discriminate]; apply (proj1 aeqb_eq) in Q2; subst.
    cbn [ca]; apply (IH X' P E).
  - destruct (HDisplay.stript X t) as [t'|] eqn:St; [|discriminate].
    destruct (HDisplay.strip X b') as [P'|] eqn:E'; [|discriminate]; injection E as <-.
    cbn [ca]; rewrite (IH X P' E' c), (stript_ct X t t' St c); reflexivity.
Qed.

Lemma strip_aok : forall b X P, HDisplay.strip X b = Some P -> aok nt b = true -> aok nt P = true.
Proof.
  induction b as [| |b1 _ b2 IH| |g t b' IH|]; intros X P E K; cbn [HDisplay.strip] in E;
    (match type of E with (if HDisplay.aeqb X ?b0 then _ else _) = _ => destruct (HDisplay.aeqb X b0) eqn:Q end;
     [injection E as <-; reflexivity|]); try discriminate;
    cbn [aok] in K; rewrite andb_true_iff in K; destruct K as [K1 K2].
  - destruct (HDisplay.aeqb X b1) eqn:Q1; [injection E as <-; exact K2|].
    destruct X as [| |x1 X'| | |]; try discriminate.
    destruct (HDisplay.aeqb x1 b1); [|discriminate]; apply (IH X' P E K2).
  - destruct (HDisplay.stript X t) as [t'|] eqn:St; [|discriminate].
    destruct (HDisplay.strip X b') as [P'|] eqn:E'; [|discriminate]; injection E as <-.
    cbn [aok]; rewrite (stript_tok X t t' St K1), (IH X P' E' K2); reflexivity.
Qed.

Lemma rnest_ca : forall a b (c : U), @ca M (HDisplay.rnest a b) c = @ca M b (@ca M a c).
Proof.
  induction a as [| |a1 IH1 a2 IH2| | |]; intros b c; cbn [HDisplay.rnest ca]; try reflexivity.
  rewrite IH1, IH2; reflexivity.
Qed.

Lemma rnest_aok : forall a b, aok nt a = true -> aok nt b = true -> aok nt (HDisplay.rnest a b) = true.
Proof.
  induction a as [| |a1 IH1 a2 IH2| | |]; intros b Ka Kb; cbn [HDisplay.rnest aok] in *; rewrite ?andb_true_iff in *;
    try (split; assumption).
  destruct Ka; apply IH1; [assumption|apply IH2; assumption].
Qed.

(** [l]'s weakenings in turn. *)
Definition pops (l : list lexp) (x : U) : U := fold_left (fun x h => cpop h x) l x.

Lemma wks_pops : forall W hs, HDisplay.wks W = Some hs -> forall c : U, @ca M W c = pops hs c.
Proof.
  induction W as [| |a IHa b IHb|h b IHb|h t0 b _|h b _]; intros hs E c; cbn [HDisplay.wks ca] in *; try discriminate.
  - injection E as <-; reflexivity.
  - destruct (HDisplay.wks a) as [l1|] eqn:E1; [|discriminate].
    destruct (HDisplay.wks b) as [l2|] eqn:E2; [|discriminate]; injection E as <-.
    unfold pops; rewrite fold_left_app; rewrite (IHa l1 eq_refl), (IHb l2 eq_refl); reflexivity.
  - destruct (HDisplay.wks b) as [l|] eqn:E1; [|discriminate]; injection E as <-.
    apply (IHb l eq_refl).
Qed.

Lemma shifts_ct : forall pre t (c : U), @ct M (fold_right TShiftE t pre) c = @ct M t (pops pre c).
Proof. induction pre as [|h pre IH]; intros t c; cbn [fold_right ct]; [reflexivity|apply IH]. Qed.

Lemma pops_repeat h : forall j (c : U), pops (repeat h j) c = iter j (cpop h) c.
Proof.
  induction j as [|j IH]; intros c; [reflexivity|].
  cbn [repeat]; unfold pops; cbn [fold_left]; fold (pops (repeat h j) (cpop h c)); rewrite IH.
  clear IH; induction j as [|j IH]; cbn [iter]; [reflexivity|rewrite IH; reflexivity].
Qed.

Lemma outs_ca : forall os (c : U), @ca M (HDisplay.outs os AId) c = pops os c.
Proof. induction os as [|o os IH]; intros c; [reflexivity|apply IH]. Qed.

Lemma idin_ca : forall os pre d (c : U), @ca M d c = pops (pre ++ os) c -> @ca M (HDisplay.idin pre os d) c = pops pre c.
Proof.
  induction os as [|o os IH]; intros pre d c E; cbn [HDisplay.idin].
  - rewrite app_nil_r in E; exact E.
  - cbn [ca]; rewrite (IH (pre ++ [o]) d c) by (rewrite <- app_assoc; exact E).
    rewrite shifts_ct; cbn [ct cname cvar iter].
    unfold pops at 1; rewrite fold_left_app; cbn [fold_left]; apply (cpush_pop M).
Qed.

Lemma ins_ca : forall E d d' (c : U), @ca M d c = @ca M d' c ->
  @ca M (HDisplay.ins E d) c = @ca M (HDisplay.ins E d') c.
Proof. unfold HDisplay.ins; induction E as [|[h t] E IH]; intros d d' c Q; cbn [fold_right fst snd ca]; [exact Q|rewrite (IH d d' c Q); reflexivity]. Qed.

Lemma ctgt_ct t zs h j : HDisplay.ctgt t = Some (zs, h, j) -> forall c : U, @ct M t c = cname h None j (pops zs c).
Proof.
  destruct t as [h' [o|] j'| | |h' [o|] j' X]; cbn [HDisplay.ctgt]; intros E c; try discriminate.
  - injection E as <- <- <-; reflexivity.
  - destruct (HDisplay.wks X) as [l|] eqn:W; [|discriminate]; injection E as <- <- <-.
    cbn [ct]; rewrite (wks_pops X l W c); reflexivity.
Qed.

Lemma fprobe_ct t (c : U) : @ct M (HDisplay.fprobe t) c = @ct M t c.
Proof.
  unfold HDisplay.fprobe; destruct (HDisplay.ctgt t) as [[[zs g] j]|] eqn:E; [|reflexivity].
  rewrite shifts_ct, (ctgt_ct t zs g j E c); cbn [ct cname cvar iter].
  unfold pops at 1; rewrite fold_left_app; fold (pops zs c); fold (pops (repeat g j) (pops zs c)).
  rewrite pops_repeat; reflexivity.
Qed.

Lemma fprobe_tok t : tok nt t = true -> tok nt (HDisplay.fprobe t) = true.
Proof.
  unfold HDisplay.fprobe; destruct (HDisplay.ctgt t) as [[[zs g] j]|]; [|exact (fun K => K)].
  intros _; induction (zs ++ repeat g j) as [|p pre IH]; [reflexivity|exact IH].
Qed.

Lemma ins_probe_ca : forall E d (c : U),
  @ca M (HDisplay.ins (map (fun ht => (fst ht, HDisplay.fprobe (snd ht))) E) d) c = @ca M (HDisplay.ins E d) c.
Proof.
  unfold HDisplay.ins; induction E as [|[h t] E IH]; intros d c; cbn [map fold_right fst snd ca]; [reflexivity|].
  rewrite IH, fprobe_ct; reflexivity.
Qed.

Lemma cform_ca E os (c : U) : @ca M (HDisplay.cform E os) c = @ca M (HDisplay.ins E AId) c.
Proof.
  unfold HDisplay.cform; rewrite ins_probe_ca; apply ins_ca.
  rewrite (idin_ca _ [] _ c); [reflexivity|apply outs_ca].
Qed.

Lemma fents_ins : forall b E, HDisplay.fents b = Some E -> b = HDisplay.ins E AId.
Proof.
  induction b as [| | | |h t b IH|]; intros E Q; cbn [HDisplay.fents] in Q; try discriminate.
  - injection Q as <-; reflexivity.
  - assert (K : forall E', option_map (cons (h, t)) (HDisplay.fents b) = Some E' -> b = HDisplay.ins (tl E') AId
                         /\ E' = (h, t) :: tl E').
    { intros E' Q'; destruct (HDisplay.fents b) as [E1|] eqn:Q1; [|discriminate]; injection Q' as <-.
      split; [apply IH; reflexivity|reflexivity]. }
    destruct t as [h' o j|u [| | | | |]|h' t'|h' o j X]; cbn beta iota in Q;
      try (destruct (HDisplay.ctgt _); [|discriminate]);
      try (destruct (K E Q) as [-> ->]; reflexivity).
Qed.

Lemma ins_aok' : forall E d d', aok nt (HDisplay.ins E d) = true -> aok nt d' = true -> aok nt (HDisplay.ins E d') = true.
Proof.
  unfold HDisplay.ins; induction E as [|[h t] E IH]; intros d d' K K'; cbn [fold_right fst snd aok] in *; [exact K'|].
  rewrite andb_true_iff in K |- *; destruct K; split; [assumption|apply (IH d); assumption].
Qed.

Lemma idin_aok : forall os pre d, aok nt d = true -> aok nt (HDisplay.idin pre os d) = true.
Proof.
  induction os as [|o os IH]; intros pre d K; cbn [HDisplay.idin aok]; [exact K|].
  rewrite andb_true_iff; split; [|apply IH, K].
  clear; induction pre as [|p pre IH]; [reflexivity|exact IH].
Qed.

Lemma outs_aok : forall os, aok nt (HDisplay.outs os AId) = true.
Proof. induction os as [|o os IH]; [reflexivity|exact IH]. Qed.

Lemma cform_aok E os : aok nt (HDisplay.ins E AId) = true -> aok nt (HDisplay.cform E os) = true.
Proof.
  intros K; unfold HDisplay.cform.
  assert (K' : aok nt (HDisplay.ins (map (fun ht => (fst ht, HDisplay.fprobe (snd ht))) E) AId) = true).
  { revert K; unfold HDisplay.ins; induction E as [|[h t] E IH]; cbn [map fold_right fst snd aok]; [auto|].
    rewrite !andb_true_iff; intros [Kt Kb]; split; [apply fprobe_tok, Kt|apply IH, Kb]. }
  apply (ins_aok' _ AId); [exact K'|apply idin_aok, outs_aok].
Qed.

Lemma stripe_spec X t b X0 t' P : HDisplay.stripe F X t b = Some (X0, t', P) -> X0 = X /\
  (forall c : U, @ca M b c = @ca M P (@ca M X c)) /\ (forall c : U, @ct M t c = @ct M t' (@ca M X c)) /\
  (aok nt b = true -> aok nt P = true) /\ (tok nt t = true -> tok nt t' = true).
Proof.
  unfold HDisplay.stripe; destruct (HDisplay.stript X t) as [t1|] eqn:St; [|discriminate].
  destruct (HDisplay.strip X (HDisplay.prep F b)) as [P1|] eqn:Sb; [|discriminate]; intros E; injection E as <- <- <-.
  split; [reflexivity|split; [|split; [apply (stript_ct X t t1 St)|split]]].
  - intros c; rewrite <- (strip_ca _ X P1 Sb); unfold HDisplay.prep; rewrite (proj1 (proj1 (lassoc_ca M) _ c)).
    destruct b as [| |x y| | |]; try reflexivity; symmetry; apply pushin_ca.
  - intros K; apply (strip_aok _ X P1 Sb); unfold HDisplay.prep; apply (proj1 lassoc_aok).
    destruct b as [| |x y| | |]; try exact K; apply pushin_aok, K.
  - apply (stript_tok X t t1 St).
Qed.

Lemma stripc_spec t b X t' P : HDisplay.stripc F t b = Some (X, t', P) ->
  (forall c : U, @ca M b c = @ca M P (@ca M X c)) /\ (forall c : U, @ct M t c = @ct M t' (@ca M X c)) /\
  (aok nt b = true -> tok nt t = true -> aok nt X = true /\ aok nt P = true /\ tok nt t' = true).
Proof.
  unfold HDisplay.stripc; destruct t as [| | |h o j Y]; try discriminate.
  destruct (HDisplay.stripe F Y (TLookE h o j Y) b) as [[[X1 t1] P1]|] eqn:S1.
  - intros E; injection E as <- <- <-.
    destruct (stripe_spec _ _ _ _ _ _ S1) as [-> [Hb [Ht [Kb Kt]]]].
    split; [exact Hb|split; [exact Ht|intros K1 K2; split; [exact K2|split; [apply Kb, K1|apply Kt, K2]]]].
  - destruct Y as [| |y1 y2| | |]; try discriminate.
    destruct (HDisplay.wks (ACompose y1 y2)); [discriminate|].
    intros S2; destruct (stripe_spec _ _ _ _ _ _ S2) as [-> [Hb [Ht [Kb Kt]]]].
    split; [exact Hb|split; [exact Ht|intros K1 K2; split; [|split; [apply Kb, K1|apply Kt, K2]]]].
    cbn [tok aok] in K2; rewrite andb_true_iff in K2; apply K2.
Qed.

Lemma pullrun_ca : forall n d g0 k B, HDisplay.pullrun F n d = Some (g0, k, B) ->
  forall c : U, @ca M d c = cpush g0 (@ca M B (cpop k c)) (chd k c).
Proof.
  induction n as [|n IH]; intros d g0 k B E c; cbn [HDisplay.pullrun] in E; [discriminate|].
  destruct d as [| |x y| |g t b|]; try discriminate.
  { pose proof (pushin_ca x y c) as Q; destruct (HDisplay.pushin F x y) as [| | | |g t b|]; try discriminate.
    rewrite <- Q; apply (IH _ g0 k B E c). }
  destruct (match HDisplay.tlook t with
            | TVarE k None 0 => option_map (fun B => (g, k, B)) (HDisplay.unwk_small F k b)
            | _ => None end) as [[[g1 k1] B1]|] eqn:L.
  - injection E as <- <- <-; cbn [ca]; rewrite <- (tlook_ct t c).
    destruct (HDisplay.tlook t) as [h [o|] [|j]| | |]; try discriminate.
    destruct (HDisplay.unwk_small F h b) as [B2|] eqn:U2; [|discriminate]; injection L as <- <- <-.
    rewrite (unwk_small_ca h b B2 U2 c); reflexivity.
  - destruct (HDisplay.pullrun F n b) as [[[g2 k2] B2]|] eqn:P; [|discriminate].
    destruct (HNorm.kd F g g2) eqn:Kd; [|discriminate].
    destruct (if HDisplay.tsmall 64 t then HDisplay.untv F k2 t else None) as [t'|] eqn:Ut; [|discriminate].
    injection E as <- <- <-.
    assert (Ut' : HDisplay.untv F k2 t = Some t') by (destruct (HDisplay.tsmall 64 t); [exact Ut|discriminate]).
    cbn [ca]; rewrite (IH b g2 k2 B2 P c), (proj2 (unwk_ca k2) t t' Ut' c).
    apply (kd_push_push F M HM g g2 (kd_known _ _ Kd)).
Qed.

Lemma contr_ca la lt : (forall d (c : U), @ca M (la d) c = @ca M d c) -> (forall t (c : U), @ct M (lt t) c = @ct M t c) ->
  forall g t b (c : U), @ca M (HDisplay.contr F la lt g t b) c = cpush g (@ca M b c) (@ct M t c).
Proof.
  intros Ha Ht g t b c; unfold HDisplay.contr.
  destruct (HDisplay.stripc F t b) as [[[X t'] P]|] eqn:S1.
  { destruct (stripc_spec t b X t' P S1) as [Hb [Hc _]].
    rewrite rnest_ca, Ha, Ha; cbn [ca]; rewrite Hb, Hc; reflexivity. }
  destruct (match t with TVarE h o (S j) => option_map (fun b' => (h, o, j, b')) (HDisplay.unwk_small F h b) | _ => None end)
    as [[[[h o] j] b']|] eqn:S3.
  { destruct t as [h' o' [|j']| | |]; try discriminate.
    destruct (HDisplay.unwk_small F h' b) as [b1|] eqn:S4; [|discriminate]; injection S3 as <- <- <- <-.
    rewrite rnest_ca, Ha; cbn [ca ct]; rewrite (unwk_small_ca h' b b1 S4 c), cname_pop_same; reflexivity. }
  destruct (HDisplay.fpath t) as [p|] eqn:S5.
  2: { destruct (HDisplay.pullrun F 64 (AInner g t b)) as [[[g0 k] B]|] eqn:P.
       - pose proof (pullrun_ca 64 (AInner g t b) g0 k B P c) as Q.
         cbn [ca ct cname cvar iter] in Q |- *; rewrite Ha, (proj1 (proj1 (lassoc_ca M) B (cpop k c))), Q; reflexivity.
       - cbn [ca]; rewrite Ha, Ht; reflexivity. }
  destruct (HDisplay.fents b) as [E|] eqn:S6; [destruct (HDisplay.fouts ((g, t) :: E)) as [os|] eqn:S7|];
    cbn [option_map].
  - rewrite cform_ca, (fents_ins b E S6); reflexivity.
  - cbn [ca]; rewrite cform_ca; cbn [ct cname cvar iter HDisplay.ins fold_right ca fst snd].
    rewrite (cpop_push M), (chd_push M), Ha; reflexivity.
  - cbn [ca]; rewrite cform_ca; cbn [ct cname cvar iter HDisplay.ins fold_right ca fst snd].
    rewrite (cpop_push M), (chd_push M), Ha; reflexivity.
Qed.

(** Renamings as one form. *)
Lemma ins_cons E h t d : HDisplay.ins ((h, t) :: E) d = AInner h t (HDisplay.ins E d).
Proof. reflexivity. Qed.

Lemma rrun_ca : forall n d E os, HDisplay.rrun F n d = Some (E, os) -> forall c : U,
  @ca M d c = @ca M (HDisplay.ins (map (fun '(g, h, j) => (g, TVarE h None j)) E) (HDisplay.outs os AId)) c.
Proof.
  assert (W : forall d E os, option_map (pair []) (HDisplay.wks d) = Some (E, os) -> forall c : U,
    @ca M d c = @ca M (HDisplay.ins (map (fun '(g, h, j) => (g, TVarE h None j)) E) (HDisplay.outs os AId)) c).
  { intros d E os R c; destruct (HDisplay.wks d) as [l|] eqn:Wd; [|discriminate]; injection R as <- <-.
    rewrite (wks_pops _ _ Wd), <- outs_ca; reflexivity. }
  induction n as [|n IH]; intros d E os R; [discriminate|].
  destruct d as [| |x y|h b|g t b|h b]; try (apply W; exact R).
  - destruct x as [| |x1 x2|h0 b0|g0 t0 b0|h0 b0]; try (apply W; exact R).
    + cbn [HDisplay.rrun] in R; intros c; rewrite <- (IH _ _ _ R c); reflexivity.
    + cbn [HDisplay.rrun] in R.
      destruct (HDisplay.pushin F (AInner g0 t0 b0) y) as [| |a1 a2|h1 b1|g1 t1 b1|h1 b1] eqn:P; try discriminate.
      intros c; rewrite <- (IH _ _ _ R c), <- P; symmetry; apply pushin_ca.
  - destruct t as [h [o|] j| | |]; try (apply W; exact R).
    cbn [HDisplay.rrun] in R.
    destruct (lexp_eqb g h); [discriminate|].
    destruct (HDisplay.rrun F n b) as [[E' os']|] eqn:Rb; [|discriminate]; injection R as <- <-.
    intros c; cbn [map]; rewrite ins_cons; cbn [ca ct]; rewrite (IH b E' os' Rb c); reflexivity.
Qed.

Lemma oremove_pops x : forall os r, HDisplay.oremove F x os = Some r -> forall c : U, pops os c = pops r (cpop x c).
Proof.
  induction os as [|o os IH]; intros r E c; cbn [HDisplay.oremove] in E; [discriminate|].
  destruct (lexp_eqb o x) eqn:Eo.
  - apply lexp_eqb_eq in Eo; subst o; injection E as <-; reflexivity.
  - destruct (HNorm.kd F o x) eqn:Kd; [|discriminate].
    destruct (HDisplay.oremove F x os) as [r'|] eqn:Er; [|discriminate]; injection E as <-.
    change (pops os (cpop o c) = pops r' (cpop o (cpop x c))).
    rewrite (IH r' eq_refl (cpop o c)); f_equal.
    symmetry; apply (proj1 (kd_pops F M HM o x (kd_known _ _ Kd) c)).
Qed.

Lemma operm_pops : forall ns os, HDisplay.operm F os ns = true -> forall c : U, pops os c = pops ns c.
Proof.
  induction ns as [|x ns IH]; intros os E c; cbn [HDisplay.operm] in E.
  - destruct os; [reflexivity|discriminate].
  - destruct (HDisplay.oremove F x os) as [r|] eqn:Er; [|discriminate].
    rewrite (oremove_pops x os r Er c), (IH r E (cpop x c)); reflexivity.
Qed.

Lemma opos_ct h : forall os j pre k t, HDisplay.opos F h j pre os = Some (k, t) ->
  forall c : U, @ct M t c = @ct M (fold_right TShiftE (TVarE h None j) pre) c.
Proof.
  induction os as [|o os IH]; intros j pre k t E c; cbn [HDisplay.opos] in E; [discriminate|].
  destruct (lexp_eqb o h) eqn:Eo.
  - apply lexp_eqb_eq in Eo; subst o.
    destruct j as [|j]; [injection E as <- <-; reflexivity|].
    rewrite (IH j _ k t E c), !shifts_ct; cbn [ct].
    unfold pops; rewrite fold_left_app; cbn [fold_left]; symmetry; apply cname_pop_same.
  - destruct (HNorm.kd F o h) eqn:Kd; [|discriminate].
    rewrite (IH j _ k t E c), !shifts_ct; cbn [ct].
    unfold pops; rewrite fold_left_app; cbn [fold_left].
    apply cname_pop_kd, (known_distinct_sym F _ _ (kd_known _ _ Kd)).
Qed.

Lemma rposs_ca os : forall E l, HDisplay.rposs F os E = Some l -> forall X (c : U),
  @ca M (HDisplay.ins (map (fun '(g, h, j) => (g, TVarE h None j)) E) X) c
  = @ca M (HDisplay.ins (map (fun '(g, _, t) => (g, t)) l) X) c.
Proof.
  induction E as [|[[g h] j] E IH]; intros l R X c; cbn [HDisplay.rposs] in R.
  - injection R as <-; reflexivity.
  - destruct (HDisplay.opos F h j [] os) as [[k t]|] eqn:Eo; [|discriminate].
    destruct (HDisplay.rposs F os E) as [l'|] eqn:Er; [|discriminate]; injection R as <-.
    cbn [map]; rewrite !ins_cons; cbn [ca].
    rewrite (IH l' eq_refl X c), (opos_ct h os j [] k t Eo c); reflexivity.
Qed.

Lemma ipick_ca k : forall l e r, HDisplay.ipick F k l = Some (e, r) -> forall X (c : U),
  @ca M (HDisplay.ins (map (fun '(g, _, t) => (g, t)) l) X) c
  = @ca M (HDisplay.ins (map (fun '(g, _, t) => (g, t)) (e :: r)) X) c.
Proof.
  induction l as [|[[g k'] t] l IH]; intros e r E X c; cbn [HDisplay.ipick] in E; [discriminate|].
  destruct (Nat.eqb k k'); [injection E as <- <-; reflexivity|].
  destruct (HDisplay.ipick F k l) as [[[[g' k''] t'] r']|] eqn:P; [|discriminate].
  destruct (HNorm.kd F g g') eqn:Kd; [|discriminate]; injection E as <- <-.
  cbn [map]; rewrite !ins_cons; cbn [ca].
  rewrite (IH _ _ eq_refl X c); cbn [map]; rewrite ins_cons; cbn [ca].
  apply (kd_push_push F M HM g g' (kd_known _ _ Kd)).
Qed.

Lemma isort_ca : forall n k l l', HDisplay.isort F n k l = Some l' -> forall X (c : U),
  @ca M (HDisplay.ins (map (fun '(g, _, t) => (g, t)) l) X) c
  = @ca M (HDisplay.ins (map (fun '(g, _, t) => (g, t)) l') X) c.
Proof.
  induction n as [|n IH]; intros k l l' E X c; cbn [HDisplay.isort] in E.
  - destruct l; [injection E as <-; reflexivity|discriminate].
  - destruct (HDisplay.ipick F k l) as [[e r]|] eqn:P; [|discriminate].
    destruct (HDisplay.isort F n (S k) r) as [r'|] eqn:Er; [|discriminate]; injection E as <-.
    rewrite (ipick_ca k l e r P X c); destruct e as [[g k'] t]; cbn [map]; rewrite !ins_cons; cbn [ca].
    rewrite (IH _ _ _ Er X c); reflexivity.
Qed.

Lemma rform_ca d d' : HDisplay.rform F d = Some d' -> forall c : U, @ca M d' c = @ca M d c.
Proof.
  unfold HDisplay.rform; intros R c.
  destruct (HDisplay.rrun F (4 * HDisplay.asize d) d) as [[E os]|] eqn:Rr; [|discriminate].
  cbv zeta in R; revert R.
  match goal with |- context [HDisplay.operm F os ?ns] => destruct (HDisplay.operm F os ns) eqn:Op end;
    intros R; match type of R with context [HDisplay.rposs F ?X E] =>
      destruct (HDisplay.rposs F X E) as [l|] eqn:Rp; [|discriminate] end;
    match type of R with context [if ?b then _ else _] => destruct b end; [injection R as <-|discriminate|injection R as <-|discriminate];
    (destruct (HDisplay.isort F _ 0 l) as [l'|] eqn:Is; [rewrite <- (isort_ca _ _ _ _ Is)|]);
    rewrite (rrun_ca _ d E os Rr c), <- (rposs_ca _ E l Rp); apply ins_ca; rewrite !outs_ca; try reflexivity;
    symmetry; apply operm_pops, Op.
Qed.

(** The renamings [l] as entries over all their outputs, each onto its
    output past the ones before it. *)
Fixpoint rents (pre : list lexp) (l : list (lexp * lexp)) : list (lexp * texp) :=
  match l with
  | [] => []
  | (g, h) :: l' => (g, fold_right TShiftE (TVarE h None 0) pre) :: rents (pre ++ [h]) l'
  end.

Lemma outs_gen : forall os d (c : U), @ca M (HDisplay.outs os d) c = @ca M d (pops os c).
Proof. induction os as [|o os IH]; intros d c; [reflexivity|apply IH]. Qed.

Lemma rents_ca : forall l pre (c : U),
  @ca M (HDisplay.ins (rents pre l) (HDisplay.outs (pre ++ map snd l) AId)) c
  = @ca M (HDisplay.outs pre (HDisplay.rnested l AId)) c.
Proof.
  induction l as [|[g h] l IH]; intros pre c; cbn [rents map snd HDisplay.rnested].
  - rewrite app_nil_r; reflexivity.
  - rewrite ins_cons; cbn [ca].
    replace (pre ++ h :: map snd l) with ((pre ++ [h]) ++ map snd l) by (rewrite <- app_assoc; reflexivity).
    rewrite IH, !outs_gen, shifts_ct; cbn [ca ct].
    unfold pops; rewrite fold_left_app; reflexivity.
Qed.

Lemma pchk_ct h : forall pre j, HDisplay.pchk F h j pre = true -> forall c : U,
  @ct M (TVarE h None j) c = @ct M (fold_right TShiftE (TVarE h None 0) pre) c.
Proof.
  induction pre as [|o pre IH]; intros j E c; cbn [HDisplay.pchk] in E.
  - apply Nat.eqb_eq in E; subst; reflexivity.
  - cbn [fold_right ct].
    destruct (lexp_eqb o h) eqn:Eo.
    + apply lexp_eqb_eq in Eo; subst o; destruct j as [|j]; [discriminate|].
      rewrite cname_pop_same; exact (IH j E (cpop h c)).
    + apply andb_true_iff in E as [Kd E].
      rewrite <- (cname_pop_kd h o None j c (known_distinct_sym F _ _ (kd_known _ _ Kd))).
      exact (IH j E (cpop o c)).
Qed.

Lemma rchk_ca : forall E pre, HDisplay.rchk F pre E = true -> forall X (c : U),
  @ca M (HDisplay.ins (map (fun '(g, h, j) => (g, TVarE h None j)) E) X) c
  = @ca M (HDisplay.ins (rents pre (map (fun '(g, h, _) => (g, h)) E)) X) c.
Proof.
  induction E as [|[[g h] j] E IH]; intros pre R X c; [reflexivity|].
  cbn [HDisplay.rchk] in R; apply andb_true_iff in R as [P R].
  cbn [map rents]; rewrite !ins_cons; cbn [ca].
  rewrite (IH _ R X c), (pchk_ct h pre j P c); reflexivity.
Qed.

Lemma rnestf_ca d d' : HDisplay.rnestf F d = Some d' -> forall c : U, @ca M d' c = @ca M d c.
Proof.
  unfold HDisplay.rnestf; intros R c.
  destruct (HDisplay.rrun F (4 * HDisplay.asize d) d) as [[E os]|] eqn:Rr; [|discriminate].
  cbv zeta in R.
  destruct (HDisplay.operm F os _) eqn:Op; [|discriminate].
  destruct (HDisplay.rchk F [] E) eqn:Rc; [|discriminate]; injection R as <-.
  rewrite (rrun_ca _ d E os Rr c).
  rewrite (ins_ca _ _ (HDisplay.outs (map snd (map (fun '(g, h, _) => (g, h)) E)) AId) c)
    by (rewrite !outs_ca; apply operm_pops, Op).
  rewrite (rchk_ca E [] Rc); symmetry; exact (rents_ca _ [] c).
Qed.

Lemma lifts_ca : forall n, (forall rf d (c : U), @ca M (HDisplay.lifts F n rf d) c = @ca M d c)
                         /\ (forall t (c : U), @ct M (HDisplay.tlifts F n t) c = @ct M t c).
Proof.
  induction n as [|n [IHa IHt]]; [split; reflexivity|split].
  - intros rf d c; destruct d as [| |x y|g b|g t b|g b]; cbn [HDisplay.lifts ca]; rewrite ?IHa; try reflexivity.
    { pose proof (pushin_ca x y c) as P; cbn [ca] in P.
      destruct (HDisplay.pushin F x y); cbn [ca] in *; rewrite ?rnest_ca, ?IHa; exact P. }
    destruct rf; [destruct (HDisplay.rlong 2 (AInner g t b)); [destruct (HDisplay.rlong (S HDisplay.rmax) (AInner g t b))|]|];
      cbn [andb negb].
    1: destruct (HDisplay.rnestf F (AInner g t b)) as [d'|] eqn:Rf; [rewrite (rnestf_ca _ _ Rf c); reflexivity|].
    2: destruct (HDisplay.rform F (AInner g t b)) as [d'|] eqn:Rf; [rewrite (rform_ca _ _ Rf c); reflexivity|].
    all: rewrite <- (tlook_ct t c); destruct (HDisplay.tlook t) as [h [o|] [|j]|u p|h t'|h o j p];
      cbn [ca ct]; rewrite ?(contr_ca _ _ (IHa _) IHt), ?IHa, ?IHt; try reflexivity.
    all: destruct (HDisplay.unwk_small F h b) as [b'|] eqn:E; cbn [ca];
      rewrite ?IHa, ?(contr_ca _ _ (IHa _) IHt); [|reflexivity].
    all: rewrite <- (unwk_small_ca h b b' E c); reflexivity.
  - intros t c; destruct t; cbn [HDisplay.tlifts ct]; rewrite ?IHa, ?IHt; reflexivity.
Qed.

Lemma post_ca d (c : U) : @ca M (HDisplay.post F d) c = @ca M d c.
Proof. unfold HDisplay.post; rewrite (proj1 (lifts_ca _)); apply (proj1 (proj1 (lassoc_ca M) d c)). Qed.

Lemma unwk_aok h :
  (forall d d', HDisplay.unwk F h d = Some d' -> aok nt d = true -> aok nt d' = true)
  /\ (forall t t', HDisplay.untv F h t = Some t' -> tok nt t = true -> tok nt t' = true).
Proof.
  apply exp_mind; intros; cbn [HDisplay.unwk HDisplay.untv aok tok] in *; try discriminate;
    rewrite ?andb_true_iff in *.
  - destruct H2 as [A B]; destruct (HDisplay.unwk F h a) as [x'|] eqn:E.
    + specialize (H x' eq_refl A).
      assert (K : aok nt x' && aok nt b = true) by (rewrite H, B; reflexivity).
      destruct x'; injection H1 as <-; [exact B|exact K..].
    + destruct (HDisplay.cpast F h a) as [a'|] eqn:W; [|discriminate].
      pose proof (cpast_aok h a a' W A) as A'.
      destruct (HDisplay.unwk F h b) as [y'|] eqn:Ey; [|discriminate]; injection H1 as <-.
      pose proof (H0 y' eq_refl B) as Ky; destruct y'; cbn [aok] in *; rewrite ?A', ?Ky; reflexivity.
  - destruct (lexp_eqb h0 h); [injection H0 as <-; exact H1|].
    destruct (HNorm.kd F h0 h); [|discriminate].
    destruct (HDisplay.unwk F h a) as [x'|] eqn:E; [|discriminate]; injection H0 as <-; apply (H x' eq_refl H1).
  - destruct (HDisplay.untv F h t) as [t1|] eqn:Et; [|discriminate].
    destruct (HDisplay.unwk F h a) as [a1|] eqn:Ea; [|discriminate]; injection H1 as <-.
    cbn [aok]; rewrite andb_true_iff; destruct H2; split; [apply (H t1 eq_refl)|apply (H0 a1 eq_refl)]; assumption.
  - destruct (lexp_eqb h0 h); [destruct i; [discriminate|injection H as <-; reflexivity]|].
    destruct (HNorm.kd F h0 h); [injection H as <-; reflexivity|discriminate].
  - destruct (HDisplay.unwk F h p) as [p'|] eqn:E; [|discriminate]; injection H0 as <-.
    cbn [tok]; rewrite andb_true_iff; destruct H1; split; [assumption|apply (H p' eq_refl); assumption].
  - destruct (HDisplay.unwk F h a) as [a'|] eqn:E; [|discriminate]; injection H0 as <-.
    cbn [tok]; apply (H a' eq_refl H1).
Qed.

Lemma aok_io g h x : aok nt (AInner g (TVarE h None 0) (AOuter h x)) = aok nt x.
Proof. reflexivity. Qed.

Lemma aok_i0 g h x : aok nt (AInner g (TVarE h None 0) x) = aok nt x.
Proof. reflexivity. Qed.

Lemma pullrun_aok : forall n d g0 k B, HDisplay.pullrun F n d = Some (g0, k, B) -> aok nt d = true -> aok nt B = true.
Proof.
  induction n as [|n IH]; intros d g0 k B E K; cbn [HDisplay.pullrun] in E; [discriminate|].
  destruct d as [| |x y| |g t b|]; try discriminate.
  { pose proof (pushin_aok x y K) as Q; destruct (HDisplay.pushin F x y) as [| | | |g t b|]; try discriminate.
    apply (IH _ g0 k B E Q). }
  cbn [aok] in K; rewrite andb_true_iff in K; destruct K as [Kt Kb].
  destruct (match HDisplay.tlook t with
            | TVarE k None 0 => option_map (fun B => (g, k, B)) (HDisplay.unwk_small F k b)
            | _ => None end) as [[[g1 k1] B1]|] eqn:L.
  - injection E as <- <- <-.
    destruct (HDisplay.tlook t) as [h [o|] [|j]| | |]; try discriminate.
    destruct (HDisplay.unwk_small F h b) as [B2|] eqn:U2; [|discriminate]; injection L as <- <- <-.
    apply (proj1 (unwk_aok h) b B2 (unwk_small_some h b B2 U2) Kb).
  - destruct (HDisplay.pullrun F n b) as [[[g2 k2] B2]|] eqn:P; [|discriminate].
    destruct (HNorm.kd F g g2); [|discriminate].
    destruct (if HDisplay.tsmall 64 t then HDisplay.untv F k2 t else None) as [t'|] eqn:Ut; [|discriminate].
    injection E as <- <- <-.
    assert (Ut' : HDisplay.untv F k2 t = Some t') by (destruct (HDisplay.tsmall 64 t); [exact Ut|discriminate]).
    cbn [aok]; rewrite (proj2 (unwk_aok k2) t t' Ut' Kt), (IH b g2 k2 B2 P Kb); reflexivity.
Qed.

Lemma contr_aok la lt : (forall d, aok nt d = true -> aok nt (la d) = true) -> (forall t, tok nt t = true -> tok nt (lt t) = true) ->
  forall g t b, tok nt t = true -> aok nt b = true -> aok nt (HDisplay.contr F la lt g t b) = true.
Proof.
  intros Ha Ht g t b Kt Kb; unfold HDisplay.contr.
  destruct (HDisplay.stripc F t b) as [[[X t'] P]|] eqn:S1.
  { destruct (stripc_spec t b X t' P S1) as [_ [_ K]]; destruct (K Kb Kt) as [KX [KP Kt']].
    apply rnest_aok; apply Ha; [exact KX|cbn [aok]; rewrite KP, Kt'; reflexivity]. }
  destruct (match t with TVarE h o (S j) => option_map (fun b' => (h, o, j, b')) (HDisplay.unwk_small F h b) | _ => None end)
    as [[[[h o] j] b']|] eqn:S3.
  { destruct t as [h' o' [|j']| | |]; try discriminate.
    destruct (HDisplay.unwk_small F h' b) as [b1|] eqn:S4; [|discriminate]; injection S3 as <- <- <- <-.
    apply rnest_aok; [reflexivity|apply Ha; cbn [aok tok]].
    apply (proj1 (unwk_aok h') b b1 (unwk_small_some h' b b1 S4) Kb). }
  destruct (HDisplay.fpath t) as [p|] eqn:S5.
  2: { destruct (HDisplay.pullrun F 64 (AInner g t b)) as [[[g0 k] B]|] eqn:P.
       - apply Ha; refine (proj1 (proj1 lassoc_aok B _)).
         apply (pullrun_aok 64 (AInner g t b) g0 k B P); cbn [aok]; rewrite Kt, Kb; reflexivity.
       - cbn [aok]; rewrite (Ht t Kt), (Ha b Kb); reflexivity. }
  destruct (HDisplay.fents b) as [E|] eqn:S6; [destruct (HDisplay.fouts ((g, t) :: E)) as [os|] eqn:S7|];
    cbn [option_map].
  - apply cform_aok; pose proof (fents_ins b E S6) as Eb; unfold HDisplay.ins in Eb |- *; cbn [fold_right fst snd aok].
    rewrite <- Eb, Kt, Kb; reflexivity.
  - cbn [aok]; rewrite andb_true_iff; split; [|apply Ha, Kb].
    apply cform_aok; cbn [HDisplay.ins fold_right fst snd aok]; rewrite Kt; reflexivity.
  - cbn [aok]; rewrite andb_true_iff; split; [|apply Ha, Kb].
    apply cform_aok; cbn [HDisplay.ins fold_right fst snd aok]; rewrite Kt; reflexivity.
Qed.

Lemma shifts_tok : forall pre t, tok nt (fold_right TShiftE t pre) = tok nt t.
Proof. induction pre as [|h pre IH]; intros t; [reflexivity|apply IH]. Qed.

Lemma opos_tok h : forall os j pre k t, HDisplay.opos F h j pre os = Some (k, t) -> tok nt t = true.
Proof.
  induction os as [|o os IH]; intros j pre k t E; cbn [HDisplay.opos] in E; [discriminate|].
  destruct (lexp_eqb o h).
  - destruct j as [|j]; [injection E as <- <-; rewrite shifts_tok; reflexivity|apply (IH _ _ _ _ E)].
  - destruct (HNorm.kd F o h); [apply (IH _ _ _ _ E)|discriminate].
Qed.

Lemma rposs_tok os : forall E l, HDisplay.rposs F os E = Some l -> Forall (fun e => tok nt (snd e) = true) l.
Proof.
  induction E as [|[[g h] j] E IH]; intros l R; cbn [HDisplay.rposs] in R.
  - injection R as <-; constructor.
  - destruct (HDisplay.opos F h j [] os) as [[k t]|] eqn:Eo; [|discriminate].
    destruct (HDisplay.rposs F os E) as [l'|] eqn:Er; [|discriminate]; injection R as <-.
    constructor; [exact (opos_tok h os j [] k t Eo)|apply (IH l' eq_refl)].
Qed.

Lemma ins_tok : forall l X, Forall (fun e : lexp * nat * texp => tok nt (snd e) = true) l ->
  aok nt (HDisplay.ins (map (fun '(g, _, t) => (g, t)) l) X) = aok nt X.
Proof.
  induction l as [|[[g k] t] l IH]; intros X K; [reflexivity|].
  inversion K as [|? ? Kt Kl]; subst; cbn [map]; rewrite ins_cons; cbn [aok]; cbn [snd] in Kt; rewrite Kt; apply IH, Kl.
Qed.

Lemma ipick_tok k : forall l e r, HDisplay.ipick F k l = Some (e, r) ->
  Forall (fun e : lexp * nat * texp => tok nt (snd e) = true) l ->
  Forall (fun e : lexp * nat * texp => tok nt (snd e) = true) (e :: r).
Proof.
  induction l as [|[[g k'] t] l IH]; intros e r E K; cbn [HDisplay.ipick] in E; [discriminate|].
  inversion K as [|? ? Kt Kl]; subst.
  destruct (Nat.eqb k k'); [injection E as <- <-; exact K|].
  destruct (HDisplay.ipick F k l) as [[[[g' k''] t'] r']|] eqn:P; [|discriminate].
  destruct (HNorm.kd F g g'); [|discriminate]; injection E as <- <-.
  pose proof (IH _ _ eq_refl Kl) as Q; inversion Q; subst; repeat constructor; assumption.
Qed.

Lemma isort_tok : forall n k l l', HDisplay.isort F n k l = Some l' ->
  Forall (fun e : lexp * nat * texp => tok nt (snd e) = true) l ->
  Forall (fun e : lexp * nat * texp => tok nt (snd e) = true) l'.
Proof.
  induction n as [|n IH]; intros k l l' E K; cbn [HDisplay.isort] in E.
  - destruct l; [injection E as <-; constructor|discriminate].
  - destruct (HDisplay.ipick F k l) as [[e r]|] eqn:P; [|discriminate].
    destruct (HDisplay.isort F n (S k) r) as [r'|] eqn:Er; [|discriminate]; injection E as <-.
    pose proof (ipick_tok k l e r P K) as Q; inversion Q; subst; constructor; [assumption|apply (IH _ _ _ Er); assumption].
Qed.

Lemma rform_aok d d' : HDisplay.rform F d = Some d' -> aok nt d' = true.
Proof.
  unfold HDisplay.rform; intros R.
  destruct (HDisplay.rrun F (4 * HDisplay.asize d) d) as [[E os]|] eqn:Rr; [|discriminate].
  cbv zeta in R; match type of R with context [HDisplay.rposs F ?X E] =>
    destruct (HDisplay.rposs F X E) as [l|] eqn:Rp; [|discriminate] end.
  match type of R with context [if ?b then _ else _] => destruct b end; [injection R as <-|discriminate].
  pose proof (rposs_tok _ E l Rp) as K.
  destruct (HDisplay.isort F _ 0 l) as [l'|] eqn:Is; rewrite ins_tok; try apply outs_aok;
    [apply (isort_tok _ _ _ _ Is K)|exact K].
Qed.

Lemma rnested_aok : forall l r, aok nt (HDisplay.rnested l r) = aok nt r.
Proof. induction l as [|[g h] l IH]; intros r; cbn [HDisplay.rnested]; [reflexivity|rewrite aok_io; apply IH]. Qed.

Lemma rnestf_aok d d' : HDisplay.rnestf F d = Some d' -> aok nt d' = true.
Proof.
  unfold HDisplay.rnestf; intros R.
  destruct (HDisplay.rrun F (4 * HDisplay.asize d) d) as [[E os]|] eqn:Rr; [|discriminate].
  cbv zeta in R; destruct (_ && _); [injection R as <-|discriminate].
  rewrite rnested_aok; reflexivity.
Qed.

Lemma lifts_aok : forall n, (forall rf d, aok nt d = true -> aok nt (HDisplay.lifts F n rf d) = true)
                         /\ (forall t, tok nt t = true -> tok nt (HDisplay.tlifts F n t) = true).
Proof.
  induction n as [|n [IHa IHt]]; [split; auto|split].
  - intros rf d K; destruct d as [| |x y|g b|g t b|g b]; cbn [HDisplay.lifts aok] in *; rewrite ?andb_true_iff in *.
    + reflexivity.
    + reflexivity.
    + assert (P : aok nt (ACompose x y) = true) by (cbn [aok]; rewrite andb_true_iff; exact K).
      pose proof (pushin_aok x y P) as Q.
      destruct (HDisplay.pushin F x y) as [| |x' y'| | |]; cbn beta iota; try (apply IHa; exact Q).
      cbn [aok] in Q; rewrite andb_true_iff in Q; destruct Q; apply rnest_aok; apply IHa; assumption.
    + apply IHa, K.
    + destruct rf; [destruct (HDisplay.rlong 2 (AInner g t b)); [destruct (HDisplay.rlong (S HDisplay.rmax) (AInner g t b))|]|];
        cbn [andb negb].
      1: destruct (HDisplay.rnestf F (AInner g t b)) as [d'|] eqn:Rf; [exact (rnestf_aok _ _ Rf)|].
      2: destruct (HDisplay.rform F (AInner g t b)) as [d'|] eqn:Rf; [exact (rform_aok _ _ Rf)|].
      all: destruct K as [Kt Kb]; apply tlook_tok in Kt;
        destruct (HDisplay.tlook t) as [h [o|] [|j]|u p|h t'|h o j p] eqn:Et;
        cbn beta iota; try (apply (contr_aok _ _ (IHa _) IHt); assumption);
        try (cbn [aok]; rewrite (IHt _ Kt), (IHa _ b Kb); reflexivity).
      all: destruct (HDisplay.unwk_small F h b) as [b'|] eqn:E;
        [rewrite aok_io; apply IHa, (proj1 (unwk_aok h) b b' (unwk_small_some h b b' E) Kb)
        |apply (contr_aok _ _ (IHa _) IHt); assumption].
    + apply IHa, K.
  - intros t K; destruct t; cbn [HDisplay.tlifts tok] in *; rewrite ?andb_true_iff in *.
    + reflexivity.
    + destruct K; split; [assumption|apply IHa; assumption].
    + apply IHt, K.
    + apply IHa, K.
Qed.

Lemma post_aok d : aok nt d = true -> aok nt (HDisplay.post F d) = true.
Proof. intros K; unfold HDisplay.post; apply (proj1 (lifts_aok _)), (proj1 (proj1 lassoc_aok d K)). Qed.

(** ** The display means the word *)

(** Reading references through the model's own atoms. *)
Lemma dden_real ρ : (forall k x, ρ k x = catom (base + k) x) ->
  (forall d (c : U), dden ρ d c = @ca M d c)
  /\ (forall t (c : U), @ct (upd ρ) t c = @ct M t c).
Proof.
  intros Hρ; unfold dden; apply exp_mind; intros; simpl; try reflexivity;
    [destruct (Nat.leb base n) eqn:L; [apply Nat.leb_le in L; rewrite Hρ; f_equal; lia|reflexivity]|..];
    rewrite ?H, ?H0; reflexivity.
Qed.

Lemma display_spec shr T i shared root : Inv T -> (exists ci, RId T i ci /\ WOk ci) ->
  HDisplay.display_s F base shr T i = Some (shared, root) ->
  Forall (fun d => aok nt d = true) shared /\ aok nt root = true /\
  ((forall s d, nth_error shared s = Some d -> forall x, catom (base + s) x = @ca M d x) ->
   forall ci, RId T i ci -> forall c, @ca M root c = wden ci c).
Proof.
  intros I Hi E; unfold HDisplay.display_s in E; cbv zeta in E.
  match type of E with context [HDisplay.dref T base shr ?cnt ?grp ?fu i HDisplay.dstart] =>
    destruct (HDisplay.dref T base shr cnt grp fu i HDisplay.dstart) as [[r D]|] eqn:Er; [|discriminate];
    injection E as <- <-;
    destruct (proj1 (disp_spec T I shr cnt grp fu) i _ r D (DInv_start T) Hi Er) as [DI [_ [_ [Kr Sr]]]]
  end.
  split; [|split; [apply (post_aok r Kr)|]].
  { rewrite Forall_forall; intros d Hd; apply in_map_iff in Hd as [[j d0] [<- Hd]]; apply In_nth_error in Hd as [k Hk].
    destruct (di_defs T D DI k j d0 Hk) as [_ [K _]]; apply (post_aok d0 K). }
  intros HS ci Hci c.
  set (ρ := fun k (x : U) => @catom M (base + k) x).
  assert (Ag : forall n, Agree T D ρ n).
  { intros n k; induction k as [k IHk] using (well_founded_induction lt_wf); intros j d Hk Lk cj Hj x.
    destruct (di_defs T D DI k j d Hk) as [_ [_ Sd]].
    unfold ρ at 1; rewrite (HS k (HDisplay.post F d)) by (rewrite nth_error_map, Hk; reflexivity).
    rewrite post_ca, <- (proj1 (dden_real ρ (fun _ _ => eq_refl)) d x).
    apply (Sd ρ); [|exact Hj]; intros k' j' d' Hk' Lk' cj' Hj' x'; apply (IHk k' Lk' j' d' Hk' ltac:(lia) cj' Hj' x'). }
  rewrite post_ca, <- (proj1 (dden_real ρ (fun _ _ => eq_refl)) r c).
  apply (Sr ρ (Ag _) ci Hci c).
Qed.

Theorem display_s_sound shr T i shared root ci : Inv T -> RId T i ci -> WOk ci ->
  HDisplay.display_s F base shr T i = Some (shared, root) ->
  (forall s d, nth_error shared s = Some d -> forall x, catom (base + s) x = @ca M d x) ->
  forall c, @ca M root c = wden ci c.
Proof.
  intros I Hi Oi E HS; apply (proj2 (proj2 (display_spec shr T i shared root I (ex_intro _ ci (conj Hi Oi)) E)) HS ci Hi).
Qed.

Lemma display_s_of T i x : HDisplay.display F base T i = Some x -> exists shr, HDisplay.display_s F base shr T i = Some x.
Proof.
  unfold HDisplay.display; destruct (HDisplay.display_s F base true T i) as [[sh r]|] eqn:E; [|discriminate].
  destruct (existsb HDisplay.alook (r :: sh)); intros E'; [exists false; exact E'|exists true; rewrite E; exact E'].
Qed.

Theorem display_sound T i shared root ci : Inv T -> RId T i ci -> WOk ci ->
  HDisplay.display F base T i = Some (shared, root) ->
  (forall s d, nth_error shared s = Some d -> forall x, catom (base + s) x = @ca M d x) ->
  forall c, @ca M root c = wden ci c.
Proof. intros I Hi Oi E; destruct (display_s_of T i _ E) as [shr E']; apply (display_s_sound shr T i shared root ci I Hi Oi E'). Qed.

(** ** What is shown is in range *)

Theorem display_s_aok shr T i shared root ci : Inv T -> RId T i ci -> WOk ci ->
  HDisplay.display_s F base shr T i = Some (shared, root) ->
  Forall (fun d => aok nt d = true) shared /\ aok nt root = true.
Proof.
  intros I Hi Oi E; destruct (display_spec shr T i shared root I (ex_intro _ ci (conj Hi Oi)) E) as [K1 [K2 _]]; auto.
Qed.

Theorem display_aok T i shared root ci : Inv T -> RId T i ci -> WOk ci ->
  HDisplay.display F base T i = Some (shared, root) ->
  Forall (fun d => aok nt d = true) shared /\ aok nt root = true.
Proof. intros I Hi Oi E; destruct (display_s_of T i _ E) as [shr E']; apply (display_s_aok shr T i shared root ci I Hi Oi E'). Qed.

End Sound.
