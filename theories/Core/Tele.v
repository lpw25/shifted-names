(** * Telescopes

    [tele T] is a context whose entries' values mention the entries
    outside them: an entry for [x] holds a value [A : T 0] in the scope of
    the telescope it extended.  Extending a telescope never touches what
    is already there.  An entry keeps its value as a payload [u⟨ρ⟩] and
    the telescope's label counts when it was added; looking it up
    composes onto [ρ] the shift past the entries added since, the
    difference between the current counts and the entry's ([shiftc]).
    Entries are kept as in [vmap] (a trie keyed by labels' keys holding
    skew-binary sequences), so a look-up is O(|key| + log n) plus the
    work on two count maps, and an extension O(|key|) plus one count
    update. *)

From Stdlib Require Import List String Bool StrictProp Arith Lia PArith.
From ShiftedNames.Core Require Import Strict Trie Label Var Counts Based Skew ATrie Repr Point Deep
  Adjustment Laws Scoped Indexed VMap NamesLaws.
Import ListNotations.

(** ** Shifting by a count map

    [shiftc d] sends [y⁽ʲ⁾] to [y⁽ᵈ⁽ʸ⁾⁺ʲ⁾]: an adjustment with root counts
    [d] and no entries.  It is well formed when [d] is keyed and used
    everywhere with default [0] ([cshiftok]), and scoped when it leaves
    the bound label alone; otherwise it is the identity. *)

Definition cshiftok (d : counts) : Prop :=
  keyed d /\ c_def d = Some 0 /\ forall k, cget d k <> None.

Definition kN : positive := label_key None.

Section Shift.

Context {T : nat -> Type}.

Local Notation TT := {K & T K}.

Definition nshiftc (d : counts) : @nadj TT := NAdj d AEmpty.

Definition rshiftc (d : counts) : radj TT := rto_adj (nshiftc d).

Lemma nwf_shiftc d : cshiftok d -> nwf (nshiftc d).
Proof.
  intros [Kd [Dd Ud]]; unfold nwf, nshiftc; rewrite nwfc_eq.
  assert (Hl : nlocalb (@NAdj TT d AEmpty) = true).
  { apply nlocalb_spec; cbn [nlocal]; split; [exact I|split; [exact Kd|split]].
    - intros k e H; discriminate.
    - intros l; apply Ud. }
  rewrite Hl, Dd; reflexivity.
Qed.

Lemma rapply_shiftc d v : cshiftok d ->
  rapply (rshiftc d) v = inl (mk_rvar (v_label v) (dval d (label_key (v_label v)) + v_index v)).
Proof.
  intros Hd; unfold rapply, rshiftc; rewrite radj_n_to_adj by apply nwf_shiftc, Hd.
  destruct v as [h i]; reflexivity.
Qed.

Lemma scoped_shiftc N d : cshiftok d -> dval d kN = 0 -> scoped N N (rshiftc d) = true.
Proof.
  intros Hd H0; apply scoped_spec; split.
  - intros i Hi; rewrite rapply_shiftc by exact Hd; cbn [v_label v_index].
    fold kN; rewrite H0; do 2 f_equal; lia.
  - intros v Hv; rewrite rapply_shiftc by exact Hd; rewrite result_wf_inl.
    destruct v as [[x|] i]; cbn in *; [reflexivity|].
    fold kN; rewrite H0; exact Hv.
Qed.

Definition shiftc {N} (d : counts) : adj T N N :=
  match scoped N N (rshiftc d) as b return scoped N N (rshiftc d) = b -> adj T N N with
  | true => fun H => mk_adj (rshiftc d) (Is_true_s_intro H)
  | false => fun _ => identity
  end eq_refl.

Lemma adj_raw_shiftc N d : cshiftok d -> dval d kN = 0 -> adj_raw (@shiftc N d) = rshiftc d.
Proof.
  intros Hd H0; unfold shiftc; generalize (@eq_refl _ (scoped N N (rshiftc d))).
  generalize (scoped N N (rshiftc d)) at 2 3; intros b E.
  destruct b; [reflexivity|]; rewrite scoped_shiftc in E by assumption; discriminate.
Qed.

Lemma apply_shiftc N d (v : var N) : cshiftok d -> dval d kN = 0 ->
  apply (@shiftc N d) v
  = inl (mk_rvar (v_label (var_raw v)) (dval d (label_key (v_label (var_raw v))) + v_index (var_raw v))).
Proof. intros Hd H0; unfold apply; rewrite adj_raw_shiftc by assumption; apply rapply_shiftc, Hd. Qed.

#[local] Transparent identity compose out_free.

(** A shift by no counts is the identity. *)
Lemma shiftc_zero N d : cshiftok d -> (forall k, dval d k = 0) -> @shiftc N d = identity.
Proof.
  intros Hd Z; apply extensionality; intros v.
  rewrite apply_shiftc by auto; unfold apply; cbn [adj_raw identity]; rewrite rapply_identity.
  rewrite Z; destruct (var_raw v); reflexivity.
Qed.

(** One more [x]: a shift past [x] after it. *)
Lemma shiftc_succ N x d d' :
  cshiftok d -> dval d kN = 0 -> cshiftok d' -> dval d' kN = 0 ->
  (forall k, dval d' k = (if Pos.eqb k (label_key (Some x)) then 1 else 0) + dval d k) ->
  @shiftc N d' = compose (out_free x identity) (shiftc d).
Proof.
  intros Hd H0 Hd' H0' E; apply extensionality; intros v.
  rewrite apply_shiftc by auto; unfold apply; cbn [adj_raw compose out_free identity].
  rewrite rapply_compose; fold (apply (@shiftc N d) v); rewrite apply_shiftc by auto.
  rewrite rapply_push_outer, rapply_identity; rewrite E.
  destruct (var_raw v) as [h i]; cbn [v_label v_index]; unfold shift_rvar; cbn [v_label v_index].
  rewrite <- label_key_eqb, Pos.eqb_sym, Bool.andb_true_r.
  destruct (Pos.eqb (label_key (Some x)) (label_key h)); reflexivity.
Qed.

End Shift.

(** ** Label counts

    A telescope's counts are used everywhere with default [0] and are [0]
    at the bound label; an entry's counts are below the current ones. *)

Definition cop_tsub : cop.
Proof.
  refine {| cop_f := fun x y => Some (oval x - oval y); cop_l := fun _ => MMap; cop_r := fun _ => MMap |};
    intros; discriminate.
Defined.

(** The difference, truncated. *)
Definition cdiff : counts -> counts -> counts := cmap2 cop_tsub.

Lemma cget_cdiff a b k : cget (cdiff a b) k = Some (dval a k - dval b k).
Proof. apply cget_cmap2. Qed.

Lemma dval_cdiff a b k : dval (cdiff a b) k = dval a k - dval b k.
Proof. unfold dval at 1; rewrite cget_cdiff; reflexivity. Qed.

Lemma cshiftok_cdiff a b : keyed a -> keyed b -> c_def a = Some 0 -> cshiftok (cdiff a b).
Proof.
  intros Ka Kb Da; split; [apply keyed_cmap2; assumption|split].
  - cbn [cdiff cmap2 c_def cop_f cop_tsub]; rewrite Da; reflexivity.
  - intros k; rewrite cget_cdiff; discriminate.
Qed.

(** One more [x]. *)
Definition cinc (x : label) (c : counts) : counts := cplus (cone (label_key (Some x)) 1) c.

Lemma dval_cinc x c k : dval (cinc x c) k = (if Pos.eqb k (label_key (Some x)) then 1 else 0) + dval c k.
Proof.
  unfold cinc; rewrite dval_cplus; unfold dval at 1; rewrite cget_cone.
  destruct (Pos.eqb k _); reflexivity.
Qed.

Lemma keyed_cinc x c : keyed c -> keyed (cinc x c).
Proof. intros K; apply keyed_cmap2; [apply keyed_cone|exact K]. Qed.

Lemma c_def_cinc x c : c_def c = Some 0 -> c_def (cinc x c) = Some 0.
Proof. intros D; cbn [cinc cplus cmap2 c_def cone cop_f cop_plus]; rewrite D; reflexivity. Qed.

Definition cnowb (c : counts) : bool := keyedb c && oeqb (c_def c) (Some 0) && Nat.eqb (dval c kN) 0.

Lemma cnowb_spec c : cnowb c = true <-> keyed c /\ c_def c = Some 0 /\ dval c kN = 0.
Proof. unfold cnowb; rewrite !andb_true_iff, keyedb_spec, oeqb_spec, Nat.eqb_eq; tauto. Qed.

Lemma cnowb_uniform0 : cnowb uniform0 = true.
Proof. reflexivity. Qed.

Lemma kN_not_named x : Pos.eqb kN (label_key (Some x)) = false.
Proof. unfold kN; rewrite label_key_eqb; reflexivity. Qed.

Lemma cnowb_cinc x c : cnowb c = true -> cnowb (cinc x c) = true.
Proof.
  rewrite !cnowb_spec; intros [K [D Z]]; split; [apply keyed_cinc, K|split; [apply c_def_cinc, D|]].
  rewrite dval_cinc, kN_not_named, Z; reflexivity.
Qed.

(** [a] is below [b]. *)
Definition cleqb (a b : counts) : bool := ceqb (cdiff a b) uniform0.

Lemma cleqb_spec a b : cleqb a b = true <-> forall k, dval a k <= dval b k.
Proof.
  unfold cleqb; rewrite ceqb_spec; split.
  - intros E k; pose proof (cget_cdiff a b k) as G; rewrite E, cget_uniform0 in G.
    injection G; lia.
  - intros H; apply counts_ext; intros k; rewrite cget_cdiff, cget_uniform0.
    specialize (H k); f_equal; lia.
Qed.

(** The shift for an entry with counts [s], at current counts [c]. *)
Lemma shiftc_cdiff_ok c s : cnowb c = true -> keyedb s && cleqb s c = true ->
  cshiftok (cdiff c s) /\ dval (cdiff c s) kN = 0.
Proof.
  rewrite cnowb_spec, andb_true_iff, keyedb_spec, cleqb_spec; intros [K [D Z]] [Ks L].
  split; [apply cshiftok_cdiff; assumption|].
  rewrite dval_cdiff, Z; reflexivity.
Qed.

(** ** Payloads *)

(** A value [u] of scope [K] with an adjustment [ρ] still to be applied:
    [u⟨ρ⟩]. *)
Record pay (T : nat -> Type) (M : nat) : Type := Pay { pK : nat; pu : T pK; pρ : adj T pK M }.

Arguments Pay {T M pK} _ _.
Arguments pK {T M} _.
Arguments pu {T M} _.
Arguments pρ {T M} _.

(** The payload with [σ] after it. *)
Definition pmapc {T M L} (σ : adj T M L) (p : pay T M) : pay T L := Pay (pu p) (compose σ (pρ p)).

(** ** Telescopes *)

Section Tele.

Context {T : nat -> Type}.

(** An entry: its value, and the telescope's counts when it was added. *)
Record tentry : Type := TEntry { eK : nat; eu : T eK; eρ : adj T eK 0; esnap : counts }.

Definition tentb (c : counts) (o : option tentry) : bool :=
  match o with Some e => keyedb (esnap e) && cleqb (esnap e) c | None => true end.

Definition tokb (m : vmap (option tentry)) (c : counts) : bool :=
  cnowb c && List.forallb (fun xia => tentb c (snd xia)) (vsupport m).

Record tele : Type := mk_tele { tents : vmap (option tentry); tnow : counts; tok : Is_true_s (tokb tents tnow) }.

Lemma forallb_vsupport {D} `{VDefault D} `{!VDefaultOk D} (f : D -> bool) (m : vmap D) :
  f vdef = true ->
  List.forallb (fun xia => f (snd xia)) (vsupport m) = true
  <-> forall x i, f (vget m x i) = true.
Proof.
  intros Hd; rewrite List.forallb_forall; split.
  - intros Hf x i; destruct (vdefb (vget m x i)) eqn:E.
    + apply vdefb_spec in E; rewrite E; exact Hd.
    + apply vdefb_false in E; apply (Hf (x, i, vget m x i)), In_vsupport; split; [reflexivity|exact E].
  - intros Hf [[x i] a] Hin; apply In_vsupport in Hin as [<- _]; apply Hf.
Qed.

Lemma tokb_spec m c : tokb m c = true <-> cnowb c = true /\ forall x i, tentb c (vget m x i) = true.
Proof. unfold tokb; rewrite andb_true_iff, (forallb_vsupport (tentb c)) by reflexivity; tauto. Qed.

Lemma tele_ok (Γ : tele) : cnowb (tnow Γ) = true /\ forall x i, tentb (tnow Γ) (vget (tents Γ) x i) = true.
Proof. apply tokb_spec, Is_true_s_elim, tok. Qed.

Lemma tele_eq (Γ Δ : tele) : tents Γ = tents Δ -> tnow Γ = tnow Δ -> Γ = Δ.
Proof. destruct Γ, Δ; cbn; intros -> ->; reflexivity. Qed.

(** *** The empty telescope *)

Lemma tempty_ok : Is_true_s (tokb vempty uniform0).
Proof. apply Is_true_s_intro, tokb_spec; split; [reflexivity|intros x i; rewrite vget_empty; reflexivity]. Qed.

Definition tempty : tele := mk_tele vempty uniform0 tempty_ok.

(** *** Extension: [Γ & x ~ A] *)

Definition tnew (Γ : tele) (A : T 0) : tentry := TEntry 0 A identity (tnow Γ).

Lemma tcons_ok (Γ : tele) (x : label) (A : T 0) :
  Is_true_s (tokb (vcons (tents Γ) x (Some (tnew Γ A))) (cinc x (tnow Γ))).
Proof.
  apply Is_true_s_intro, tokb_spec; destruct (tele_ok Γ) as [Hc He].
  assert (Hle : forall s, cleqb s (tnow Γ) = true -> cleqb s (cinc x (tnow Γ)) = true).
  { intros s; rewrite !cleqb_spec; intros L k; rewrite dval_cinc; specialize (L k); lia. }
  split; [apply cnowb_cinc, Hc|intros y i].
  rewrite vget_vcons; destruct (String.eqb x y); [destruct i|].
  - cbn [tentb tnew esnap]; apply cnowb_spec in Hc as [K _].
    apply keyedb_spec in K; rewrite K; apply Hle, cleqb_spec; reflexivity.
  - specialize (He x i); destruct (vget (tents Γ) x i) as [e|]; [|reflexivity].
    cbn [tentb] in *; apply andb_true_iff in He as [K L]; rewrite K; apply Hle, L.
  - specialize (He y i); destruct (vget (tents Γ) y i) as [e|]; [|reflexivity].
    cbn [tentb] in *; apply andb_true_iff in He as [K L]; rewrite K; apply Hle, L.
Qed.

Definition tcons (Γ : tele) (x : label) (A : T 0) : tele :=
  mk_tele (vcons (tents Γ) x (Some (tnew Γ A))) (cinc x (tnow Γ)) (tcons_ok Γ x A).

(** *** Look-up

    The [i]-th innermost entry for [x], as a payload in the scope of the
    whole telescope. *)

Definition tlook (c : counts) (e : tentry) : pay T 0 := Pay (eu e) (compose (shiftc (cdiff c (esnap e))) (eρ e)).

Definition tget (Γ : tele) (x : label) (i : nat) : option (pay T 0) :=
  match vget (tents Γ) x i with Some e => Some (tlook (tnow Γ) e) | None => None end.

Theorem tget_empty x i : tget tempty x i = None.
Proof. unfold tget; cbn [tents tempty]; rewrite vget_empty; reflexivity. Qed.

#[local] Transparent identity compose out_free.

(** One more entry for [x] shifts every look-up past [x]. *)
Lemma tlook_cinc x c e :
  cnowb c = true -> keyedb (esnap e) && cleqb (esnap e) c = true ->
  tlook (cinc x c) e = pmapc (out_free x identity) (tlook c e).
Proof.
  intros Hc He; unfold tlook, pmapc; cbn [pu pρ]; f_equal.
  rewrite compose_assoc; f_equal.
  destruct (shiftc_cdiff_ok c (esnap e) Hc He) as [Hd H0].
  assert (He' : keyedb (esnap e) && cleqb (esnap e) (cinc x c) = true).
  { apply andb_true_iff in He as [K L]; rewrite K; cbn [andb]; rewrite cleqb_spec in L |- *.
    intros k; rewrite dval_cinc; specialize (L k); lia. }
  destruct (shiftc_cdiff_ok (cinc x c) (esnap e) (cnowb_cinc x c Hc) He') as [Hd' H0'].
  apply shiftc_succ; try assumption.
  intros k; rewrite !dval_cdiff, dval_cinc.
  apply andb_true_iff in He as [_ L]; rewrite cleqb_spec in L; specialize (L k).
  destruct (Pos.eqb k _); lia.
Qed.

(** The new entry, weakened past itself. *)
Theorem tget_here Γ x A : tget (tcons Γ x A) x 0 = Some (Pay A (out_free x identity)).
Proof.
  unfold tget; cbn [tcons tents tnow]; rewrite vget_vcons, String.eqb_refl.
  destruct (tele_ok Γ) as [Hc _]; f_equal.
  assert (He : keyedb (esnap (tnew Γ A)) && cleqb (esnap (tnew Γ A)) (tnow Γ) = true).
  { cbn [tnew esnap]; apply cnowb_spec in Hc as [K _]; apply keyedb_spec in K; rewrite K.
    apply cleqb_spec; reflexivity. }
  rewrite (tlook_cinc x _ _ Hc He); unfold tlook, pmapc; cbn [tnew eu eρ esnap pu pρ].
  destruct (shiftc_cdiff_ok _ _ Hc He) as [Hd _].
  rewrite (shiftc_zero 0 _ Hd) by (intros k; rewrite dval_cdiff; cbn [tnew esnap]; lia).
  rewrite !compose_identity_r; reflexivity.
Qed.

(** An older entry, weakened past the new one. *)
Lemma tget_old Γ x (e : option tentry) :
  (forall e', e = Some e' -> tentb (tnow Γ) e = true) ->
  match e with Some e => Some (tlook (cinc x (tnow Γ)) e) | None => None end
  = option_map (pmapc (out_free x identity))
      (match e with Some e => Some (tlook (tnow Γ) e) | None => None end).
Proof.
  intros H; destruct e as [e|]; [|reflexivity]; cbn [option_map]; f_equal.
  apply tlook_cinc; [apply (tele_ok Γ)|apply (H e eq_refl)].
Qed.

Theorem tget_there Γ x A i :
  tget (tcons Γ x A) x (S i) = option_map (pmapc (out_free x identity)) (tget Γ x i).
Proof.
  unfold tget; cbn [tcons tents tnow]; rewrite vget_vcons, String.eqb_refl.
  apply tget_old; intros; apply (tele_ok Γ).
Qed.

Theorem tget_other Γ x A y i : x <> y ->
  tget (tcons Γ x A) y i = option_map (pmapc (out_free x identity)) (tget Γ y i).
Proof.
  intros Hne; unfold tget; cbn [tcons tents tnow]; rewrite vget_vcons.
  apply String.eqb_neq in Hne; rewrite Hne.
  apply tget_old; intros; apply (tele_ok Γ).
Qed.

(** *** Transport: [σ ▹ Γ]

    Each entry moves to its variable's image under [σ], or leaves when
    [σ] substitutes it by a term, and [σ] is composed onto its payload: no
    value is touched.  The entries' counts restart from [uniform0], so the
    payloads are stored in the scope of the whole transported telescope.
    The laws need [σ] injective on the entries. *)

Definition tmapf (σ : adj T 0 0) : label -> nat -> option (label * nat) := ren_at σ.

Definition tmove (σ : adj T 0 0) (c : counts) (o : option tentry) : option tentry :=
  match o with
  | Some e => let p := pmapc σ (tlook c e) in Some (TEntry (pK p) (pu p) (pρ p) uniform0)
  | None => None
  end.

Lemma ttrans_ok σ (Γ : tele) :
  Is_true_s (tokb (vrename (tmapf σ) (vmapf (tmove σ (tnow Γ)) (tents Γ))) uniform0).
Proof.
  apply Is_true_s_intro, tokb_spec; split; [reflexivity|].
  apply (vrename_forall (fun o => tentb uniform0 o = true)); [reflexivity|].
  intros x i; rewrite vget_vmapf by reflexivity.
  destruct (vget (tents Γ) x i); reflexivity.
Qed.

Definition ttrans (σ : adj T 0 0) (Γ : tele) : tele :=
  mk_tele (vrename (tmapf σ) (vmapf (tmove σ (tnow Γ)) (tents Γ))) uniform0 (ttrans_ok σ Γ).

(** [σ] sends no two entries of [Γ] to the same variable. *)
Definition tinj (σ : adj T 0 0) (Γ : tele) : Prop :=
  forall x1 i1 x2 i2 w, tget Γ x1 i1 <> None -> tget Γ x2 i2 <> None ->
    apply_var σ (fvar x1 i1) = Rename w -> apply_var σ (fvar x2 i2) = Rename w -> x1 = x2 /\ i1 = i2.

Lemma tget_none Γ x i : tget Γ x i <> None <-> vget (tents Γ) x i <> None.
Proof. unfold tget; destruct (vget _ x i); split; congruence. Qed.

Lemma tmapf_some σ x i y j : tmapf σ x i = Some (y, j) <-> apply_var σ (fvar x i) = Rename (fvar y j).
Proof. apply ren_at_some. Qed.

Lemma tmapf_vinj σ Γ : tinj σ Γ -> vinj (tmapf σ) (vmapf (tmove σ (tnow Γ)) (tents Γ)).
Proof.
  intros H x1 i1 x2 i2 [y j] H1 H2 E1 E2; rewrite vget_vmapf in H1, H2 by reflexivity.
  apply tmapf_some in E1, E2; apply (H x1 i1 x2 i2 (fvar y j)); try assumption; apply tget_none.
  - destruct (vget (tents Γ) x1 i1); [discriminate|contradiction].
  - destruct (vget (tents Γ) x2 i2); [discriminate|contradiction].
Qed.

(** An entry moves to its variable's image, with [σ] after its payload. *)
Theorem tget_ttrans σ Γ x i y j p : tinj σ Γ ->
  apply_var σ (fvar x i) = Rename (fvar y j) -> tget Γ x i = Some p ->
  tget (ttrans σ Γ) y j = Some (pmapc σ p).
Proof.
  intros Hi Ev Ep; unfold tget in *; cbn [ttrans tents tnow].
  destruct (vget (tents Γ) x i) as [e|] eqn:Ee; [|discriminate]; injection Ep as <-.
  rewrite (vget_vrename_hit _ _ (tmapf_vinj σ Γ Hi) x i y j).
  - rewrite vget_vmapf, Ee by reflexivity; cbn [tmove]; f_equal.
    unfold tlook at 1; cbn [eu eρ esnap]; rewrite shiftc_zero;
      [|apply cshiftok_cdiff; [apply keyedb_spec; reflexivity|apply keyedb_spec; reflexivity|reflexivity]
       |intros k; rewrite dval_cdiff; reflexivity].
    rewrite compose_identity_l; reflexivity.
  - rewrite vget_vmapf, Ee by reflexivity; discriminate.
  - apply tmapf_some, Ev.
Qed.

(** Nothing else is in [σ ▹ Γ]. *)
Theorem tget_ttrans_none σ Γ y j : tinj σ Γ ->
  (forall x i, tget Γ x i <> None -> apply_var σ (fvar x i) <> Rename (fvar y j)) ->
  tget (ttrans σ Γ) y j = None.
Proof.
  intros Hi Hn; unfold tget; cbn [ttrans tents tnow].
  rewrite (vget_vrename_miss _ _ (tmapf_vinj σ Γ Hi)); [reflexivity|].
  intros x i Hx Ef; rewrite vget_vmapf in Hx by reflexivity; apply tmapf_some in Ef.
  apply (Hn x i); [apply tget_none; destruct (vget (tents Γ) x i); [discriminate|contradiction]|exact Ef].
Qed.

End Tele.

(** ** Values

    What users see: the value at [x⁽ⁱ⁾] as a term of the whole
    telescope, the payload substituted by the syntax's laws (found by
    instance search). *)

Definition tval {T : nat -> Type} {tv : forall K, var K -> T K} {sub : forall N M, adj T N M -> T N -> T M}
  {L : SubstLaw T tv sub} (Γ : tele (T := T)) (x : label) (i : nat) : option (T 0) :=
  match tget Γ x i with Some p => Some (sub (pK p) 0 (pρ p) (pu p)) | None => None end.

Section Values.

Context {T : nat -> Type} {tv : forall K, var K -> T K} {sub : forall N M, adj T N M -> T N -> T M}
  {L : SubstLaw T tv sub}.

Local Notation tval := (tval (L := L)).

#[local] Transparent identity out_free cform cform_id.

Theorem tval_empty x i : tval tempty x i = None.
Proof. unfold tval; rewrite tget_empty; reflexivity. Qed.

(** The new entry, weakened past itself. *)
Theorem tval_here (Γ : tele (T := T)) x A : tval (tcons Γ x A) x 0 = Some (sub 0 0 ⟦ \ x as _ ⟧ A).
Proof. unfold tval; rewrite tget_here; reflexivity. Qed.

Lemma tval_shift x (o : option (pay T 0)) :
  match option_map (pmapc (out_free x identity)) o with Some p => Some (sub (pK p) 0 (pρ p) (pu p)) | None => None end
  = option_map (sub 0 0 ⟦ \ x as _ ⟧) (match o with Some p => Some (sub (pK p) 0 (pρ p) (pu p)) | None => None end).
Proof.
  destruct o as [p|]; [|reflexivity]; cbn [option_map pmapc pK pu pρ]; f_equal.
  change (⟦ \ x as _ ⟧ : adj T 0 0) with (out_free x (@identity T 0)); symmetry; apply (sl_comp _ _ _ L).
Qed.

(** An older entry, weakened past the new one. *)
Theorem tval_there (Γ : tele (T := T)) x A i : tval (tcons Γ x A) x (S i) = option_map (sub 0 0 ⟦ \ x as _ ⟧) (tval Γ x i).
Proof. unfold tval; rewrite tget_there; apply tval_shift. Qed.

Theorem tval_other (Γ : tele (T := T)) x A y i : x <> y ->
  tval (tcons Γ x A) y i = option_map (sub 0 0 ⟦ \ x as _ ⟧) (tval Γ y i).
Proof. intros Hne; unfold tval; rewrite tget_other by exact Hne; apply tval_shift. Qed.

(** Transport: an entry moves to its variable's image, substituted. *)
Theorem tval_ttrans σ (Γ : tele (T := T)) x i y j A : tinj σ Γ ->
  apply_var σ (fvar x i) = Rename (fvar y j) -> tval Γ x i = Some A ->
  tval (ttrans σ Γ) y j = Some (sub 0 0 σ A).
Proof.
  intros Hi Ev; unfold tval; destruct (tget Γ x i) as [p|] eqn:Ep; [|discriminate].
  intros E; injection E as <-; rewrite (tget_ttrans σ Γ x i y j p Hi Ev Ep); cbn [pmapc pK pu pρ].
  f_equal; symmetry; apply (sl_comp _ _ _ L).
Qed.

Theorem tval_ttrans_none σ (Γ : tele (T := T)) y j : tinj σ Γ ->
  (forall x i, tval Γ x i <> None -> apply_var σ (fvar x i) <> Rename (fvar y j)) ->
  tval (ttrans σ Γ) y j = None.
Proof.
  intros Hi Hn; unfold tval; rewrite tget_ttrans_none; [reflexivity|exact Hi|].
  intros x i Hx; apply Hn; unfold tval; destruct (tget Γ x i); [discriminate|contradiction].
Qed.

End Values.
