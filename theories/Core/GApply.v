(** * Applying an adjustment along any kind of step

    [ggapply] applies a raw adjustment along any kind of step [D], read
    for the substituted sort by [dext] (a depth of binders crossed, with
    what it says of the scopes), into any results [Res]: a variable
    result built by [vres], a payload result by [pres] from the payload's
    own morphism. *)

From Stdlib Require Import PArith Arith List Lia Bool StrictProp Eqdep_dec.
From ShiftedNames.Core Require Import Trie Label Var Counts Based Skew ATrie Repr Point Deep Compose
  Lookup Adjustment Laws Scoped Indexed Syntax.
Import ListNotations.

(** A step's view for the substituted sort: binders crossed, [K] and [L]
    being [N] and [M] under them. *)
Record vext (N M K L : nat) : Type := mkvext {
  vd : nat; vK : Is_true_s (Nat.eqb K (vd + N)); vL : Is_true_s (Nat.eqb L (vd + M)) }.
Arguments mkvext {N M K L} vd vK vL.
Arguments vd {N M K L} _.
Arguments vK {N M K L} _.
Arguments vL {N M K L} _.

Lemma vext_K {N M K L} (e : vext N M K L) : K = vd e + N.
Proof. apply Nat.eqb_eq, Is_true_s_elim, vK. Qed.

Lemma vext_L {N M K L} (e : vext N M K L) : L = vd e + M.
Proof. apply Nat.eqb_eq, Is_true_s_elim, vL. Qed.

(** ** Arithmetic on variables *)

(** ** Arithmetic on variables *)

(** Moving a variable out from under [k] bound binders, and back in. *)
Definition rdown (k : nat) (w : rvar) : rvar :=
  match v_label w with None => mk_rvar None (v_index w - k) | Some _ => w end.

Definition rup (k : nat) (w : rvar) : rvar :=
  match v_label w with None => mk_rvar None (k + v_index w) | Some _ => w end.

(** ** Facts about locations and scoping *)

Section Facts.

Context {T : Type} {TS : TermScope T}.

Local Abbreviation nadj := (@nadj T).
Local Abbreviation entry := (@entry T).
Local Abbreviation target := (@target T).

(** A raw adjustment scoped from [K] to [M]. *)
Definition aok (K M : nat) (x : nadj) : bool :=
  nwfc (fun r => r) x && (scoped_tail K M x && pscopedc M (fun r => r) x).

(** An adjustment with its root read through [rt] (a lazy base,
    Lookup.v). *)
Definition absn (rt : counts -> lbase) (x : nadj) : nadj :=
  match x with NAdj r es => NAdj (lcounts (rt r)) es end.

Lemma aok_wf K M x : aok K M x = true -> nwf x.
Proof. unfold aok; rewrite andb_true_iff; intros [H _]; exact H. Qed.

Lemma aok_local K M x : aok K M x = true -> nlocal x.
Proof. intros H; apply nwf_local, (aok_wf K M), H. Qed.

Lemma aok_scoped K M (a : radj T) : aok K M (radj_n a) = scoped K M a.
Proof. unfold aok, scoped; rewrite (radj_wf a); reflexivity. Qed.

(** Where a lookup ends rup: an entry found over base [Be]. *)
Lemma found_entry R (es : atrie entry) k Be h ts len p :
  nlocal (NAdj R es) ->
  option_map (unshift R) (aget k es) = Some (unshift Be (Entry h ts len p)) ->
  label_key h = k /\ kgood ts /\ klength ts = len
  /\ (forall i Bt t, i < len -> option_map (unshift Be) (knth ts i) = Some (unshift Bt t) ->
                     napply (NAdj R es) (mk_rvar h i) = tresult (unshift Bt t))
  /\ (forall i, len <= i -> napply (NAdj R es) (mk_rvar h i)
                           = inl (mk_rvar h (dval Be (label_key h) + (i - len + p))))
  /\ (forall i, i < len -> knth ts i <> None).
Proof.
  intros Hl E; pose proof Hl as [_ [_ [Hent _]]].
  destruct (aget k es) as [e0|] eqn:E0; [|discriminate]; cbn in E; injection E as E.
  destruct e0 as [h0 ts0 len0 p0]; destruct (Hent _ _ E0) as [[Hk [G0 [Hl0 _]]] _].
  cbn [unshift entry_based eunshift] in E; injection E as -> Ets -> Ep.
  assert (G : kgood ts) by (apply (kgood_unlift Be); rewrite <- Ets; apply kgood_klift, G0).
  assert (Hlen : klength ts = len) by (rewrite <- Hl0, <- (klength_klift R ts0), Ets, klength_klift; reflexivity).
  subst k; split; [reflexivity|split; [exact G|split; [exact Hlen|split; [|split]]]].
  - intros i Bt t Hi Et; cbn [napply v_label v_index]; rewrite E0; cbn [eapply].
    destruct (Nat.ltb_spec i len); [|lia].
    rewrite <- (knth_klift Be ts i G), <- Ets, knth_klift in Et by exact G0.
    destruct (knth ts0 i) as [t0|]; [|discriminate]; cbn in Et; injection Et as Et.
    rewrite Et; reflexivity.
  - intros i Hi; cbn [napply v_label v_index]; rewrite E0; cbn [eapply].
    destruct (Nat.ltb_spec i len); [lia|]; f_equal; f_equal; lia.
  - intros i Hi En; rewrite knth_spec in En by apply kgood_shape, G.
    apply nth_error_None in En; rewrite <- (klength_spec _ (kgood_shape _ G)) in En; lia.
Qed.

Lemma found_none R (es : atrie entry) l i :
  aget (label_key l) es = None -> napply (NAdj R es) (mk_rvar l i) = inl (mk_rvar l (dval R (label_key l) + i)).
Proof. intros E; cbn [napply v_label v_index]; rewrite E; reflexivity. Qed.

(** What the scoping of an adjustment says about its results. *)
Lemma res_wf K M x v :
  aok K M x = true -> wf_var K v = true ->
  match napply x v with
  | inl w => wf_var M w = true
  | inr (u, ρ) => aok (tscope u) M ρ = true
  end.
Proof.
  intros Hx Hv; pose proof (aok_wf _ _ _ Hx) as Hw.
  set (a := mk_radj x (Is_true_s_intro Hw)).
  assert (Hs : scoped K M a = true) by (rewrite <- aok_scoped; exact Hx).
  pose proof (proj2 (proj1 (scoped_spec K M a) Hs) v Hv) as H; unfold rapply in H; cbn [radj_n a] in H.
  destruct (napply x v) as [w|[u y]] eqn:E; [exact H|].
  assert (Hy : nwf y) by exact (nwf_payload x v u y Hw E).
  cbn [rpack result_wf rwf] in H; rewrite <- aok_scoped, radj_n_to_adj in H by exact Hy; exact H.
Qed.

Lemma wf_eq L L' w : L = L' -> wf_var L' w = true -> wf_var L w = true.
Proof. intros ->; auto. Qed.

Lemma up_wf M d w : wf_var M w = true -> wf_var (d + M) (rup d w) = true.
Proof.
  destruct w as [[x|] i]; cbn; [reflexivity|].
  intros H; apply Nat.ltb_lt in H; apply Nat.ltb_lt; lia.
Qed.

Lemma inner_wf {N M K L} (e : vext N M K L) rv :
  v_label rv = None -> v_index rv < vd e -> wf_var L rv = true.
Proof.
  intros Hl Hi; destruct rv as [h i]; cbn [v_label v_index] in Hl, Hi; subst h.
  unfold wf_var; cbn [v_label v_index]; apply Nat.ltb_lt.
  pose proof (vext_L e); lia.
Qed.

Lemma down_wf {N M K L} (e : vext N M K L) rv :
  wf_var K rv = true -> (v_label rv = None -> vd e <= v_index rv) ->
  wf_var N (rdown (vd e) rv) = true.
Proof.
  pose proof (vext_K e); destruct rv as [[x|] i]; cbn; [reflexivity|].
  intros H1 H2; specialize (H2 eq_refl); apply Nat.ltb_lt in H1; apply Nat.ltb_lt; lia.
Qed.

End Facts.

(** ** Strict wrappers used inside [gapply]

    From where a lookup found something, and the invariants, the scoping of
    the result. *)

Section Wrappers.

Context {T : Type} {TS : TermScope T}.

Local Abbreviation nadj := (@nadj T).
Local Abbreviation entry := (@entry T).
Local Abbreviation target := (@target T).

Lemma rel_some (rv : rvar) y : v_label rv = Some y -> v_label rv = None -> forall d, d <= v_index rv.
Proof. congruence. Qed.

Lemma rel_ge (rv : rvar) d : ~ v_index rv < d -> v_label rv = None -> d <= v_index rv.
Proof. intros H _; lia. Qed.

Lemma W_inner {N M K L} (e : vext N M K L) (rv : rvar) (Hl : v_label rv = None)
  (Hb : v_index rv < vd e) : Is_true_s (wf_var L rv).
Proof. apply Is_true_s_intro, (inner_wf e); [exact Hl|exact Hb]. Qed.

Lemma W_down {N M K L} (e : vext N M K L) (rv : rvar) (Hv : Is_true_s (wf_var K rv))
  (Hrel : v_label rv = None -> vd e <= v_index rv) :
  wf_var N (rdown (vd e) rv) = true.
Proof. apply down_wf; [apply Is_true_s_elim, Hv|exact Hrel]. Qed.

Lemma W_tHL {N M K L} (e : vext N M K L) : Is_true_s (Nat.eqb L (vd e + M)).
Proof. apply Is_true_s_intro, Nat.eqb_eq, vext_L. Qed.

Lemma W_HL {Kx L0 K L} Mx s (e : vext Kx L0 K L) (HL : Is_true_s (Nat.eqb L0 (s + Mx))) :
  Is_true_s (Nat.eqb L ((s + vd e) + Mx)).
Proof.
  apply Is_true_s_intro; apply Is_true_s_elim, Nat.eqb_eq in HL; apply Nat.eqb_eq.
  pose proof (vext_L e); lia.
Qed.

Lemma aok_squash K M (X : nadj) (Hx : Is_true_s (aok K M X)) : Squash (nlocal X).
Proof. apply Is_true_s_elim in Hx; exact (squash (aok_local _ _ _ Hx)). Qed.

Lemma found_at R (es : atrie entry) v' Be h ts len p :
  nlocal (NAdj R es) ->
  option_map (unshift R) (aget (label_key (v_label v')) es) = Some (unshift (lcounts Be) (Entry h ts len p)) ->
  h = v_label v'.
Proof.
  intros Hl H1; destruct (found_entry _ _ _ _ _ _ _ _ Hl H1) as [Hk _]; apply label_key_inj, Hk.
Qed.

(** A variable found as a target. *)
Lemma W_var Kx Mx s L0 {K L} (e : vext Kx L0 K L) R (es : atrie entry) v' (Hv' : wf_var Kx v' = true)
  Be h ts len p Bt y' j
  (HL : Is_true_s (Nat.eqb L0 (s + Mx))) (Hx : Is_true_s (aok Kx Mx (NAdj R es)))
  (H1 : Squash (option_map (unshift R) (aget (label_key (v_label v')) es) = Some (unshift (lcounts Be) (Entry h ts len p))))
  (Hi : v_index v' < len)
  (H2 : Squash (option_map (unshift (lcounts Be)) (knth ts (v_index v')) = Some (unshift (lcounts Bt) (TVar y' j)))) :
  Is_true_s (wf_var L (rup (s + vd e) (mk_rvar y' (ldval Bt (label_key y') + j)))).
Proof.
  rewrite ldval_spec;
  destruct H1 as [H1], H2 as [H2]; apply Is_true_s_elim in Hx, HL; apply Nat.eqb_eq in HL.
  apply Is_true_s_intro; pose proof (aok_local _ _ _ Hx) as Hl.
  pose proof (found_at _ _ _ _ _ _ _ _ Hl H1) as Eh.
  destruct (found_entry _ _ _ _ _ _ _ _ Hl H1) as [_ [_ [_ [Ht _]]]].
  pose proof (res_wf Kx Mx _ v' Hx Hv') as Hr; rewrite (rvar_eta v'), <- Eh, (Ht _ (lcounts Bt) _ Hi H2) in Hr; cbn in Hr.
  pose proof (vext_L e); apply (wf_eq L ((s + vd e) + Mx)); [lia|apply up_wf, Hr].
Qed.

(** A payload found as a target. *)
Lemma W_pay Kx Mx R (es : atrie entry) v' (Hv' : wf_var Kx v' = true) Be h ts len p Bt u (rho : nadj)
  (Hx : Is_true_s (aok Kx Mx (NAdj R es)))
  (H1 : Squash (option_map (unshift R) (aget (label_key (v_label v')) es) = Some (unshift (lcounts Be) (Entry h ts len p))))
  (Hi : v_index v' < len)
  (H2 : Squash (option_map (unshift (lcounts Be)) (knth ts (v_index v')) = Some (unshift (lcounts Bt) (TBind u rho)))) :
  Is_true_s (aok (tscope u) Mx (absn (LAdd Bt) rho)).
Proof.
  destruct H1 as [H1], H2 as [H2]; apply Is_true_s_elim in Hx.
  apply Is_true_s_intro; pose proof (aok_local _ _ _ Hx) as Hl.
  pose proof (found_at _ _ _ _ _ _ _ _ Hl H1) as Eh.
  destruct (found_entry _ _ _ _ _ _ _ _ Hl H1) as [_ [_ [_ [Ht _]]]].
  pose proof (res_wf Kx Mx _ v' Hx Hv') as Hr; rewrite (rvar_eta v'), <- Eh, (Ht _ (lcounts Bt) _ Hi H2) in Hr.
  destruct rho as [r0 es0]; exact Hr.
Qed.

(** Pass-through. *)
Lemma W_pass Kx Mx s L0 {K L} (e : vext Kx L0 K L) R (es : atrie entry) v' (Hv' : wf_var Kx v' = true) Be h ts len p
  (HL : Is_true_s (Nat.eqb L0 (s + Mx))) (Hx : Is_true_s (aok Kx Mx (NAdj R es)))
  (H1 : Squash (option_map (unshift R) (aget (label_key (v_label v')) es) = Some (unshift (lcounts Be) (Entry h ts len p))))
  (Hi : ~ v_index v' < len) :
  Is_true_s (wf_var L (rup (s + vd e) (mk_rvar h (ldval Be (label_key h) + (v_index v' - len + p))))).
Proof.
  rewrite ldval_spec;
  destruct H1 as [H1]; apply Is_true_s_elim in Hx, HL; apply Nat.eqb_eq in HL.
  apply Is_true_s_intro; pose proof (aok_local _ _ _ Hx) as Hl.
  pose proof (found_at _ _ _ _ _ _ _ _ Hl H1) as Eh.
  destruct (found_entry _ _ _ _ _ _ _ _ Hl H1) as [_ [_ [_ [_ [Hp _]]]]].
  pose proof (res_wf Kx Mx _ v' Hx Hv') as Hr; rewrite (rvar_eta v'), <- Eh, (Hp (v_index v') ltac:(lia)) in Hr; cbn in Hr.
  pose proof (vext_L e); apply (wf_eq L ((s + vd e) + Mx)); [lia|apply up_wf, Hr].
Qed.

(** No entry. *)
Lemma W_none Kx Mx s L0 {K L} (e : vext Kx L0 K L) R (es : atrie entry) v' (Hv' : wf_var Kx v' = true)
  (HL : Is_true_s (Nat.eqb L0 (s + Mx))) (Hx : Is_true_s (aok Kx Mx (NAdj (lcounts R) es)))
  (H1 : Squash (aget (label_key (v_label v')) es = None)) :
  Is_true_s (wf_var L (rup (s + vd e) (mk_rvar (v_label v') (ldval R (label_key (v_label v')) + v_index v')))).
Proof.
  rewrite ldval_spec; destruct H1 as [H1]; apply Is_true_s_elim in Hx, HL; apply Nat.eqb_eq in HL; apply Is_true_s_intro.
  pose proof (res_wf Kx Mx _ v' Hx Hv') as Hr.
  rewrite (rvar_eta v'), found_none in Hr by exact H1; cbn in Hr.
  pose proof (vext_L e); apply (wf_eq L ((s + vd e) + Mx)); [lia|apply up_wf, Hr].
Qed.

(** A target is always there below the length. *)
Lemma W_absurd R (es : atrie entry) k i Be h ts len p
  (Hl : Squash (nlocal (NAdj R es)))
  (H1 : Squash (option_map (unshift R) (aget k es) = Some (unshift (lcounts Be) (Entry h ts len p))))
  (Hi : i < len) (H2 : Squash (knth ts i = None)) : sEmpty.
Proof.
  destruct Hl as [Hl], H1 as [H1], H2 as [H2].
  destruct (found_entry _ _ _ _ _ _ _ _ Hl H1) as [_ [_ [_ [_ [_ Hn]]]]].
  exfalso; exact (Hn i Hi H2).
Qed.

End Wrappers.

Lemma napply_ncompose {P : Type} (a : radj P) (x : @nadj P) v :
  nwf x ->
  napply (Compose.compose (radj_n a) x) v
  = match napply x v with
    | inl w => napply (radj_n a) w
    | inr (u, y) => inr (u, Compose.compose (radj_n a) y)
    end.
Proof. intros Hx; rewrite (proj2 (compose_spec _ _ (radj_wf a) Hx)); reflexivity. Qed.

(** ** Substitution for a syntax *)

(** ** The morphism of an adjustment, whatever its results

    [ggapply] applies an adjustment along any kind of descent [D] (read
    for the substituted sort's witness by [dext]) into any results [Res]:
    a variable result is built by [vres], a payload result by [pres] from
    the payload's own morphism.  For one sort it is [gapply] below; for a
    sort of several, a payload result is also weakened along the other
    sorts.  What it computes is shown once, here. *)

Section General.

Context {term : nat -> Type}.
Local Abbreviation P := {K & term K}.
Local Abbreviation nadj := (@nadj P).
Local Abbreviation entry := (@entry P).
Local Abbreviation target := (@target P).

Context {IxK IxL : Type} (kin : IxK -> nat) (lout : IxL -> nat) (D : nat -> nat -> IxK -> IxL -> Type)
  (dext : forall Kx L0 K L, D Kx L0 K L -> vext Kx L0 (kin K) (lout L)) (Res : IxK -> IxL -> Type).

Definition gmorph (Kx L0 : nat) : Type := forall K L, D Kx L0 K L -> var (kin K) -> Res K L.

Context (vres : forall K L (rv : rvar), Is_true_s (wf_var (lout L) rv) -> Res K L)
  (pres : forall Kx L0 K L, D Kx L0 K L -> forall u : P, gmorph (projT1 u) (lout L) -> Res K L).

Fixpoint ggapply (rt : counts -> lbase) (x : nadj) (Kx Mx s L0 : nat) (HL : Is_true_s (Nat.eqb L0 (s + Mx)))
  (Hx : Is_true_s (aok Kx Mx (absn rt x))) {struct x} : gmorph Kx L0 :=
  fun K L d v =>
  let e := dext Kx L0 K L d in
  let rv := var_raw v in
  let look (v' : rvar) (Hv' : wf_var Kx v' = true) : Res K L :=
    match x as x0 return Is_true_s (aok Kx Mx (absn rt x0)) -> Res K L with
    | NAdj r es => fun Hx =>
        aget_with (label_key (v_label v')) es (rt r)
          (fun Be ent =>
             match ent as ent0
                   return Squash (option_map (unshift (lcounts (rt r))) (aget (label_key (v_label v')) es) = Some (unshift (lcounts Be) ent0)) -> Res K L with
             | Entry h ts len p => fun H1 =>
                 match lt_dec (v_index v') len with
                 | Specif.left Hi =>
                     knth_with (v_index v') ts Be
                       (fun Bt t =>
                          match t as t0
                                return Squash (option_map (unshift (lcounts Be)) (knth ts (v_index v')) = Some (unshift (lcounts Bt) t0)) -> Res K L with
                          | TVar y' j => fun H2 =>
                              (vres K L (rup (s + vd e) (mk_rvar y' (ldval Bt (label_key y') + j)))
                                      (W_var Kx Mx s L0 e (lcounts (rt r)) es v' Hv' Be h ts len p Bt y' j HL Hx H1 Hi H2))
                          | TBind u rho => fun H2 =>
                              pres Kx L0 K L d u (ggapply (LAdd Bt) rho (projT1 u) Mx (s + vd e) (lout L) (W_HL Mx s e HL)
                                         (W_pay Kx Mx (lcounts (rt r)) es v' Hv' Be h ts len p Bt u rho Hx H1 Hi H2))
                          end)
                       (fun H2 => match W_absurd (lcounts (rt r)) es _ (v_index v') Be h ts len p (aok_squash Kx Mx _ Hx) H1 Hi H2
                                  with end)
                 | Specif.right Hi =>
                     (vres K L (rup (s + vd e) (mk_rvar h (ldval Be (label_key h) + (v_index v' - len + p))))
                             (W_pass Kx Mx s L0 e (lcounts (rt r)) es v' Hv' Be h ts len p HL Hx H1 Hi))
                 end
             end)
          (fun H1 =>
             (vres K L (rup (s + vd e) (mk_rvar (v_label v') (ldval (rt r) (label_key (v_label v')) + v_index v')))
                     (W_none Kx Mx s L0 e (rt r) es v' Hv' HL Hx H1)))
    end Hx in
  match v_label rv as o return v_label rv = o -> Res K L with
  | None => fun Hl =>
      match lt_dec (v_index rv) (vd e) with
      | Specif.left Hb => (vres K L rv (W_inner e rv Hl Hb))
      | Specif.right Hb => look (rdown (vd e) rv) (W_down e rv (var_ok v) (rel_ge rv _ Hb))
      end
  | Some y => fun Hl => look (rdown (vd e) rv) (W_down e rv (var_ok v) (fun H => rel_some rv y Hl H _))
  end eq_refl.

Lemma vres_eq K L a b H1 H2 : a = b -> vres K L a H1 = vres K L b H2.
Proof. intros ->; reflexivity. Qed.

Lemma option_cases {X} (o : option X) : (exists x, o = Some x) \/ o = None.
Proof. destruct o; eauto. Qed.

(** An input outside the binders crossed so far. *)
Definition outer (d : nat) (rv : rvar) : Prop := v_label rv = None -> d <= v_index rv.

(** What [ggapply] computes on such an input, for any lazy base: a payload
    result is looked rup over the base the lookup reached. *)
Lemma ggapply_result rt x Kx Mx s L0 HL Hx {K L} (d : D Kx L0 K L) v :
  outer (vd (dext Kx L0 K L d)) (var_raw v) ->
  match napply (absn rt x) (rdown (vd (dext Kx L0 K L d)) (var_raw v)) with
  | inl w => forall H, ggapply rt x Kx Mx s L0 HL Hx K L d v = vres K L (rup (s + vd (dext Kx L0 K L d)) w) H
  | inr (u, ρ) => exists Bt ρ0, ρ = absn (LAdd Bt) ρ0
                  /\ forall HL' Hρ0, ggapply rt x Kx Mx s L0 HL Hx K L d v
                                     = pres Kx L0 K L d u (ggapply (LAdd Bt) ρ0 (projT1 u) Mx (s + vd (dext Kx L0 K L d)) (lout L) HL' Hρ0)
  end.
Proof.
  pose proof (aok_local _ _ _ (Is_true_s_elim Hx)) as Hl.
  intros Hout.
  assert (Hlook : forall (Hv' : wf_var Kx (rdown (vd (dext Kx L0 K L d)) (var_raw v)) = true),
    ggapply rt x Kx Mx s L0 HL Hx K L d v =
    (match x as x0 return Is_true_s (aok Kx Mx (absn rt x0)) -> Res K L with
     | NAdj r es => fun Hx =>
        aget_with (label_key (v_label (rdown (vd (dext Kx L0 K L d)) (var_raw v)))) es (rt r)
          (fun Be ent =>
             match ent as ent0
                   return Squash (option_map (unshift (lcounts (rt r))) (aget (label_key (v_label (rdown (vd (dext Kx L0 K L d)) (var_raw v)))) es) = Some (unshift (lcounts Be) ent0)) -> Res K L with
             | Entry h ts len p => fun H1 =>
                 match lt_dec (v_index (rdown (vd (dext Kx L0 K L d)) (var_raw v))) len with
                 | Specif.left Hi =>
                     knth_with (v_index (rdown (vd (dext Kx L0 K L d)) (var_raw v))) ts Be
                       (fun Bt t =>
                          match t as t0
                                return Squash (option_map (unshift (lcounts Be)) (knth ts (v_index (rdown (vd (dext Kx L0 K L d)) (var_raw v)))) = Some (unshift (lcounts Bt) t0)) -> Res K L with
                          | TVar y' j => fun H2 =>
                              (vres K L (rup (s + vd (dext Kx L0 K L d)) (mk_rvar y' (ldval Bt (label_key y') + j)))
                                      (W_var Kx Mx s L0 (dext Kx L0 K L d) (lcounts (rt r)) es _ Hv' Be h ts len p Bt y' j HL Hx H1 Hi H2))
                          | TBind u rho => fun H2 =>
                              pres Kx L0 K L d u (ggapply (LAdd Bt) rho (projT1 u) Mx (s + vd (dext Kx L0 K L d)) (lout L) (W_HL Mx s (dext Kx L0 K L d) HL)
                                         (W_pay Kx Mx (lcounts (rt r)) es _ Hv' Be h ts len p Bt u rho Hx H1 Hi H2))
                          end)
                       (fun H2 => match W_absurd (lcounts (rt r)) es _ _ Be h ts len p (aok_squash Kx Mx _ Hx) H1 Hi H2
                                  with end)
                 | Specif.right Hi =>
                     (vres K L (rup (s + vd (dext Kx L0 K L d)) (mk_rvar h (ldval Be (label_key h) + (v_index (rdown (vd (dext Kx L0 K L d)) (var_raw v)) - len + p))))
                             (W_pass Kx Mx s L0 (dext Kx L0 K L d) (lcounts (rt r)) es _ Hv' Be h ts len p HL Hx H1 Hi))
                 end
             end)
          (fun H1 =>
             (vres K L (rup (s + vd (dext Kx L0 K L d)) (mk_rvar (v_label (rdown (vd (dext Kx L0 K L d)) (var_raw v)))
                                                    (ldval (rt r) (label_key (v_label (rdown (vd (dext Kx L0 K L d)) (var_raw v)))) + v_index (rdown (vd (dext Kx L0 K L d)) (var_raw v)))))
                     (W_none Kx Mx s L0 (dext Kx L0 K L d) (rt r) es _ Hv' HL Hx H1)))
     end Hx)).
  { intros Hv'; destruct v as [[[y|] i] Hv]; cbn [var_raw v_label v_index] in *.
    - destruct x as [r es]; reflexivity.
    - unfold outer in Hout; cbn [v_label v_index] in Hout; specialize (Hout eq_refl).
      destruct x as [r es]; cbv beta iota zeta delta [ggapply var_raw v_label v_index].
      destruct (lt_dec i (vd (dext Kx L0 K L d))) as [Hb|Hb]; [lia|]; reflexivity. }
  assert (Hv' : wf_var Kx (rdown (vd (dext Kx L0 K L d)) (var_raw v)) = true)
    by (apply (W_down (dext Kx L0 K L d) (var_raw v) (var_ok v)), Hout).
  rewrite (Hlook Hv'); clear Hlook.
  set (v' := rdown (vd (dext Kx L0 K L d)) (var_raw v)) in *; clearbody v'.
  destruct x as [r es]; cbn [absn] in *.
  set (R := lcounts (rt r)) in *.
  destruct (option_cases (aget (label_key (v_label v')) es)) as [[e0 E1]|E1].
  - destruct (napply (NAdj R es) v') as [w|[u ρ]] eqn:En.
    + intros H; apply (aget_with_some _ _ _ _ _ (unshift R e0)); [|rewrite E1; reflexivity].
      intros Be [h ts len p] H1 Hy'.
      assert (Loc : option_map (unshift R) (aget (label_key (v_label v')) es) = Some (unshift (lcounts Be) (Entry h ts len p)))
        by (rewrite E1, Hy'; reflexivity).
      destruct (found_entry _ _ _ _ _ _ _ _ Hl Loc) as [Hk [G [Hlen [Ht [Hp Hnn]]]]].
      apply label_key_inj in Hk; subst h; rewrite (rvar_eta v') in En.
      destruct (lt_dec (v_index v') len) as [Hi|Hi].
      * destruct (option_cases (knth ts (v_index v'))) as [[t Et]|Et]; [|exfalso; exact (Hnn _ Hi Et)].
        apply (knth_with_some _ _ _ _ _ (unshift (lcounts Be) t)); [|rewrite Et; reflexivity].
        intros Bt t' H2 Ht'.
        pose proof (Ht _ (lcounts Bt) t' Hi ltac:(rewrite Et, Ht'; reflexivity)) as Er; rewrite En in Er.
        destruct t' as [y' j|u' [r0 es0]]; cbn in Er; [|discriminate Er].
        injection Er as Ew; subst w; cbn beta iota; apply vres_eq; rewrite ldval_spec; reflexivity.
      * rewrite (Hp (v_index v') ltac:(lia)) in En; injection En as <-; apply vres_eq; rewrite ldval_spec; reflexivity.
    + set (Pz := fun z => exists Bt ρ0, ρ = absn (LAdd Bt) ρ0
                   /\ forall HL' Hρ0, z = pres Kx L0 K L d u (ggapply (LAdd Bt) ρ0 (projT1 u) Mx (s + vd (dext Kx L0 K L d)) (lout L) HL' Hρ0)).
      apply (aget_with_prop _ _ _ _ _ (unshift R e0) Pz); [|rewrite E1; reflexivity].
      intros Be [h ts len p] H1 Hy'.
      assert (Loc : option_map (unshift R) (aget (label_key (v_label v')) es) = Some (unshift (lcounts Be) (Entry h ts len p)))
        by (rewrite E1, Hy'; reflexivity).
      destruct (found_entry _ _ _ _ _ _ _ _ Hl Loc) as [Hk [G [Hlen [Ht [Hp Hnn]]]]].
      apply label_key_inj in Hk; subst h; rewrite (rvar_eta v') in En.
      destruct (lt_dec (v_index v') len) as [Hi|Hi].
      * destruct (option_cases (knth ts (v_index v'))) as [[t Et]|Et]; [|exfalso; exact (Hnn _ Hi Et)].
        apply (knth_with_prop _ _ _ _ _ (unshift (lcounts Be) t) Pz); [|rewrite Et; reflexivity].
        intros Bt t' H2 Ht'.
        pose proof (Ht _ (lcounts Bt) t' Hi ltac:(rewrite Et, Ht'; reflexivity)) as Er; rewrite En in Er.
        destruct t' as [y' j|u' [r0 es0]]; cbn in Er; [discriminate|].
        injection Er as Eu Eρ; subst u ρ.
        exists Bt, (NAdj r0 es0); split; [reflexivity|intros HL' Hρ0; reflexivity].
      * rewrite (Hp (v_index v') ltac:(lia)) in En; discriminate.
  - assert (En : napply (NAdj R es) v' = inl (mk_rvar (v_label v') (dval R (label_key (v_label v')) + v_index v')))
      by (destruct v'; apply found_none, E1).
    rewrite (aget_with_none _ _ _ _ _ E1), En.
    intros H; apply vres_eq; rewrite ldval_spec; reflexivity.
Qed.

(** Inside the binders crossed so far, a variable stays. *)
Lemma ggapply_inner rt x Kx Mx s L0 HL Hx {K L} (d : D Kx L0 K L) v H :
  v_label (var_raw v) = None -> v_index (var_raw v) < vd (dext Kx L0 K L d) ->
  ggapply rt x Kx Mx s L0 HL Hx K L d v = vres K L (var_raw v) H.
Proof.
  destruct v as [[[y|] i] Hv]; cbn [var_raw v_label v_index]; intros Hl Hi; [discriminate|].
  destruct x as [r es]; cbv beta iota zeta delta [ggapply var_raw v_label v_index].
  destruct (lt_dec i (vd (dext Kx L0 K L d))) as [Hb|Hb]; [reflexivity|contradiction].
Qed.

(** With the root read directly. *)
Definition ggapply0 (x : nadj) (Kx Mx s L0 : nat) (HL : Is_true_s (Nat.eqb L0 (s + Mx)))
  (Hx : Is_true_s (aok Kx Mx x)) : gmorph Kx L0 :=
  ggapply LAbs x Kx Mx s L0 HL (match x as x0 return Is_true_s (aok Kx Mx x0) -> Is_true_s (aok Kx Mx (absn LAbs x0)) with
                                  | NAdj r es => fun H => H end Hx).

Lemma nnest_absn rt (x : nadj) : nnest (absn rt x) = nnest x.
Proof. destruct x; cbn [absn]; rewrite !nnest_es; reflexivity. Qed.

Lemma napply_depth_aok K M (x : nadj) v u (y : nadj) : aok K M x = true -> napply x v = inr (u, y) -> nnest y < nnest x.
Proof.
  intros Hx E; apply (nest_napply x v u y); [|exact E].
  intros k e Ek; pose proof (aok_local _ _ _ Hx) as Hl; destruct x as [r es]; destruct Hl as [_ [_ [Hent _]]]; cbn [nentries] in Ek.
  destruct (Hent k e Ek) as [Hok _]; destruct e; apply Hok.
Qed.

Lemma pay_var_wf (x : nadj) Kx Mx s L0 {K L} (e : vext Kx L0 K L) v' w :
  aok Kx Mx x = true -> L0 = s + Mx -> wf_var Kx v' = true -> napply x v' = inl w ->
  wf_var L (rup (s + vd e) w) = true.
Proof.
  intros Hx HL Hv Hw; pose proof (res_wf Kx Mx x v' Hx Hv) as H; rewrite Hw in H.
  pose proof (vext_L e) as HL'.
  apply (wf_eq L ((s + vd e) + Mx)); [lia|apply up_wf, H].
Qed.

Lemma pay_payload_ok (x : nadj) Kx Mx v' u ρ :
  aok Kx Mx x = true -> wf_var Kx v' = true -> napply x v' = inr (u, ρ) -> aok (projT1 u) Mx ρ = true.
Proof. intros Hx Hv Hw; pose proof (res_wf Kx Mx x v' Hx Hv) as H; rewrite Hw in H; exact H. Qed.

Lemma outer_down_wf {Kx L0 K L} (e : vext Kx L0 K L) (v : var K) :
  outer (vd e) (var_raw v) -> wf_var Kx (rdown (vd e) (var_raw v)) = true.
Proof. intros H; apply (W_down e (var_raw v) (var_ok v)), H. Qed.

(** A payload result depends on its morphism only through its values. *)
Context (pres_ext : forall Kx L0 K L (d : D Kx L0 K L) u (m1 m2 : gmorph (projT1 u) (lout L)),
  (forall K' L' d' v', m1 K' L' d' v' = m2 K' L' d' v') -> pres Kx L0 K L d u m1 = pres Kx L0 K L d u m2).

(** The lazy base only matters through what it denotes. *)
Lemma ggapply_abs n : forall rt x Kx Mx s L0 HL Hx, nnest x < n ->
  forall K L (d : D Kx L0 K L) v,
  ggapply rt x Kx Mx s L0 HL Hx K L d v = ggapply0 (absn rt x) Kx Mx s L0 HL Hx K L d v.
Proof.
  induction n as [|n IH]; intros rt x Kx Mx s L0 HL Hx Hn K L d v; [lia|].
  destruct (option_cases (v_label (var_raw v))) as [[y Hy]|Hv]
    ; [|destruct (lt_dec (v_index (var_raw v)) (vd (dext Kx L0 K L d))) as [Hb|Hb]].
  2: { rewrite (ggapply_inner _ _ _ _ _ _ _ _ d v (W_inner (dext Kx L0 K L d) _ Hv Hb) Hv Hb); unfold ggapply0;
         rewrite (ggapply_inner _ _ _ _ _ _ _ _ d v (W_inner (dext Kx L0 K L d) _ Hv Hb) Hv Hb); reflexivity. }
  all: assert (Hout : outer (vd (dext Kx L0 K L d)) (var_raw v)) by (unfold outer; intros H; first [congruence|lia]).
  all: destruct x as [r es]; unfold ggapply0; cbn [absn lcounts] in *.
  all: pose proof (ggapply_result rt (NAdj r es) Kx Mx s L0 HL Hx d v Hout) as A.
  all: pose proof (ggapply_result LAbs (absn rt (NAdj r es)) Kx Mx s L0 HL Hx d v Hout) as B.
  all: cbn [absn lcounts] in A, B.
  all: pose proof (Is_true_s_elim Hx) as Hx0; cbn [absn] in Hx0.
  all: pose proof (outer_down_wf (dext Kx L0 K L d) v Hout) as Hv'.
  all: destruct (napply (NAdj (lcounts (rt r)) es) (rdown (vd (dext Kx L0 K L d)) (var_raw v))) as [w|[u ρ]] eqn:En;
       [ assert (H : Is_true_s (wf_var (lout L) (rup (s + vd (dext Kx L0 K L d)) w)))
           by (apply Is_true_s_intro, (pay_var_wf _ Kx Mx s L0 (dext Kx L0 K L d) (rdown (vd (dext Kx L0 K L d)) (var_raw v)) w Hx0); [apply Nat.eqb_eq, Is_true_s_elim, HL|exact Hv'|exact En]);
         rewrite (A H), (B H); reflexivity
       | ].
  all: destruct A as [Bt [ρ0 [E0 A]]], B as [Bt' [ρ1 [E1 B]]].
  all: assert (Hρ : aok (projT1 u) Mx ρ = true) by apply (pay_payload_ok _ Kx Mx (rdown (vd (dext Kx L0 K L d)) (var_raw v)) u ρ Hx0 Hv' En).
  all: assert (Hd : nnest ρ < nnest (NAdj (lcounts (rt r)) es)) by apply (napply_depth_aok _ _ _ (rdown (vd (dext Kx L0 K L d)) (var_raw v)) _ _ Hx0 En).
  all: assert (HL' : Is_true_s (Nat.eqb (lout L) ((s + vd (dext Kx L0 K L d)) + Mx))) by apply (W_HL Mx s (dext Kx L0 K L d) HL).
  all: assert (H0 : Is_true_s (aok (projT1 u) Mx (absn (LAdd Bt) ρ0))) by (rewrite <- E0; apply Is_true_s_intro, Hρ).
  all: assert (H1 : Is_true_s (aok (projT1 u) Mx (absn (LAdd Bt') ρ1))) by (rewrite <- E1; apply Is_true_s_intro, Hρ).
  all: rewrite (A HL' H0), (B HL' H1); apply pres_ext; intros K' L' e' v'.
  all: rewrite (IH (LAdd Bt) ρ0), (IH (LAdd Bt') ρ1);
         [revert H0 H1; rewrite <- E0, <- E1; reflexivity
         |rewrite E1, nnest_absn, nnest_es in Hd; rewrite nnest_es in Hn; lia
         |rewrite E0, nnest_absn, nnest_es in Hd; rewrite nnest_es in Hn; lia].
Qed.

(** What [ggapply0] computes on an input outside the binders crossed. *)
Lemma ggapply0_result x Kx Mx s L0 HL Hx {K L} (d : D Kx L0 K L) v :
  outer (vd (dext Kx L0 K L d)) (var_raw v) ->
  match napply x (rdown (vd (dext Kx L0 K L d)) (var_raw v)) with
  | inl w => forall H, ggapply0 x Kx Mx s L0 HL Hx K L d v = vres K L (rup (s + vd (dext Kx L0 K L d)) w) H
  | inr (u, ρ) => forall HL' Hρ, ggapply0 x Kx Mx s L0 HL Hx K L d v
                                 = pres Kx L0 K L d u (ggapply0 ρ (projT1 u) Mx (s + vd (dext Kx L0 K L d)) (lout L) HL' Hρ)
  end.
Proof.
  intros Hv; destruct x as [r es]; pose proof (ggapply_result LAbs (NAdj r es) Kx Mx s L0 HL Hx d v Hv) as A.
  unfold ggapply0; cbn [absn lcounts] in A |- *.
  destruct (napply (NAdj r es) _) as [w|[u ρ]]; [exact A|].
  destruct A as [Bt [ρ0 [-> A]]]; intros HL' Hρ; rewrite (A HL' Hρ).
  apply pres_ext; intros K' L' e' v'.
  rewrite (ggapply_abs (S (nnest ρ0)) (LAdd Bt) ρ0) by lia; reflexivity.
Qed.

Lemma ggapply0_inner x Kx Mx s L0 HL Hx {K L} (d : D Kx L0 K L) v H :
  v_label (var_raw v) = None -> v_index (var_raw v) < vd (dext Kx L0 K L d) ->
  ggapply0 x Kx Mx s L0 HL Hx K L d v = vres K L (var_raw v) H.
Proof. unfold ggapply0; apply ggapply_inner. Qed.

Lemma ggapply0_var x Kx Mx s L0 HL Hx {K L} (d : D Kx L0 K L) v w H :
  outer (vd (dext Kx L0 K L d)) (var_raw v) -> napply x (rdown (vd (dext Kx L0 K L d)) (var_raw v)) = inl w ->
  ggapply0 x Kx Mx s L0 HL Hx K L d v = vres K L (rup (s + vd (dext Kx L0 K L d)) w) H.
Proof. intros Hv E; pose proof (ggapply0_result x Kx Mx s L0 HL Hx d v Hv) as R; rewrite E in R; apply R. Qed.

Lemma ggapply0_pay x Kx Mx s L0 HL Hx {K L} (d : D Kx L0 K L) v u ρ HL' Hρ :
  outer (vd (dext Kx L0 K L d)) (var_raw v) -> napply x (rdown (vd (dext Kx L0 K L d)) (var_raw v)) = inr (u, ρ) ->
  ggapply0 x Kx Mx s L0 HL Hx K L d v
  = pres Kx L0 K L d u (ggapply0 ρ (projT1 u) Mx (s + vd (dext Kx L0 K L d)) (lout L) HL' Hρ).
Proof. intros Hv E; pose proof (ggapply0_result x Kx Mx s L0 HL Hx d v Hv) as R; rewrite E in R; apply R. Qed.


Lemma ggapply0_s_eq x Kx Mx L0 s s' (E : s = s') HL HL' Hx :
  ggapply0 x Kx Mx s L0 HL Hx = ggapply0 x Kx Mx s' L0 HL' Hx.
Proof. subst; reflexivity. Qed.

(** ** Raw facts *)

Lemma napply_rlift (a : radj P) h v :
  napply (radj_n (rlift h a)) v
  = if rvar_eqb v (mk_rvar h 0) then inl v
    else match napply (radj_n a) (unshift_rvar (mk_rvar h 0) v) with
         | inl w => inl (shift_rvar (mk_rvar h 0) w)
         | inr (u, x) => inr (u, Point.weaken h x)
         end.
Proof.
  rewrite <- lower_rapply, rapply_lift.
  destruct (rvar_eqb v (mk_rvar h 0)); [reflexivity|].
  rewrite <- lower_rapply; destruct (rapply a _) as [w|[u ρ]]; reflexivity.
Qed.

Lemma napply_rcompose (a b : radj P) v :
  napply (radj_n (rcompose a b)) v
  = match napply (radj_n b) v with
    | inl w => napply (radj_n a) w
    | inr (u, x) => inr (u, Compose.compose (radj_n a) x)
    end.
Proof. cbn [radj_n rcompose]; rewrite (proj2 (compose_spec _ _ (radj_wf a) (radj_wf b))); reflexivity. Qed.

Lemma napply_nweaken h (x : nadj) v :
  nwf x -> napply (Point.weaken h x) v
  = match napply x v with
    | inl w => inl (shift_rvar (mk_rvar h 0) w)
    | inr (u, y) => inr (u, Point.weaken h y)
    end.
Proof.
  intros Hx; rewrite napply_weaken by apply (nwf_local _ Hx).
  destruct (napply x v) as [w|[u [r es]]]; cbn [rweaken]; [rewrite rweaken_var|]; reflexivity.
Qed.

Lemma up_shift d w : rup d (shift_rvar (mk_rvar None 0) w) = rup (S d) w.
Proof.
  destruct w as [[y|] i]; unfold rup, shift_rvar; cbn; [reflexivity|].
  f_equal; lia.
Qed.

Lemma up_up d1 d2 w : rup d1 (rup d2 w) = rup (d1 + d2) w.
Proof. destruct w as [[y|] i]; unfold rup; cbn; [reflexivity|f_equal; lia]. Qed.

Lemma down_up d w : rdown d (rup d w) = w.
Proof. destruct w as [[y|] i]; unfold rup, rdown; cbn; [reflexivity|f_equal; lia]. Qed.

Lemma up_down d rv : outer d rv -> rup d (rdown d rv) = rv.
Proof.
  destruct rv as [[y|] i]; unfold rup, rdown, outer; cbn; [reflexivity|].
  intros H; specialize (H eq_refl); f_equal; lia.
Qed.


(** ** At the top: the morphism of a scoped adjustment *)

Lemma top_HL {M} : Is_true_s (Nat.eqb M (0 + M)).
Proof. exact (Is_true_s_intro (Nat.eqb_refl M)). Qed.

Lemma top_aok {N M} (a : adj term N M) : Is_true_s (aok N M (radj_n (adj_raw a))).
Proof. apply Is_true_s_intro; rewrite aok_scoped; apply adj_scoped. Qed.

Lemma top_var_wf {N M K L} (a : adj term N M) (e : vext N M K L) v' w :
  wf_var N v' = true -> napply (radj_n (adj_raw a)) v' = inl w -> wf_var L (rup (vd e) w) = true.
Proof.
  intros Hv Hw; apply (pay_var_wf (radj_n (adj_raw a)) N M 0 M e v' w); [apply Is_true_s_elim, top_aok|reflexivity|exact Hv|exact Hw].
Qed.

Lemma top_payload_ok {N M} (a : adj term N M) v' u ρ :
  wf_var N v' = true -> napply (radj_n (adj_raw a)) v' = inr (u, ρ) -> aok (projT1 u) M ρ = true.
Proof. intros Hv Hw; apply (pay_payload_ok (radj_n (adj_raw a)) N M v'); [apply Is_true_s_elim, top_aok|exact Hv|exact Hw]. Qed.

Definition gtop {N M} (a : adj term N M) : gmorph N M := ggapply0 (radj_n (adj_raw a)) N M 0 M top_HL (top_aok a).

Lemma gtop_inner {N M K L} (a : adj term N M) (dx : D N M K L) v H :
  v_label (var_raw v) = None -> v_index (var_raw v) < vd (dext _ _ _ _ dx) -> gtop a K L dx v = vres K L (var_raw v) H.
Proof. apply ggapply0_inner. Qed.

Lemma gtop_var {N M K L} (a : adj term N M) (dx : D N M K L) v w H :
  outer (vd (dext _ _ _ _ dx)) (var_raw v) -> napply (radj_n (adj_raw a)) (rdown (vd (dext _ _ _ _ dx)) (var_raw v)) = inl w ->
  gtop a K L dx v = vres K L (rup (vd (dext _ _ _ _ dx)) w) H.
Proof. apply ggapply0_var. Qed.

Lemma gtop_pay {N M K L} (a : adj term N M) (dx : D N M K L) v u ρ HL' Hρ :
  outer (vd (dext _ _ _ _ dx)) (var_raw v) -> napply (radj_n (adj_raw a)) (rdown (vd (dext _ _ _ _ dx)) (var_raw v)) = inr (u, ρ) ->
  gtop a K L dx v = pres _ _ K L dx u (ggapply0 ρ (projT1 u) M (vd (dext _ _ _ _ dx)) (lout L) HL' Hρ).
Proof. apply ggapply0_pay. Qed.

(** The identity gives back the variable. *)
Lemma gtop_identity {N K L} (dx : D N N K L) v H : gtop identity K L dx v = vres K L (var_raw v) H.
Proof.
  set (e := dext _ _ _ _ dx).
  destruct (option_cases (v_label (var_raw v))) as [[y El]|El];
    [|destruct (lt_dec (v_index (var_raw v)) (vd e)) as [Hi|Hi]].
  2: { exact (gtop_inner identity dx v H El Hi). }
  all: assert (Hr : outer (vd e) (var_raw v)) by (unfold outer; intros; first [lia|congruence]).
  all: assert (Hn : napply (radj_n (adj_raw (@identity term N))) (rdown (vd e) (var_raw v))
                    = inl (rdown (vd e) (var_raw v))) by apply napply_identity.
  all: assert (H' : Is_true_s (wf_var (lout L) (rup (vd e) (rdown (vd e) (var_raw v)))))
         by (rewrite (up_down _ _ Hr); exact H).
  all: rewrite (gtop_var identity dx v _ H' Hr Hn).
  all: apply vres_eq, up_down, Hr.
Qed.

(** Along two steps of the same depth and payload results: the same. *)
Lemma gtop_eqd {N M K L} (a : adj term N M) (d1 d2 : D N M K L)
    (Hd : vd (dext _ _ _ _ d1) = vd (dext _ _ _ _ d2)) (Hp : forall u m, pres _ _ K L d1 u m = pres _ _ K L d2 u m) v :
  gtop a K L d1 v = gtop a K L d2 v.
Proof.
  destruct (option_cases (v_label (var_raw v))) as [[y El]|El];
    [|destruct (lt_dec (v_index (var_raw v)) (vd (dext _ _ _ _ d1))) as [Hi|Hi]].
  2: { pose proof (W_inner (dext _ _ _ _ d1) _ El Hi) as H.
       rewrite (gtop_inner a d1 v H El Hi), (gtop_inner a d2 v H El) by (rewrite <- Hd; exact Hi); reflexivity. }
  all: assert (Hr1 : outer (vd (dext _ _ _ _ d1)) (var_raw v)) by (unfold outer; intros; first [lia|congruence]).
  all: assert (Hr2 : outer (vd (dext _ _ _ _ d2)) (var_raw v)) by (rewrite <- Hd; exact Hr1).
  all: pose proof (outer_down_wf (dext _ _ _ _ d1) v Hr1) as Hv'.
  all: assert (Ed : rdown (vd (dext _ _ _ _ d2)) (var_raw v) = rdown (vd (dext _ _ _ _ d1)) (var_raw v)) by (rewrite Hd; reflexivity).
  all: destruct (napply (radj_n (adj_raw a)) (rdown (vd (dext _ _ _ _ d1)) (var_raw v))) as [w|[u ρ]] eqn:E.
  1,3: assert (H1 : Is_true_s (wf_var (lout L) (rup (vd (dext _ _ _ _ d1)) w)))
         by (apply Is_true_s_intro, (top_var_wf a (dext _ _ _ _ d1) _ w Hv' E));
       assert (H2 : Is_true_s (wf_var (lout L) (rup (vd (dext _ _ _ _ d2)) w))) by (rewrite <- Hd; exact H1);
       rewrite (gtop_var a d1 v w H1 Hr1 E), (gtop_var a d2 v w H2 Hr2) by (rewrite Ed; exact E);
       apply vres_eq; rewrite Hd; reflexivity.
  all: pose proof (top_payload_ok a _ u ρ Hv' E) as Hρ.
  all: rewrite (gtop_pay a d1 v u ρ (W_tHL (dext _ _ _ _ d1)) (Is_true_s_intro Hρ) Hr1 E).
  all: rewrite (gtop_pay a d2 v u ρ (W_tHL (dext _ _ _ _ d2)) (Is_true_s_intro Hρ) Hr2) by (rewrite Ed; exact E).
  all: rewrite Hp; apply pres_ext; intros K' L' d' v'.
  all: rewrite (ggapply0_s_eq ρ _ M (lout L) _ _ Hd (W_tHL (dext _ _ _ _ d1)) (W_tHL (dext _ _ _ _ d2))); reflexivity.
Qed.

(** Any adjustment whose raw form is the identity gives back the variable. *)
Lemma gtop_ridentity {N M K L} (a : adj term N M) (E : adj_raw a = ridentity) (dx : D N M K L) v H :
  gtop a K L dx v = vres K L (var_raw v) H.
Proof.
  set (e := dext _ _ _ _ dx).
  destruct (option_cases (v_label (var_raw v))) as [[y El]|El];
    [|destruct (lt_dec (v_index (var_raw v)) (vd e)) as [Hi|Hi]].
  2: { exact (gtop_inner a dx v H El Hi). }
  all: assert (Hr : outer (vd e) (var_raw v)) by (unfold outer; intros; first [lia|congruence]).
  all: assert (Hn : napply (radj_n (adj_raw a)) (rdown (vd e) (var_raw v)) = inl (rdown (vd e) (var_raw v)))
         by (rewrite E; apply napply_identity).
  all: assert (H' : Is_true_s (wf_var (lout L) (rup (vd e) (rdown (vd e) (var_raw v)))))
         by (rewrite (up_down _ _ Hr); exact H).
  all: rewrite (gtop_var a dx v _ H' Hr Hn).
  all: apply vres_eq, up_down, Hr.
Qed.

(** ** Under one more binder of the sort *)

Ltac sq := apply Is_true_s_intro.

Lemma ggapply0_weaken n :
  forall ρ, nnest ρ < n -> forall Kx Mx d L HL HL' Hx Hx' K L' (dx : D Kx L K L') v,
  ggapply0 ρ Kx Mx (S d) L HL Hx K L' dx v = ggapply0 (Point.weaken None ρ) Kx (S Mx) d L HL' Hx' K L' dx v.
Proof.
  induction n as [|n IH]; intros ρ Hd Kx Mx d L HL HL' Hx Hx' K L' dx v; [lia|].
  pose proof (Is_true_s_elim Hx) as Hx0; pose proof (Is_true_s_elim Hx') as Hx0'.
  assert (Hn : nwf ρ) by apply (aok_wf _ _ ρ Hx0).
  destruct (option_cases (v_label (var_raw v))) as [[y Hy]|Hl]
    ; [|destruct (lt_dec (v_index (var_raw v)) (vd (dext _ _ _ _ dx))) as [Hb|Hb]].
  2: { pose proof (W_inner (dext _ _ _ _ dx) (var_raw v) Hl Hb) as H.
       rewrite (ggapply0_inner _ _ _ _ _ _ _ dx v H Hl Hb), (ggapply0_inner _ _ _ _ _ _ _ dx v H Hl Hb); reflexivity. }
  all: assert (Hout : outer (vd (dext _ _ _ _ dx)) (var_raw v)) by (unfold outer; intros H; first [congruence|lia]).
  all: pose proof (outer_down_wf (dext _ _ _ _ dx) v Hout) as Hv'.
  all: pose proof (napply_nweaken None ρ (rdown (vd (dext _ _ _ _ dx)) (var_raw v)) Hn) as Hs.
  all: destruct (napply ρ (rdown (vd (dext _ _ _ _ dx)) (var_raw v))) as [w|[u ρ2]] eqn:E;
    [ assert (H1 : Is_true_s (wf_var (lout L') (rup (S d + vd (dext _ _ _ _ dx)) w)))
        by (sq; apply (pay_var_wf ρ Kx Mx (S d) L (dext _ _ _ _ dx) (rdown (vd (dext _ _ _ _ dx)) (var_raw v)) w Hx0); [apply Nat.eqb_eq, Is_true_s_elim, HL|exact Hv'|exact E]);
      assert (H2 : Is_true_s (wf_var (lout L') (rup (d + vd (dext _ _ _ _ dx)) (shift_rvar (mk_rvar None 0) w))))
        by (rewrite up_shift; exact H1);
      rewrite (ggapply0_var _ _ _ _ _ _ _ dx v w H1 Hout E), (ggapply0_var _ _ _ _ _ _ _ dx v (shift_rvar (mk_rvar None 0) w) H2 Hout Hs);
      apply vres_eq; rewrite up_shift; reflexivity
    | ].
  all: pose proof (napply_depth_aok _ _ _ (rdown (vd (dext _ _ _ _ dx)) (var_raw v)) _ _ Hx0 E) as Hdep.
  all: assert (Hρ2 : Is_true_s (aok (projT1 u) Mx ρ2)) by (sq; apply (pay_payload_ok ρ Kx Mx (rdown (vd (dext _ _ _ _ dx)) (var_raw v)) u ρ2 Hx0 Hv' E)).
  all: assert (Hρ2' : Is_true_s (aok (projT1 u) (S Mx) (Point.weaken None ρ2)))
         by (sq; apply (pay_payload_ok (Point.weaken None ρ) Kx (S Mx) (rdown (vd (dext _ _ _ _ dx)) (var_raw v)) u _ Hx0' Hv' Hs)).
  all: assert (HL1 : Is_true_s (Nat.eqb (lout L') ((S d + vd (dext _ _ _ _ dx)) + Mx))) by (apply (W_HL Mx (S d) (dext _ _ _ _ dx) HL)).
  all: assert (HL2 : Is_true_s (Nat.eqb (lout L') ((d + vd (dext _ _ _ _ dx)) + S Mx))) by (apply (W_HL (S Mx) d (dext _ _ _ _ dx) HL')).
  all: rewrite (ggapply0_pay _ _ _ _ _ _ _ dx v u ρ2 HL1 Hρ2 Hout E).
  all: rewrite (ggapply0_pay _ _ _ _ _ _ _ dx v u (Point.weaken None ρ2) HL2 Hρ2' Hout Hs).
  all: apply pres_ext; intros K2 L2 e2 v2.
  all: assert (HL3 : Is_true_s (Nat.eqb (lout L') (S (d + vd (dext _ _ _ _ dx)) + Mx))) by (sq; apply Nat.eqb_eq; apply Is_true_s_elim, Nat.eqb_eq in HL1; lia).
  all: rewrite (ggapply0_s_eq ρ2 _ Mx (lout L') (S d + vd (dext _ _ _ _ dx)) (S (d + vd (dext _ _ _ _ dx))) eq_refl HL1 HL3).
  all: apply IH; lia.
Qed.

(** Under one more binder of the sort: [lift]. *)
Lemma gtop_lift2 {N M K L} (a : adj term N M) (d1 : D N M K L) (d2 : D (S N) (S M) K L)
    (Hd0 : vd (dext _ _ _ _ d1) = S (vd (dext _ _ _ _ d2))) (Hp : forall u m, pres _ _ K L d1 u m = pres _ _ K L d2 u m) v :
  gtop a K L d1 v = gtop (lift a) K L d2 v.
Proof.
  set (d := vd (dext _ _ _ _ d2)).
  assert (Hd : vd (dext _ _ _ _ d1) = S d) by exact Hd0.
  destruct (option_cases (v_label (var_raw v))) as [[y El]|El];
    [|destruct (lt_dec (v_index (var_raw v)) (S d)) as [Hi|Hi]].
  2: { pose proof (W_inner (dext _ _ _ _ d1) (var_raw v) El ltac:(lia)) as H.
       rewrite (gtop_inner a d1 v H El) by lia.
       destruct (lt_dec (v_index (var_raw v)) d) as [Hi'|Hi'].
       - rewrite (gtop_inner (lift a) d2 v H El Hi'); reflexivity.
       - assert (Hii : v_index (var_raw v) = d) by lia.
         assert (Hn : napply (radj_n (adj_raw (lift a))) (rdown d (var_raw v)) = inl (mk_rvar None 0)).
         { rewrite adj_raw_lift, napply_rlift.
           destruct (var_raw v) as [h j]; cbn in El, Hii |- *; subst h j.
           unfold rdown; cbn [v_label v_index]; rewrite Nat.sub_diag; reflexivity. }
         assert (H' : Is_true_s (wf_var (lout L) (rup d (mk_rvar None 0)))).
         { replace (rup d (mk_rvar None 0)) with (var_raw v); [exact H|].
           destruct (var_raw v) as [h j]; cbn in El, Hii; subst h j; unfold rup; cbn; f_equal; lia. }
         rewrite (gtop_var (lift a) d2 v (mk_rvar None 0) H' (fun _ => ltac:(lia)) Hn).
         apply vres_eq.
         destruct (var_raw v) as [h j]; cbn in El, Hii; subst h j; unfold rup; cbn; f_equal; lia. }
  all: assert (Hr1 : outer (vd (dext _ _ _ _ d1)) (var_raw v)) by (unfold outer; intros; rewrite Hd; first [lia|congruence]).
  all: assert (Hr2 : outer (vd (dext _ _ _ _ d2)) (var_raw v)) by (unfold outer, d in *; intros; first [lia|congruence]).
  all: assert (Hdn : napply (radj_n (adj_raw (lift a))) (rdown (vd (dext _ _ _ _ d2)) (var_raw v))
                  = match napply (radj_n (adj_raw a)) (rdown (vd (dext _ _ _ _ d1)) (var_raw v)) with
                    | inl w => inl (shift_rvar (mk_rvar None 0) w)
                    | inr (u, x) => inr (u, Point.weaken None x)
                    end).
  all: try (rewrite adj_raw_lift, napply_rlift, Hd; fold d;
            destruct (var_raw v) as [h j]; cbn in El |- *; subst h;
            first [reflexivity|
              (unfold rdown; cbn [v_label v_index];
               replace (rvar_eqb (mk_rvar None (j - d)) (mk_rvar None 0)) with false
                 by (symmetry; apply Bool.not_true_iff_false; intros Heq;
                     apply (proj2 (reflect_iff _ _ (rvar_eqb_spec _ _))) in Heq; injection Heq; cbn in Hi; lia);
               unfold unshift_rvar; cbn;
               replace (j - d) with (S (j - S d)) by (cbn in Hi; lia);
               cbn; rewrite Nat.sub_0_r; reflexivity)]).
  all: destruct (napply (radj_n (adj_raw a)) (rdown (vd (dext _ _ _ _ d1)) (var_raw v))) as [w|[u ρ]] eqn:E.
  all: try (assert (H1 : Is_true_s (wf_var (lout L) (rup (vd (dext _ _ _ _ d1)) w)))
              by (apply Is_true_s_intro, (top_var_wf a (dext _ _ _ _ d1) (rdown (vd (dext _ _ _ _ d1)) (var_raw v)) w);
                  [apply (outer_down_wf (dext _ _ _ _ d1) v Hr1)|exact E]);
            assert (H2 : Is_true_s (wf_var (lout L) (rup (vd (dext _ _ _ _ d2)) (shift_rvar (mk_rvar None 0) w))))
              by (rewrite up_shift; fold d; rewrite <- Hd; exact H1);
            rewrite (gtop_var a d1 v w H1 Hr1 E), (gtop_var (lift a) d2 v _ H2 Hr2 Hdn);
            apply vres_eq; rewrite up_shift, Hd; reflexivity).
  all: pose proof (top_payload_ok a _ u ρ (outer_down_wf (dext _ _ _ _ d1) v Hr1) E) as Hρ.
  all: assert (Hρ' : aok (projT1 u) (S M) (Point.weaken None ρ) = true)
         by (apply (top_payload_ok (lift a) (rdown (vd (dext _ _ _ _ d2)) (var_raw v)) u);
             [apply (outer_down_wf (dext _ _ _ _ d2) v Hr2)|exact Hdn]).
  all: rewrite (gtop_pay a d1 v u ρ (W_tHL (dext _ _ _ _ d1)) (Is_true_s_intro Hρ) Hr1 E).
  all: rewrite (gtop_pay (lift a) d2 v u (Point.weaken None ρ) (W_tHL (dext _ _ _ _ d2)) (Is_true_s_intro Hρ') Hr2 Hdn).
  all: rewrite Hp; apply pres_ext; intros K2 L2 e2 v2.
  all: assert (HL'' : Is_true_s (Nat.eqb (lout L) (S d + M)))
         by (apply Is_true_s_intro, Nat.eqb_eq; pose proof (vext_L (dext _ _ _ _ d2)); unfold d; lia).
  all: rewrite (ggapply0_s_eq ρ _ M (lout L) _ (S d) Hd (W_tHL (dext _ _ _ _ d1)) HL'').
  all: apply (ggapply0_weaken (S (nnest ρ))); lia.
Qed.


End General.

Lemma outer_up d w : outer d (rup d w).
Proof. destruct w as [[y|] i]; unfold outer, rup; cbn; [discriminate|intros _; lia]. Qed.

Lemma down0 rv : rdown 0 rv = rv.
Proof. destruct rv as [[y|] i]; unfold rdown; cbn; [reflexivity|rewrite Nat.sub_0_r; reflexivity]. Qed.

Lemma up0 rv : rup 0 rv = rv.
Proof. destruct rv as [[y|] i]; reflexivity. Qed.

