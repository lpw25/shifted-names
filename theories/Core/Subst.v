(** * Substitution of a sort

    Given a sort's Kleisli function over descents ([Sorts]), [apply Bo a]
    is the morphism of an adjustment [a], its payloads terms at the other
    sorts' scopes [Bo]; substitution is the Kleisli function along it at
    the root.  Payload terms have scopes of their own: a result [(u, ρ)]
    is a term [u] of scope [K] with an adjustment [ρ] from [K], and becomes
    [u] substituted by [ρ], used under the binders crossed so far (and
    weakened along the other sorts' binders crossed, by those sorts'
    Kleisli functions).  One function, [ggapply], does both: it applies a raw
    adjustment from [Kx] to [Mx] under [s] outer binders, and its payloads
    recursively; it is characterised once, over any kind of descent.

    The laws are proved directly over descents, through natural
    morphisms: one whose result along a descent is the result along the
    sort's own binders, weakened along the others ([wkm h]).  [apply] is
    one ([gapply0_natural]); for them a substitution along a descent of a
    weakened term is the weakening of one at the root ([kl_wk]).
    Together: [names]' law ([subst_law]), and a family's ([fam_law]). *)

From Stdlib Require Import PArith Arith List Lia Bool StrictProp.
From ShiftedNames.Core Require Import Trie Label Var Counts Based Skew ATrie Repr Point Deep Compose
  Lookup Adjustment Laws Scoped Indexed Syntax Sorts Normalise Conv Names Pair.
Import ListNotations.

(** ** Arithmetic on variables *)

(** Moving a variable out from under [k] bound binders, and back in. *)
Definition down (k : nat) (w : rvar) : rvar :=
  match v_label w with None => mk_rvar None (v_index w - k) | Some _ => w end.

Definition up (k : nat) (w : rvar) : rvar :=
  match v_label w with None => mk_rvar None (k + v_index w) | Some _ => w end.

(** ** Facts about locations and scoping *)

Section Facts.

Context {T : Type} {TS : TermScope T}.

Local Notation nadj := (@nadj T).
Local Notation entry := (@entry T).
Local Notation target := (@target T).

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

(** Where a lookup ends up: an entry found over base [Be]. *)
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

Lemma up_wf M d w : wf_var M w = true -> wf_var (d + M) (up d w) = true.
Proof.
  destruct w as [[x|] i]; cbn; [reflexivity|].
  intros H; apply Nat.ltb_lt in H; apply Nat.ltb_lt; lia.
Qed.

Lemma inner_wf {N M K L} (e : ext N M K L) rv :
  v_label rv = None -> v_index rv < ext_depth e -> wf_var L rv = true.
Proof.
  intros Hl Hi; destruct rv as [h i]; cbn [v_label v_index] in Hl, Hi; subst h.
  unfold wf_var; cbn [v_label v_index]; apply Nat.ltb_lt.
  pose proof (ext_depth_L e); lia.
Qed.

Lemma down_wf {N M K L} (e : ext N M K L) rv :
  wf_var K rv = true -> (v_label rv = None -> ext_depth e <= v_index rv) ->
  wf_var N (down (ext_depth e) rv) = true.
Proof.
  pose proof (ext_depth_K e); destruct rv as [[x|] i]; cbn; [reflexivity|].
  intros H1 H2; specialize (H2 eq_refl); apply Nat.ltb_lt in H1; apply Nat.ltb_lt; lia.
Qed.

End Facts.

(** ** Strict wrappers used inside [gapply]

    From where a lookup found something, and the invariants, the scoping of
    the result. *)

Section Wrappers.

Context {T : Type} {TS : TermScope T}.

Local Notation nadj := (@nadj T).
Local Notation entry := (@entry T).
Local Notation target := (@target T).

Lemma rel_some (rv : rvar) y : v_label rv = Some y -> v_label rv = None -> forall d, d <= v_index rv.
Proof. congruence. Qed.

Lemma rel_ge (rv : rvar) d : ~ v_index rv < d -> v_label rv = None -> d <= v_index rv.
Proof. intros H _; lia. Qed.

Lemma W_inner {N M K L} (e : ext N M K L) (rv : rvar) (Hl : v_label rv = None)
  (Hb : v_index rv < ext_depth e) : Is_true_s (wf_var L rv).
Proof. apply Is_true_s_intro, (inner_wf e); [exact Hl|exact Hb]. Qed.

Lemma W_down {N M K L} (e : ext N M K L) (rv : rvar) (Hv : Is_true_s (wf_var K rv))
  (Hrel : v_label rv = None -> ext_depth e <= v_index rv) :
  wf_var N (down (ext_depth e) rv) = true.
Proof. apply down_wf; [apply Is_true_s_elim, Hv|exact Hrel]. Qed.

Lemma W_tHL {N M K L} (e : ext N M K L) : Is_true_s (Nat.eqb L (ext_depth e + M)).
Proof. apply Is_true_s_intro, Nat.eqb_eq, ext_depth_L. Qed.

Lemma W_HL {Kx L0 K L} Mx s (e : ext Kx L0 K L) (HL : Is_true_s (Nat.eqb L0 (s + Mx))) :
  Is_true_s (Nat.eqb L ((s + ext_depth e) + Mx)).
Proof.
  apply Is_true_s_intro; apply Is_true_s_elim, Nat.eqb_eq in HL; apply Nat.eqb_eq.
  pose proof (ext_depth_L e); lia.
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
Lemma W_var Kx Mx s L0 {K L} (e : ext Kx L0 K L) R (es : atrie entry) v' (Hv' : wf_var Kx v' = true)
  Be h ts len p Bt y' j
  (HL : Is_true_s (Nat.eqb L0 (s + Mx))) (Hx : Is_true_s (aok Kx Mx (NAdj R es)))
  (H1 : Squash (option_map (unshift R) (aget (label_key (v_label v')) es) = Some (unshift (lcounts Be) (Entry h ts len p))))
  (Hi : v_index v' < len)
  (H2 : Squash (option_map (unshift (lcounts Be)) (knth ts (v_index v')) = Some (unshift (lcounts Bt) (TVar y' j)))) :
  Is_true_s (wf_var L (up (s + ext_depth e) (mk_rvar y' (ldval Bt (label_key y') + j)))).
Proof.
  rewrite ldval_spec;
  destruct H1 as [H1], H2 as [H2]; apply Is_true_s_elim in Hx, HL; apply Nat.eqb_eq in HL.
  apply Is_true_s_intro; pose proof (aok_local _ _ _ Hx) as Hl.
  pose proof (found_at _ _ _ _ _ _ _ _ Hl H1) as Eh.
  destruct (found_entry _ _ _ _ _ _ _ _ Hl H1) as [_ [_ [_ [Ht _]]]].
  pose proof (res_wf Kx Mx _ v' Hx Hv') as Hr; rewrite (rvar_eta v'), <- Eh, (Ht _ (lcounts Bt) _ Hi H2) in Hr; cbn in Hr.
  pose proof (ext_depth_L e); apply (wf_eq L ((s + ext_depth e) + Mx)); [lia|apply up_wf, Hr].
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
Lemma W_pass Kx Mx s L0 {K L} (e : ext Kx L0 K L) R (es : atrie entry) v' (Hv' : wf_var Kx v' = true) Be h ts len p
  (HL : Is_true_s (Nat.eqb L0 (s + Mx))) (Hx : Is_true_s (aok Kx Mx (NAdj R es)))
  (H1 : Squash (option_map (unshift R) (aget (label_key (v_label v')) es) = Some (unshift (lcounts Be) (Entry h ts len p))))
  (Hi : ~ v_index v' < len) :
  Is_true_s (wf_var L (up (s + ext_depth e) (mk_rvar h (ldval Be (label_key h) + (v_index v' - len + p))))).
Proof.
  rewrite ldval_spec;
  destruct H1 as [H1]; apply Is_true_s_elim in Hx, HL; apply Nat.eqb_eq in HL.
  apply Is_true_s_intro; pose proof (aok_local _ _ _ Hx) as Hl.
  pose proof (found_at _ _ _ _ _ _ _ _ Hl H1) as Eh.
  destruct (found_entry _ _ _ _ _ _ _ _ Hl H1) as [_ [_ [_ [_ [Hp _]]]]].
  pose proof (res_wf Kx Mx _ v' Hx Hv') as Hr; rewrite (rvar_eta v'), <- Eh, (Hp (v_index v') ltac:(lia)) in Hr; cbn in Hr.
  pose proof (ext_depth_L e); apply (wf_eq L ((s + ext_depth e) + Mx)); [lia|apply up_wf, Hr].
Qed.

(** No entry. *)
Lemma W_none Kx Mx s L0 {K L} (e : ext Kx L0 K L) R (es : atrie entry) v' (Hv' : wf_var Kx v' = true)
  (HL : Is_true_s (Nat.eqb L0 (s + Mx))) (Hx : Is_true_s (aok Kx Mx (NAdj (lcounts R) es)))
  (H1 : Squash (aget (label_key (v_label v')) es = None)) :
  Is_true_s (wf_var L (up (s + ext_depth e) (mk_rvar (v_label v') (ldval R (label_key (v_label v')) + v_index v')))).
Proof.
  rewrite ldval_spec; destruct H1 as [H1]; apply Is_true_s_elim in Hx, HL; apply Nat.eqb_eq in HL; apply Is_true_s_intro.
  pose proof (res_wf Kx Mx _ v' Hx Hv') as Hr.
  rewrite (rvar_eta v'), found_none in Hr by exact H1; cbn in Hr.
  pose proof (ext_depth_L e); apply (wf_eq L ((s + ext_depth e) + Mx)); [lia|apply up_wf, Hr].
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
Local Notation P := {K & term K}.
Local Notation nadj := (@nadj P).
Local Notation entry := (@entry P).
Local Notation target := (@target P).

Context {IxK IxL : Type} (kin : IxK -> nat) (lout : IxL -> nat) (D : nat -> nat -> IxK -> IxL -> Type)
  (dext : forall Kx L0 K L, D Kx L0 K L -> ext Kx L0 (kin K) (lout L)) (Res : IxK -> IxL -> Type).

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
                              (vres K L (up (s + ext_depth e) (mk_rvar y' (ldval Bt (label_key y') + j)))
                                      (W_var Kx Mx s L0 e (lcounts (rt r)) es v' Hv' Be h ts len p Bt y' j HL Hx H1 Hi H2))
                          | TBind u rho => fun H2 =>
                              pres Kx L0 K L d u (ggapply (LAdd Bt) rho (projT1 u) Mx (s + ext_depth e) (lout L) (W_HL Mx s e HL)
                                         (W_pay Kx Mx (lcounts (rt r)) es v' Hv' Be h ts len p Bt u rho Hx H1 Hi H2))
                          end)
                       (fun H2 => match W_absurd (lcounts (rt r)) es _ (v_index v') Be h ts len p (aok_squash Kx Mx _ Hx) H1 Hi H2
                                  with end)
                 | Specif.right Hi =>
                     (vres K L (up (s + ext_depth e) (mk_rvar h (ldval Be (label_key h) + (v_index v' - len + p))))
                             (W_pass Kx Mx s L0 e (lcounts (rt r)) es v' Hv' Be h ts len p HL Hx H1 Hi))
                 end
             end)
          (fun H1 =>
             (vres K L (up (s + ext_depth e) (mk_rvar (v_label v') (ldval (rt r) (label_key (v_label v')) + v_index v')))
                     (W_none Kx Mx s L0 e (rt r) es v' Hv' HL Hx H1)))
    end Hx in
  match v_label rv as o return v_label rv = o -> Res K L with
  | None => fun Hl =>
      match lt_dec (v_index rv) (ext_depth e) with
      | Specif.left Hb => (vres K L rv (W_inner e rv Hl Hb))
      | Specif.right Hb => look (down (ext_depth e) rv) (W_down e rv (var_ok v) (rel_ge rv _ Hb))
      end
  | Some y => fun Hl => look (down (ext_depth e) rv) (W_down e rv (var_ok v) (fun H => rel_some rv y Hl H _))
  end eq_refl.

Lemma vres_eq K L a b H1 H2 : a = b -> vres K L a H1 = vres K L b H2.
Proof. intros ->; reflexivity. Qed.

Lemma option_cases {X} (o : option X) : (exists x, o = Some x) \/ o = None.
Proof. destruct o; eauto. Qed.

(** An input outside the binders crossed so far. *)
Definition outer (d : nat) (rv : rvar) : Prop := v_label rv = None -> d <= v_index rv.

(** What [ggapply] computes on such an input, for any lazy base: a payload
    result is looked up over the base the lookup reached. *)
Lemma ggapply_result rt x Kx Mx s L0 HL Hx {K L} (d : D Kx L0 K L) v :
  outer (ext_depth (dext Kx L0 K L d)) (var_raw v) ->
  match napply (absn rt x) (down (ext_depth (dext Kx L0 K L d)) (var_raw v)) with
  | inl w => forall H, ggapply rt x Kx Mx s L0 HL Hx K L d v = vres K L (up (s + ext_depth (dext Kx L0 K L d)) w) H
  | inr (u, ρ) => exists Bt ρ0, ρ = absn (LAdd Bt) ρ0
                  /\ forall HL' Hρ0, ggapply rt x Kx Mx s L0 HL Hx K L d v
                                     = pres Kx L0 K L d u (ggapply (LAdd Bt) ρ0 (projT1 u) Mx (s + ext_depth (dext Kx L0 K L d)) (lout L) HL' Hρ0)
  end.
Proof.
  pose proof (aok_local _ _ _ (Is_true_s_elim Hx)) as Hl.
  intros Hout.
  assert (Hlook : forall (Hv' : wf_var Kx (down (ext_depth (dext Kx L0 K L d)) (var_raw v)) = true),
    ggapply rt x Kx Mx s L0 HL Hx K L d v =
    (match x as x0 return Is_true_s (aok Kx Mx (absn rt x0)) -> Res K L with
     | NAdj r es => fun Hx =>
        aget_with (label_key (v_label (down (ext_depth (dext Kx L0 K L d)) (var_raw v)))) es (rt r)
          (fun Be ent =>
             match ent as ent0
                   return Squash (option_map (unshift (lcounts (rt r))) (aget (label_key (v_label (down (ext_depth (dext Kx L0 K L d)) (var_raw v)))) es) = Some (unshift (lcounts Be) ent0)) -> Res K L with
             | Entry h ts len p => fun H1 =>
                 match lt_dec (v_index (down (ext_depth (dext Kx L0 K L d)) (var_raw v))) len with
                 | Specif.left Hi =>
                     knth_with (v_index (down (ext_depth (dext Kx L0 K L d)) (var_raw v))) ts Be
                       (fun Bt t =>
                          match t as t0
                                return Squash (option_map (unshift (lcounts Be)) (knth ts (v_index (down (ext_depth (dext Kx L0 K L d)) (var_raw v)))) = Some (unshift (lcounts Bt) t0)) -> Res K L with
                          | TVar y' j => fun H2 =>
                              (vres K L (up (s + ext_depth (dext Kx L0 K L d)) (mk_rvar y' (ldval Bt (label_key y') + j)))
                                      (W_var Kx Mx s L0 (dext Kx L0 K L d) (lcounts (rt r)) es _ Hv' Be h ts len p Bt y' j HL Hx H1 Hi H2))
                          | TBind u rho => fun H2 =>
                              pres Kx L0 K L d u (ggapply (LAdd Bt) rho (projT1 u) Mx (s + ext_depth (dext Kx L0 K L d)) (lout L) (W_HL Mx s (dext Kx L0 K L d) HL)
                                         (W_pay Kx Mx (lcounts (rt r)) es _ Hv' Be h ts len p Bt u rho Hx H1 Hi H2))
                          end)
                       (fun H2 => match W_absurd (lcounts (rt r)) es _ _ Be h ts len p (aok_squash Kx Mx _ Hx) H1 Hi H2
                                  with end)
                 | Specif.right Hi =>
                     (vres K L (up (s + ext_depth (dext Kx L0 K L d)) (mk_rvar h (ldval Be (label_key h) + (v_index (down (ext_depth (dext Kx L0 K L d)) (var_raw v)) - len + p))))
                             (W_pass Kx Mx s L0 (dext Kx L0 K L d) (lcounts (rt r)) es _ Hv' Be h ts len p HL Hx H1 Hi))
                 end
             end)
          (fun H1 =>
             (vres K L (up (s + ext_depth (dext Kx L0 K L d)) (mk_rvar (v_label (down (ext_depth (dext Kx L0 K L d)) (var_raw v)))
                                                    (ldval (rt r) (label_key (v_label (down (ext_depth (dext Kx L0 K L d)) (var_raw v)))) + v_index (down (ext_depth (dext Kx L0 K L d)) (var_raw v)))))
                     (W_none Kx Mx s L0 (dext Kx L0 K L d) (rt r) es _ Hv' HL Hx H1)))
     end Hx)).
  { intros Hv'; destruct v as [[[y|] i] Hv]; cbn [var_raw v_label v_index] in *.
    - destruct x as [r es]; reflexivity.
    - unfold outer in Hout; cbn [v_label v_index] in Hout; specialize (Hout eq_refl).
      destruct x as [r es]; cbv beta iota zeta delta [ggapply var_raw v_label v_index].
      destruct (lt_dec i (ext_depth (dext Kx L0 K L d))) as [Hb|Hb]; [lia|]; reflexivity. }
  assert (Hv' : wf_var Kx (down (ext_depth (dext Kx L0 K L d)) (var_raw v)) = true)
    by (apply (W_down (dext Kx L0 K L d) (var_raw v) (var_ok v)), Hout).
  rewrite (Hlook Hv'); clear Hlook.
  set (v' := down (ext_depth (dext Kx L0 K L d)) (var_raw v)) in *; clearbody v'.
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
                   /\ forall HL' Hρ0, z = pres Kx L0 K L d u (ggapply (LAdd Bt) ρ0 (projT1 u) Mx (s + ext_depth (dext Kx L0 K L d)) (lout L) HL' Hρ0)).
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
  v_label (var_raw v) = None -> v_index (var_raw v) < ext_depth (dext Kx L0 K L d) ->
  ggapply rt x Kx Mx s L0 HL Hx K L d v = vres K L (var_raw v) H.
Proof.
  destruct v as [[[y|] i] Hv]; cbn [var_raw v_label v_index]; intros Hl Hi; [discriminate|].
  destruct x as [r es]; cbv beta iota zeta delta [ggapply var_raw v_label v_index].
  destruct (lt_dec i (ext_depth (dext Kx L0 K L d))) as [Hb|Hb]; [reflexivity|contradiction].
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

Lemma pay_var_wf (x : nadj) Kx Mx s L0 {K L} (e : ext Kx L0 K L) v' w :
  aok Kx Mx x = true -> L0 = s + Mx -> wf_var Kx v' = true -> napply x v' = inl w ->
  wf_var L (up (s + ext_depth e) w) = true.
Proof.
  intros Hx HL Hv Hw; pose proof (res_wf Kx Mx x v' Hx Hv) as H; rewrite Hw in H.
  pose proof (ext_depth_L e) as HL'.
  apply (wf_eq L ((s + ext_depth e) + Mx)); [lia|apply up_wf, H].
Qed.

Lemma pay_payload_ok (x : nadj) Kx Mx v' u ρ :
  aok Kx Mx x = true -> wf_var Kx v' = true -> napply x v' = inr (u, ρ) -> aok (projT1 u) Mx ρ = true.
Proof. intros Hx Hv Hw; pose proof (res_wf Kx Mx x v' Hx Hv) as H; rewrite Hw in H; exact H. Qed.

Lemma outer_down_wf {Kx L0 K L} (e : ext Kx L0 K L) (v : var K) :
  outer (ext_depth e) (var_raw v) -> wf_var Kx (down (ext_depth e) (var_raw v)) = true.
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
    ; [|destruct (lt_dec (v_index (var_raw v)) (ext_depth (dext Kx L0 K L d))) as [Hb|Hb]].
  2: { rewrite (ggapply_inner _ _ _ _ _ _ _ _ d v (W_inner (dext Kx L0 K L d) _ Hv Hb) Hv Hb); unfold ggapply0;
         rewrite (ggapply_inner _ _ _ _ _ _ _ _ d v (W_inner (dext Kx L0 K L d) _ Hv Hb) Hv Hb); reflexivity. }
  all: assert (Hout : outer (ext_depth (dext Kx L0 K L d)) (var_raw v)) by (unfold outer; intros H; first [congruence|lia]).
  all: destruct x as [r es]; unfold ggapply0; cbn [absn lcounts] in *.
  all: pose proof (ggapply_result rt (NAdj r es) Kx Mx s L0 HL Hx d v Hout) as A.
  all: pose proof (ggapply_result LAbs (absn rt (NAdj r es)) Kx Mx s L0 HL Hx d v Hout) as B.
  all: cbn [absn lcounts] in A, B.
  all: pose proof (Is_true_s_elim Hx) as Hx0; cbn [absn] in Hx0.
  all: pose proof (outer_down_wf (dext Kx L0 K L d) v Hout) as Hv'.
  all: destruct (napply (NAdj (lcounts (rt r)) es) (down (ext_depth (dext Kx L0 K L d)) (var_raw v))) as [w|[u ρ]] eqn:En;
       [ assert (H : Is_true_s (wf_var (lout L) (up (s + ext_depth (dext Kx L0 K L d)) w)))
           by (apply Is_true_s_intro, (pay_var_wf _ Kx Mx s L0 (dext Kx L0 K L d) (down (ext_depth (dext Kx L0 K L d)) (var_raw v)) w Hx0); [apply Nat.eqb_eq, Is_true_s_elim, HL|exact Hv'|exact En]);
         rewrite (A H), (B H); reflexivity
       | ].
  all: destruct A as [Bt [ρ0 [E0 A]]], B as [Bt' [ρ1 [E1 B]]].
  all: assert (Hρ : aok (projT1 u) Mx ρ = true) by apply (pay_payload_ok _ Kx Mx (down (ext_depth (dext Kx L0 K L d)) (var_raw v)) u ρ Hx0 Hv' En).
  all: assert (Hd : nnest ρ < nnest (NAdj (lcounts (rt r)) es)) by apply (napply_depth_aok _ _ _ (down (ext_depth (dext Kx L0 K L d)) (var_raw v)) _ _ Hx0 En).
  all: assert (HL' : Is_true_s (Nat.eqb (lout L) ((s + ext_depth (dext Kx L0 K L d)) + Mx))) by apply (W_HL Mx s (dext Kx L0 K L d) HL).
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
  outer (ext_depth (dext Kx L0 K L d)) (var_raw v) ->
  match napply x (down (ext_depth (dext Kx L0 K L d)) (var_raw v)) with
  | inl w => forall H, ggapply0 x Kx Mx s L0 HL Hx K L d v = vres K L (up (s + ext_depth (dext Kx L0 K L d)) w) H
  | inr (u, ρ) => forall HL' Hρ, ggapply0 x Kx Mx s L0 HL Hx K L d v
                                 = pres Kx L0 K L d u (ggapply0 ρ (projT1 u) Mx (s + ext_depth (dext Kx L0 K L d)) (lout L) HL' Hρ)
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
  v_label (var_raw v) = None -> v_index (var_raw v) < ext_depth (dext Kx L0 K L d) ->
  ggapply0 x Kx Mx s L0 HL Hx K L d v = vres K L (var_raw v) H.
Proof. unfold ggapply0; apply ggapply_inner. Qed.

Lemma ggapply0_var x Kx Mx s L0 HL Hx {K L} (d : D Kx L0 K L) v w H :
  outer (ext_depth (dext Kx L0 K L d)) (var_raw v) -> napply x (down (ext_depth (dext Kx L0 K L d)) (var_raw v)) = inl w ->
  ggapply0 x Kx Mx s L0 HL Hx K L d v = vres K L (up (s + ext_depth (dext Kx L0 K L d)) w) H.
Proof. intros Hv E; pose proof (ggapply0_result x Kx Mx s L0 HL Hx d v Hv) as R; rewrite E in R; apply R. Qed.

Lemma ggapply0_pay x Kx Mx s L0 HL Hx {K L} (d : D Kx L0 K L) v u ρ HL' Hρ :
  outer (ext_depth (dext Kx L0 K L d)) (var_raw v) -> napply x (down (ext_depth (dext Kx L0 K L d)) (var_raw v)) = inr (u, ρ) ->
  ggapply0 x Kx Mx s L0 HL Hx K L d v
  = pres Kx L0 K L d u (ggapply0 ρ (projT1 u) Mx (s + ext_depth (dext Kx L0 K L d)) (lout L) HL' Hρ).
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

Lemma up_shift d w : up d (shift_rvar (mk_rvar None 0) w) = up (S d) w.
Proof.
  destruct w as [[y|] i]; unfold up, shift_rvar; cbn; [reflexivity|].
  f_equal; lia.
Qed.

Lemma up_up d1 d2 w : up d1 (up d2 w) = up (d1 + d2) w.
Proof. destruct w as [[y|] i]; unfold up; cbn; [reflexivity|f_equal; lia]. Qed.

Lemma down_up d w : down d (up d w) = w.
Proof. destruct w as [[y|] i]; unfold up, down; cbn; [reflexivity|f_equal; lia]. Qed.

Lemma up_down d rv : outer d rv -> up d (down d rv) = rv.
Proof.
  destruct rv as [[y|] i]; unfold up, down, outer; cbn; [reflexivity|].
  intros H; specialize (H eq_refl); f_equal; lia.
Qed.


(** ** At the top: the morphism of a scoped adjustment *)

Lemma top_HL {M} : Is_true_s (Nat.eqb M (0 + M)).
Proof. exact (Is_true_s_intro (Nat.eqb_refl M)). Qed.

Lemma top_aok {N M} (a : adj term N M) : Is_true_s (aok N M (radj_n (adj_raw a))).
Proof. apply Is_true_s_intro; rewrite aok_scoped; apply adj_scoped. Qed.

Lemma top_var_wf {N M K L} (a : adj term N M) (e : ext N M K L) v' w :
  wf_var N v' = true -> napply (radj_n (adj_raw a)) v' = inl w -> wf_var L (up (ext_depth e) w) = true.
Proof.
  intros Hv Hw; apply (pay_var_wf (radj_n (adj_raw a)) N M 0 M e v' w); [apply Is_true_s_elim, top_aok|reflexivity|exact Hv|exact Hw].
Qed.

Lemma top_payload_ok {N M} (a : adj term N M) v' u ρ :
  wf_var N v' = true -> napply (radj_n (adj_raw a)) v' = inr (u, ρ) -> aok (projT1 u) M ρ = true.
Proof. intros Hv Hw; apply (pay_payload_ok (radj_n (adj_raw a)) N M v'); [apply Is_true_s_elim, top_aok|exact Hv|exact Hw]. Qed.

Definition gtop {N M} (a : adj term N M) : gmorph N M := ggapply0 (radj_n (adj_raw a)) N M 0 M top_HL (top_aok a).

Lemma gtop_inner {N M K L} (a : adj term N M) (dx : D N M K L) v H :
  v_label (var_raw v) = None -> v_index (var_raw v) < ext_depth (dext _ _ _ _ dx) -> gtop a K L dx v = vres K L (var_raw v) H.
Proof. apply ggapply0_inner. Qed.

Lemma gtop_var {N M K L} (a : adj term N M) (dx : D N M K L) v w H :
  outer (ext_depth (dext _ _ _ _ dx)) (var_raw v) -> napply (radj_n (adj_raw a)) (down (ext_depth (dext _ _ _ _ dx)) (var_raw v)) = inl w ->
  gtop a K L dx v = vres K L (up (ext_depth (dext _ _ _ _ dx)) w) H.
Proof. apply ggapply0_var. Qed.

Lemma gtop_pay {N M K L} (a : adj term N M) (dx : D N M K L) v u ρ HL' Hρ :
  outer (ext_depth (dext _ _ _ _ dx)) (var_raw v) -> napply (radj_n (adj_raw a)) (down (ext_depth (dext _ _ _ _ dx)) (var_raw v)) = inr (u, ρ) ->
  gtop a K L dx v = pres _ _ K L dx u (ggapply0 ρ (projT1 u) M (ext_depth (dext _ _ _ _ dx)) (lout L) HL' Hρ).
Proof. apply ggapply0_pay. Qed.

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
    ; [|destruct (lt_dec (v_index (var_raw v)) (ext_depth (dext _ _ _ _ dx))) as [Hb|Hb]].
  2: { pose proof (W_inner (dext _ _ _ _ dx) (var_raw v) Hl Hb) as H.
       rewrite (ggapply0_inner _ _ _ _ _ _ _ dx v H Hl Hb), (ggapply0_inner _ _ _ _ _ _ _ dx v H Hl Hb); reflexivity. }
  all: assert (Hout : outer (ext_depth (dext _ _ _ _ dx)) (var_raw v)) by (unfold outer; intros H; first [congruence|lia]).
  all: pose proof (outer_down_wf (dext _ _ _ _ dx) v Hout) as Hv'.
  all: pose proof (napply_nweaken None ρ (down (ext_depth (dext _ _ _ _ dx)) (var_raw v)) Hn) as Hs.
  all: destruct (napply ρ (down (ext_depth (dext _ _ _ _ dx)) (var_raw v))) as [w|[u ρ2]] eqn:E;
    [ assert (H1 : Is_true_s (wf_var (lout L') (up (S d + ext_depth (dext _ _ _ _ dx)) w)))
        by (sq; apply (pay_var_wf ρ Kx Mx (S d) L (dext _ _ _ _ dx) (down (ext_depth (dext _ _ _ _ dx)) (var_raw v)) w Hx0); [apply Nat.eqb_eq, Is_true_s_elim, HL|exact Hv'|exact E]);
      assert (H2 : Is_true_s (wf_var (lout L') (up (d + ext_depth (dext _ _ _ _ dx)) (shift_rvar (mk_rvar None 0) w))))
        by (rewrite up_shift; exact H1);
      rewrite (ggapply0_var _ _ _ _ _ _ _ dx v w H1 Hout E), (ggapply0_var _ _ _ _ _ _ _ dx v (shift_rvar (mk_rvar None 0) w) H2 Hout Hs);
      apply vres_eq; rewrite up_shift; reflexivity
    | ].
  all: pose proof (napply_depth_aok _ _ _ (down (ext_depth (dext _ _ _ _ dx)) (var_raw v)) _ _ Hx0 E) as Hdep.
  all: assert (Hρ2 : Is_true_s (aok (projT1 u) Mx ρ2)) by (sq; apply (pay_payload_ok ρ Kx Mx (down (ext_depth (dext _ _ _ _ dx)) (var_raw v)) u ρ2 Hx0 Hv' E)).
  all: assert (Hρ2' : Is_true_s (aok (projT1 u) (S Mx) (Point.weaken None ρ2)))
         by (sq; apply (pay_payload_ok (Point.weaken None ρ) Kx (S Mx) (down (ext_depth (dext _ _ _ _ dx)) (var_raw v)) u _ Hx0' Hv' Hs)).
  all: assert (HL1 : Is_true_s (Nat.eqb (lout L') ((S d + ext_depth (dext _ _ _ _ dx)) + Mx))) by (apply (W_HL Mx (S d) (dext _ _ _ _ dx) HL)).
  all: assert (HL2 : Is_true_s (Nat.eqb (lout L') ((d + ext_depth (dext _ _ _ _ dx)) + S Mx))) by (apply (W_HL (S Mx) d (dext _ _ _ _ dx) HL')).
  all: rewrite (ggapply0_pay _ _ _ _ _ _ _ dx v u ρ2 HL1 Hρ2 Hout E).
  all: rewrite (ggapply0_pay _ _ _ _ _ _ _ dx v u (Point.weaken None ρ2) HL2 Hρ2' Hout Hs).
  all: apply pres_ext; intros K2 L2 e2 v2.
  all: assert (HL3 : Is_true_s (Nat.eqb (lout L') (S (d + ext_depth (dext _ _ _ _ dx)) + Mx))) by (sq; apply Nat.eqb_eq; apply Is_true_s_elim, Nat.eqb_eq in HL1; lia).
  all: rewrite (ggapply0_s_eq ρ2 _ Mx (lout L') (S d + ext_depth (dext _ _ _ _ dx)) (S (d + ext_depth (dext _ _ _ _ dx))) eq_refl HL1 HL3).
  all: apply IH; lia.
Qed.

(** Rebasing a descent under one more binder of the sort at the root
    ([dlift]); a payload result does not see it. *)
Context (dlift : forall N M K L, D (S N) (S M) K L -> D N M K L)
  (dlift_ext : forall N M K L (dx : D (S N) (S M) K L),
     dext _ _ _ _ (dlift N M K L dx) = ext_app (ext_under ext_here) (dext _ _ _ _ dx))
  (pres_lift : forall N M K L (dx : D (S N) (S M) K L) u m, pres _ _ _ _ (dlift N M K L dx) u m = pres _ _ _ _ dx u m).

Lemma gtop_lift_rebase {N M K L} (a : adj term N M) (dx : D (S N) (S M) K L) v :
  gtop a K L (dlift _ _ _ _ dx) v = gtop (lift a) K L dx v.
Proof.
  set (d := ext_depth (dext _ _ _ _ dx)).
  assert (Hd : ext_depth (dext _ _ _ _ (dlift _ _ _ _ dx)) = S d)
    by (rewrite dlift_ext, ext_depth_app; cbn; unfold d; lia).
  destruct (option_cases (v_label (var_raw v))) as [[y El]|El];
    [|destruct (lt_dec (v_index (var_raw v)) (S d)) as [Hi|Hi]].
  2: { pose proof (W_inner (dext _ _ _ _ (dlift _ _ _ _ dx)) (var_raw v) El ltac:(lia)) as H.
       rewrite (gtop_inner a (dlift _ _ _ _ dx) v H El) by lia.
       destruct (lt_dec (v_index (var_raw v)) d) as [Hi'|Hi'].
       - rewrite (gtop_inner (lift a) dx v H El Hi'); reflexivity.
       - assert (Hii : v_index (var_raw v) = d) by lia.
         assert (Hn : napply (radj_n (adj_raw (lift a))) (down d (var_raw v)) = inl (mk_rvar None 0)).
         { rewrite adj_raw_lift, napply_rlift.
           destruct (var_raw v) as [h j]; cbn in El, Hii |- *; subst h j.
           unfold down; cbn [v_label v_index]; rewrite Nat.sub_diag; reflexivity. }
         assert (H' : Is_true_s (wf_var (lout L) (up d (mk_rvar None 0)))).
         { replace (up d (mk_rvar None 0)) with (var_raw v); [exact H|].
           destruct (var_raw v) as [h j]; cbn in El, Hii; subst h j; unfold up; cbn; f_equal; lia. }
         rewrite (gtop_var (lift a) dx v (mk_rvar None 0) H' (fun _ => ltac:(lia)) Hn).
         apply vres_eq.
         destruct (var_raw v) as [h j]; cbn in El, Hii; subst h j; unfold up; cbn; f_equal; lia. }
  all: assert (Hr1 : outer (ext_depth (dext _ _ _ _ (dlift _ _ _ _ dx))) (var_raw v)) by (unfold outer; intros; rewrite Hd; first [lia|congruence]).
  all: assert (Hr2 : outer (ext_depth (dext _ _ _ _ dx)) (var_raw v)) by (unfold outer, d in *; intros; first [lia|congruence]).
  all: assert (Hdn : napply (radj_n (adj_raw (lift a))) (down (ext_depth (dext _ _ _ _ dx)) (var_raw v))
                  = match napply (radj_n (adj_raw a)) (down (ext_depth (dext _ _ _ _ (dlift _ _ _ _ dx))) (var_raw v)) with
                    | inl w => inl (shift_rvar (mk_rvar None 0) w)
                    | inr (u, x) => inr (u, Point.weaken None x)
                    end).
  all: try (rewrite adj_raw_lift, napply_rlift, Hd; fold d;
            destruct (var_raw v) as [h j]; cbn in El |- *; subst h;
            first [reflexivity|
              (unfold down; cbn [v_label v_index];
               replace (rvar_eqb (mk_rvar None (j - d)) (mk_rvar None 0)) with false
                 by (symmetry; apply Bool.not_true_iff_false; intros Heq;
                     apply (proj2 (reflect_iff _ _ (rvar_eqb_spec _ _))) in Heq; injection Heq; cbn in Hi; lia);
               unfold unshift_rvar; cbn;
               replace (j - d) with (S (j - S d)) by (cbn in Hi; lia);
               cbn; rewrite Nat.sub_0_r; reflexivity)]).
  all: destruct (napply (radj_n (adj_raw a)) (down (ext_depth (dext _ _ _ _ (dlift _ _ _ _ dx))) (var_raw v))) as [w|[u ρ]] eqn:E.
  all: try (assert (H1 : Is_true_s (wf_var (lout L) (up (ext_depth (dext _ _ _ _ (dlift _ _ _ _ dx))) w)))
              by (apply Is_true_s_intro, (top_var_wf a (dext _ _ _ _ (dlift _ _ _ _ dx)) (down (ext_depth (dext _ _ _ _ (dlift _ _ _ _ dx))) (var_raw v)) w);
                  [apply (outer_down_wf (dext _ _ _ _ (dlift _ _ _ _ dx)) v Hr1)|exact E]);
            assert (H2 : Is_true_s (wf_var (lout L) (up (ext_depth (dext _ _ _ _ dx)) (shift_rvar (mk_rvar None 0) w))))
              by (rewrite up_shift; fold d; rewrite <- Hd; exact H1);
            rewrite (gtop_var a (dlift _ _ _ _ dx) v w H1 Hr1 E), (gtop_var (lift a) dx v _ H2 Hr2 Hdn);
            apply vres_eq; rewrite up_shift, Hd; reflexivity).
  all: pose proof (top_payload_ok a _ u ρ (outer_down_wf (dext _ _ _ _ (dlift _ _ _ _ dx)) v Hr1) E) as Hρ.
  all: assert (Hρ' : aok (projT1 u) (S M) (Point.weaken None ρ) = true)
         by (apply (top_payload_ok (lift a) (down (ext_depth (dext _ _ _ _ dx)) (var_raw v)) u);
             [apply (outer_down_wf (dext _ _ _ _ dx) v Hr2)|exact Hdn]).
  all: rewrite (gtop_pay a (dlift _ _ _ _ dx) v u ρ (W_tHL (dext _ _ _ _ (dlift _ _ _ _ dx))) (Is_true_s_intro Hρ) Hr1 E).
  all: rewrite (gtop_pay (lift a) dx v u (Point.weaken None ρ) (W_tHL (dext _ _ _ _ dx)) (Is_true_s_intro Hρ') Hr2 Hdn).
  all: rewrite pres_lift; apply pres_ext; intros K2 L2 e2 v2.
  all: assert (HL'' : Is_true_s (Nat.eqb (lout L) (S d + M)))
         by (apply Is_true_s_intro, Nat.eqb_eq; pose proof (ext_depth_L (dext _ _ _ _ dx)); unfold d; lia).
  all: rewrite (ggapply0_s_eq ρ _ M (lout L) _ (S d) Hd (W_tHL (dext _ _ _ _ (dlift _ _ _ _ dx))) HL'').
  all: apply (ggapply0_weaken (S (nnest ρ))); lia.
Qed.

End General.

(** A scoped adjustment's raw form, as [gapply] reads it. *)
Lemma adj_aok {term : nat -> Type} {N M} (a : adj term N M) : Is_true_s (aok N M (absn LAbs (radj_n (adj_raw a)))).
Proof.
  apply Is_true_s_intro; pose proof (adj_scoped a) as H; rewrite <- aok_scoped in H.
  destruct (radj_n (adj_raw a)); exact H.
Qed.

Lemma outer_up d w : outer d (up d w).
Proof. destruct w as [[y|] i]; unfold outer, up; cbn; [discriminate|intros _; lia]. Qed.

Lemma down0 rv : down 0 rv = rv.
Proof. destruct rv as [[y|] i]; unfold down; cbn; [reflexivity|rewrite Nat.sub_0_r; reflexivity]. Qed.

Lemma up0 rv : up 0 rv = rv.
Proof. destruct rv as [[y|] i]; reflexivity. Qed.

(** ** Shifting: a morphism from the sort's variables *)

(** Shifting bound variables at or past the cut [dd] by [k]. *)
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
Proof. destruct w as [[x|] j]; unfold shc; cbn [v_label v_index]; [reflexivity|]. destruct (Nat.ltb j dd); reflexivity. Qed.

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

(** Weakening by [k] binders of the focused sort, at the root. *)
Definition shift_m {a b} (F : arity (radd a (S b))) (tv : forall K, var (focus K) -> F @ K)
    {B : scopes a b} {M} (k : nat) (E : M = k + focus B) : morph a b F B M :=
  fun K L x v =>
    tv (out K L) (mk_var (shc k (ext_depth (main x)) (var_raw v))
             (Is_true_s_intro
                (match eq_sym (ext_depth_L (main x)) in _ = l return wf_var l _ = true with
                 | eq_refl => shc_wf k _ _ _ _ E
                                (match ext_depth_K (main x) in _ = l return wf_var l _ = true with
                                 | eq_refl => Is_true_s_elim (var_ok v) end) end))).

Arguments shift_m {a b} & F tv {B M} k E.

(** By none, it is the unit. *)
Lemma shift_m_0 {a b} F tv {B : scopes a b} (E : focus B = 0 + focus B) K L x v :
  shift_m (B := B) (M := focus B) F tv 0 E K L x v = unit_m a b F tv (B := B) K L x v.
Proof. unfold shift_m, unit_m; f_equal; apply var_eq; cbn; apply shc_0. Qed.



(** ** Weakening by an adjustment

    The adjustment that weakens by the binders of [e]: one binder is
    [⟦ \ · as _ ⟧], more are that, composed.  Weakening a term along
    binders of another sort is that sort's substitution by it. *)
Fixpoint wkext {T : nat -> Type} {N M K L} (e : ext N M K L) : adj T N K :=
  match e in ext _ _ K0 L0 return adj T N K0 with
  | ext_here => identity
  | ext_under e' =>
      (match e' in ext _ _ K1 L1 return adj T N K1 -> adj T N (S K1) with
       | ext_here => fun _ => ⟦ \ · as _ ⟧
       | ext_under _ => fun r => compose ⟦ \ · as _ ⟧ r
       end) (wkext e')
  end.

Lemma shift_rvar_shc w : shift_rvar (mk_rvar None 0) w = shc 1 0 w.
Proof. destruct w as [[x|] j]; unfold shift_rvar, shc; cbn [v_label v_index label_eqb]; reflexivity. Qed.

Lemma rapply_weak1 {T : nat -> Type} {N} w : rapply (adj_raw (⟦ \ · as _ ⟧ : adj T N (S N))) w = inl (shc 1 0 w).
Proof.
  change (adj_raw (⟦ \ · as _ ⟧ : adj T N (S N))) with (rpush_outer None (@ridentity (sigT T))).
  rewrite rapply_push_outer, rapply_identity, shift_rvar_shc; reflexivity.
Qed.

(** It shifts every bound variable by the depth of [e]. *)
Lemma rapply_wkext {T : nat -> Type} {N M K L} (e : ext N M K L) w :
  rapply (adj_raw (wkext (T := T) e)) w = inl (shc (ext_depth e) 0 w).
Proof.
  revert w; induction e as [|K L e IH]; intros w.
  - cbn [wkext adj_raw identity ext_depth]; rewrite rapply_identity, shc_0; reflexivity.
  - destruct e as [|K0 L0 e0].
    + exact (rapply_weak1 w).
    + cbn [wkext]; cbn [wkext] in IH; unfold compose at 1; cbn [adj_raw].
      rewrite rapply_compose, IH, rapply_weak1, shc_shc; reflexivity.
Qed.

(** ** The other sorts' Kleisli functions on a family

    A payload under binders of another sort is weakened by that sort's
    Kleisli function on the family, by the shift (its carrier's
    variables, shifted).  The other sorts are taken one at a time,
    nearest first, each seen with the family's sort inserted beside it
    ([Pair.v]'s two-hole zippers: on its right for the sorts to the left,
    on its left for those to the right), at the distance of the sorts
    already passed; moving to the next is computation on the zipper.
    Each entry is a sort's function without the family's sort ([IKl]),
    with its carrier's classes: found by search ([OtherKl]). *)

Record ok_entry {a b : nat} (d : side) (q : nat) (F : arity (radd (szl d a) (S (szr d b)))) : Type := OkEntry {
  ok_s : mask;
  ok_C : arity (radd (lkept ok_s a) (S (rkept ok_s a b)));
  ok_kc : SortKleisli _ _ ok_C;
  ok_sc : SortSyntax _ _ ok_C;
  ok_kx : IKl d q ok_s ok_C F }.

Arguments OkEntry {a b d q F} ok_s ok_C ok_kc ok_sc ok_kx.
Arguments ok_s {a b d q F} _.
Arguments ok_C {a b d q F} _.
Arguments ok_kc {a b d q F} _.
Arguments ok_sc {a b d q F} _.
Arguments ok_kx {a b d q F} _.

(** One sort's shift, by [k], on the family: at the two-hole zipper [B]
    whose first sort is it. *)
Definition ok_shift {a b} {d q} {F : arity (radd (szl d a) (S (szr d b)))} (e : ok_entry (a := a) (b := b) d q F)
    (B : two a b) {n'} (k : nat) (E : n' = k + focus (first B)) (u : F @ zi d q B) : F @ zi d q (setx B n') :=
  ok_kx e B n' (shift_m (ok_C e) (@svar _ _ _ (ok_kc e) (ok_sc e)) (B := zsub (ok_s e) (first B)) k E) B n' here u.

(** The sorts to the left: [n] still to pass, [m] passed (between the
    current one and the family's sort). *)
Fixpoint okl (n m b : nat) : arity (radd n (S (m + b))) -> Type :=
  match n with
  | 0 => fun _ => unit
  | S a => fun F => (ok_entry (a := a) (b := m + b) SR m F * okl a (S m) b F)%type
  end.

Fixpoint okr (n m a : nat) : arity (radd (S (m + a)) n) -> Type :=
  match n with
  | 0 => fun _ => unit
  | S b => fun F => (ok_entry (a := m + a) (b := b) SL m F * okr b (S m) a F)%type
  end.

(** The current sort's zipper, the family's sort set aside. *)
Definition frmL {a c} (Kl : vec (S a)) (mid : vec c) (k : nat) : two a c := pair (pair (second Kl) (pair (first Kl) mid)) k.
Definition frmR {c b} (Kr : vec (S b)) (mid : vec c) (k : nat) : two c b := pair (pair mid (pair (first Kr) (second Kr))) k.

Fixpoint wksL (a m b : nat) : forall (F : arity (radd (S a) (S (m + b)))) (o : okl (S a) m b F) (Kl Kl' : vec (S a))
    (mid : vec (m + b)) k, wit (S a) Kl Kl Kl' Kl' -> F @ zi SR m (frmL Kl mid k) -> F @ zi SR m (frmL Kl' mid k) :=
  match a as a0 return forall (F : arity (radd (S a0) (S (m + b)))) (o : okl (S a0) m b F) (Kl Kl' : vec (S a0))
                         (mid : vec (m + b)) k, wit (S a0) Kl Kl Kl' Kl' -> F @ zi SR m (frmL Kl mid k) -> F @ zi SR m (frmL Kl' mid k) with
  | 0 => fun F o Kl Kl' mid k w u =>
      match second Kl as x, second Kl' as y
        return F @ zi SR m (frmL (pair (first Kl') x : vec 1) mid k) -> F @ zi SR m (frmL (pair (first Kl') y : vec 1) mid k) with
      | tt, tt => fun u1 => u1
      end (ok_shift (fst o) (frmL Kl mid k) (ext_depth (first w)) (ext_depth_K (first w)) u)
  | S a' => fun F o Kl Kl' mid k w u =>
      wksL a' (S m) b F (snd o) (second Kl) (second Kl') (pair (first Kl') mid : vec (S m + b)) k (second w)
        (ok_shift (fst o) (frmL Kl mid k) (ext_depth (first w)) (ext_depth_K (first w)) u)
  end.

Fixpoint wksR (b m a : nat) : forall (F : arity (radd (S (m + a)) (S b))) (o : okr (S b) m a F) (Kr Kr' : vec (S b))
    (mid : vec (m + a)) k, wit (S b) Kr Kr Kr' Kr' -> F @ zi SL m (frmR Kr mid k) -> F @ zi SL m (frmR Kr' mid k) :=
  match b as b0 return forall (F : arity (radd (S (m + a)) (S b0))) (o : okr (S b0) m a F) (Kr Kr' : vec (S b0))
                         (mid : vec (m + a)) k, wit (S b0) Kr Kr Kr' Kr' -> F @ zi SL m (frmR Kr mid k) -> F @ zi SL m (frmR Kr' mid k) with
  | 0 => fun F o Kr Kr' mid k w u =>
      match second Kr as x, second Kr' as y
        return F @ zi SL m (frmR (pair (first Kr') x : vec 1) mid k) -> F @ zi SL m (frmR (pair (first Kr') y : vec 1) mid k) with
      | tt, tt => fun u1 => u1
      end (ok_shift (fst o) (frmR Kr mid k) (ext_depth (first w)) (ext_depth_K (first w)) u)
  | S b' => fun F o Kr Kr' mid k w u =>
      wksR b' (S m) a F (snd o) (second Kr) (second Kr') (pair (first Kr') mid : vec (S m + a)) k (second w)
        (ok_shift (fst o) (frmR Kr mid k) (ext_depth (first w)) (ext_depth_K (first w)) u)
  end.

(** The other sorts' Kleisli functions on [F], gathered by search. *)
Definition okl_top (a b : nat) : arity (radd a (S b)) -> Type :=
  match a with 0 => fun _ => unit | S a' => fun F => okl (S a') 0 b F end.
Definition okr_top (a b : nat) : arity (radd a (S b)) -> Type :=
  match b with 0 => fun _ => unit | S b' => fun F => okr (S b') 0 a F end.

Class OtherKl (a b : nat) (F : arity (radd a (S b))) : Type := other_kl : okl_top a b F * okr_top a b F.

(** Found by search: a family's other sorts' functions ([OtherKl]): each sort's family
    function on it, seen with the family's sort set aside ([IKl], from
    the user's [FamKleisli]), with its carrier's classes. *)
Ltac ok_entry_build :=
  lazymatch goal with |- @ok_entry ?a ?b ?d ?q ?F =>
    let kx := constr:(_ : IKl (a := a) (b := b) d q _ _ F) in
    lazymatch type of kx with IKl _ _ ?s ?C _ =>
      (* the carrier's classes, at its sort counts written out *)
      let ln := eval cbv in (lkept s a) in let rn := eval cbv in (rkept s a b) in
      let kc := constr:(_ : SortKleisli ln rn C) in
      let sc := constr:(_ : @SortSyntax ln rn C kc) in
      exact (@OkEntry a b d q F s C kc sc kx)
    end
  end.

Ltac other_kl_build :=
  (* the sort counts written out, so that the instance is the same
     however they are written *)
  lazymatch goal with |- OtherKl ?a ?b ?F =>
    let a' := eval cbv in a in let b' := eval cbv in b in change (OtherKl a' b' F) end;
  unfold OtherKl, okl_top, okr_top; cbn [okl okr Nat.add];
  repeat first [ exact tt | ok_entry_build | split ].

#[export] Hint Extern 1 (OtherKl _ _ _) => other_kl_build : typeclass_instances.

Definition wks_left (a b : nat) : forall (F : arity (radd a (S b))) (o : okl_top a b F) (Kl Kl' : vec a) (r : vec b),
    wit a Kl Kl Kl' Kl' -> forall k, F @ zat Kl k r -> F @ zat Kl' k r :=
  match a as a0 return forall (F : arity (radd a0 (S b))) (o : okl_top a0 b F) (Kl Kl' : vec a0) (r : vec b),
                         wit a0 Kl Kl Kl' Kl' -> forall k, F @ zat Kl k r -> F @ zat Kl' k r with
  | 0 => fun F o Kl Kl' r w k u => u
  | S a' => fun F o Kl Kl' r w k u => wksL a' 0 b F o Kl Kl' r k w u
  end.

Definition wks_right (a b : nat) : forall (F : arity (radd a (S b))) (o : okr_top a b F) (l : vec a) (Kr Kr' : vec b),
    wit b Kr Kr Kr' Kr' -> forall k, F @ zat l k Kr -> F @ zat l k Kr' :=
  match b as b0 return forall (F : arity (radd a (S b0))) (o : okr_top a b0 F) (l : vec a) (Kr Kr' : vec b0),
                         wit b0 Kr Kr Kr' Kr' -> forall k, F @ zat l k Kr -> F @ zat l k Kr' with
  | 0 => fun F o l Kr Kr' w k =>
      match Kr as x, Kr' as y return F @ zat l k (x : vec 0) -> F @ zat l k (y : vec 0) with tt, tt => fun u => u end
  | S b' => fun F o l Kr Kr' w k u => wksR b' 0 a F o Kr Kr' l k w u
  end.

(** Weakening along one step: along its left sorts' parts, then its right
    sorts'. *)
Definition wks_of {a b} {F : arity (radd a (S b))} (o : OtherKl a b F) : wks_ty (na := a) (nb := b) (F := F) :=
  fun Kl Kl' Kr Kr' wl wr k u => wks_right a b F (snd o) Kl' Kr Kr' wr k (wks_left a b F (fst o) Kl Kl' Kr wl k u).

(** What the substitution's laws use of it: along no binders it is
    nothing, along two steps one then the other, it keeps the sort's
    variables, and it moves past the sort's substitution at the root.  A
    statement, proved from the pairs' commuting laws ([Weak.v]). *)
Definition wk_facts {a b} (F : arity (radd a (S b))) (tv : forall K, var (focus K) -> F @ K) (kp : sort_kl a b F)
    (w : wks_ty (na := a) (nb := b) (F := F)) : Prop :=
  (forall Kl Kr k u, w Kl Kl Kr Kr (whome a Kl Kl) (whome b Kr Kr) k u = u)
  /\ (forall Kl Kl' Kl'' Kr Kr' Kr'' wl1 wl2 wr1 wr2 k u,
        w Kl Kl'' Kr Kr'' (wapp a _ _ _ _ _ _ wl1 wl2) (wapp b _ _ _ _ _ _ wr1 wr2) k u
        = w Kl' Kl'' Kr' Kr'' wl2 wr2 k (w Kl Kl' Kr Kr' wl1 wr1 k u))
  /\ (forall Kl Kl' Kr Kr' wl wr k v, w Kl Kl' Kr Kr' wl wr k (tv (zat Kl k Kr) v) = tv (zat Kl' k Kr') v)
  /\ (forall Kl Kl' Kr Kr' wl wr k l (h : forall k2 l2, ext k l k2 l2 -> var k2 -> F @ zat Kl l2 Kr) T,
        w Kl Kl' Kr Kr' wl wr l (kp (zat Kl k Kr) l (wkm_with w (B := zat Kl k Kr) h) _ _ here T)
        = kp (zat Kl' k Kr') l (wkm_with w (B := zat Kl' k Kr') (fun k2 l2 e v => w Kl Kl' Kr Kr' wl wr l2 (h k2 l2 e v))) _ _ here
            (w Kl Kl' Kr Kr' wl wr k T)).

(** ** Descents, and weakening along them *)

Section MSubst.

Context {na nb : nat} {F : arity (radd na (S nb))} {kp : SortKleisli na nb F} {sy : SortSyntax na nb F}.
Context {ok : OtherKl na nb F}.
(** The weakening's facts, a hypothesis of the laws that use them. *)
Context (WF : wk_facts F svar kp (wks_of ok)).
(** The laws see the weakening only through its facts. *)
#[local] Opaque wks_of.

Local Notation kl f x t := (skleisli _ _ f x t).
Local Notation tv := svar.
Local Notation LW := (@slaws _ _ _ kp sy).
Local Notation wk := (wk_with (F := F) (wks_of ok)).
Local Notation wkm B h := (wkm_with (F := F) (wks_of ok) (B := B) h).
Local Notation descent := (descent na nb).

(** The sort's variables at the root, at bases [Bo]: the variable
    constructor of its substitution law ([names] reads a term [svar_at Bo
    k v] as the variable [v]). *)
Definition svar_at (Bo : scopes na nb) k (v : var k) : F @ refocus Bo k := tv (refocus Bo k) v.

(** The sort's terms at bases [Bo], with the focus's scope [k]: the term
    family of its substitutions and their adjustments (named, so that
    the laws, the nodes and the adjustments [names] builds say it the same
    way, and briefly). *)
Definition sterm (Bo : scopes na nb) (k : nat) : Type := F @ refocus Bo k.

(** [kp_ext] as the class's function. *)
Lemma kl_ext {B M} (f g : morph na nb F B M) (E : forall K L x v, f K L x v = g K L x v) {K L} (x : descent B M K L) t :
  kl f x t = kl g x t.
Proof. exact (kp_ext LW f g E x t). Qed.

Lemma ext_app_here_l {N M K L} (e : ext N M K L) : ext_app ext_here e = e.
Proof. induction e; cbn; [reflexivity|rewrite IHe; reflexivity]. Qed.

Lemma ext_app_assoc {N M K L K' L' K'' L''} (e1 : ext N M K L) (e2 : ext K L K' L') (e3 : ext K' L' K'' L'') :
  ext_app e1 (ext_app e2 e3) = ext_app (ext_app e1 e2) e3.
Proof. induction e3; cbn; [reflexivity|rewrite IHe3; reflexivity]. Qed.

Lemma main_fapp {B M K L K' L'} (x1 : descent B M K L) (x2 : descent K L K' L') :
  main (fapp x1 x2) = ext_app (main x1) (main x2).
Proof. reflexivity. Qed.

Lemma depth_fapp {B M K L K' L'} (x1 : descent B M K L) (x2 : descent K L K' L') :
  ext_depth (main (fapp x1 x2)) = ext_depth (main x2) + ext_depth (main x1).
Proof. rewrite main_fapp, ext_depth_app; reflexivity. Qed.

Lemma depth_fleft {B M K L} Mi (x : descent B M K L) : ext_depth (main (fleft Mi x)) = ext_depth (main x).
Proof. apply ext_depth_left. Qed.

Lemma depth_fright {B M K L} Mi (x : descent B M K L) : ext_depth (main (fright Mi x)) = ext_depth (main x).
Proof. apply ext_depth_right. Qed.

Lemma wk_fapp {B M K L K' L'} (x1 : descent B M K L) (x2 : descent K L K' L') k u :
  wk (fapp x1 x2) k u = wk x2 k (wk x1 k u).
Proof. apply (proj1 (proj2 WF)). Qed.

(** Weakening sees only the other sorts: through a middle base it is the
    same. *)
Lemma wk_fleft {B M K L} Mi (x : descent B M K L) k u : wk (fleft Mi x) k u = wk x k u.
Proof. reflexivity. Qed.

Lemma wk_fright {B M K L} Mi (x : descent B M K L) k u : wk (fright Mi x) k u = wk x k u.
Proof. reflexivity. Qed.

Lemma wk_here {B M} k u : wk (here (B := B) (M := M)) k u = u.
Proof. apply (proj1 WF). Qed.

Lemma wk_var {B M K L} (x : descent B M K L) k v : wk x k (tv (refocus B k) v) = tv (refocus K k) v.
Proof. apply (proj1 (proj2 (proj2 WF))). Qed.

(** A descent along the sort's own binders only. *)
Definition dof {B : scopes na nb} {n p k l} (e : ext n p k l) : descent (refocus B n) p (refocus B k) l :=
  pair (whome na (zleft B) (zleft B)) (pair e (whome nb (zright B) (zright B))).


Lemma wk_dof {B n p k0 l0} (e : ext n p k0 l0) k u : wk (dof (B := B) e) k u = u.
Proof. apply (proj1 WF). Qed.

Lemma depth_dof {B n p k l} (e : ext n p k l) : ext_depth (main (dof (B := B) e)) = ext_depth e.
Proof. reflexivity. Qed.

(** A morphism along the sort's own binders, rebased. *)
Definition rebase1 {G : nat -> Type} {n p k0 l0} (e : ext n p k0 l0) (h : forall k l, ext n p k l -> var k -> G l)
  : forall k l, ext k0 l0 k l -> var k -> G l :=
  fun k l e2 v => h k l (ext_app e e2) v.

(** ** Natural morphisms *)

(** Weakening along a descent is a syntax map at the root. *)
Lemma wk_kleisli {B M K L} (y : descent B M K L) k l (h : forall k2 l2, ext k l k2 l2 -> var k2 -> F @ refocus B l2) T :
  kl (wkm K (fun k2 l2 e v => wk y l2 (h k2 l2 e v))) here (wk y k T)
  = wk y l (kl (wkm B h) here T).
Proof. exact (eq_sym (proj2 (proj2 (proj2 WF)) _ _ _ _ (first y) (second (second y)) k l h T)). Qed.

(** Along a descent, a natural morphism on a weakened term is the
    weakening of the rebased one at the root. *)
Lemma kl_wk {B n p K L} (h : forall k l, ext n p k l -> var k -> F @ refocus B l)
    (y : descent (refocus B n) p K L) (T : F @ refocus B (focus K)) :
  kl (wkm B h) y (wk y (focus K) T)
  = wk y L (kl (wkm B (rebase1 (main y) h)) here T).
Proof.
  transitivity (kl (wkm B h) (fapp y here) (wk y (focus K) T)); [rewrite fapp_here_r; reflexivity|].
  transitivity (kl (rebase_m _ _ y (wkm B h)) here (wk y (focus K) T)); [symmetry; exact (kp_rebase LW _ y here _)|].
  etransitivity; [|exact (wk_kleisli y (focus K) L (rebase1 (main y) h) T)].
  apply (kp_ext LW); intros K2 L2 x v; unfold rebase_m, wkm_with, rebase1.
  rewrite wk_fapp, main_fapp; reflexivity.
Qed.

(** One step under a binder of the sort. *)
Definition sfocus {K : scopes na nb} {L} : step na nb K L (refocus K (S (focus K))) (S L) :=
  pair (whome na _ _) (pair (ext_under ext_here) (whome nb _ _)).

Lemma napply_ncompose {P : Type} (a : radj P) (x : @nadj P) v :
  nwf x ->
  napply (Compose.compose (radj_n a) x) v
  = match napply x v with
    | inl w => napply (radj_n a) w
    | inr (u, y) => inr (u, Compose.compose (radj_n a) y)
    end.
Proof. intros Hx; rewrite (proj2 (compose_spec _ _ (radj_wf a) Hx)); reflexivity. Qed.

(** ** The morphism of an adjustment *)

Section Base.

Context (Bo : scopes na nb).
Local Notation term := (sterm Bo).
Local Notation P := {k & sterm Bo k}.
Local Notation nadj := (@nadj P).

(** As [gapply]: descents of the sort's own [ext] ([main]); a variable
    result built at the output scopes; a payload result weakened along
    the other sorts. *)
Local Notation multi f := (f (fun K : scopes na nb => focus K) (fun L : nat => L)
  (fun Kx L0 K L => descent (refocus Bo Kx) L0 K L) (fun Kx L0 K L x => main x)
  (fun K L => F @ (out K L)) (fun K L rv H => tv (out K L) (mk_var rv H))
  (fun Kx L0 K L x u m => wk x L (kl m here (projT2 u)))) (only parsing).

Definition gapply (rt : counts -> lbase) (x : nadj) (Kx Mx s L0 : nat) (HL : Is_true_s (Nat.eqb L0 (s + Mx)))
  (Hx : Is_true_s (aok Kx Mx (absn rt x))) : morph na nb F (refocus Bo Kx) L0 :=
  multi (@ggapply term (scopes na nb) nat) rt x Kx Mx s L0 HL Hx.

Definition gapply0 (x : nadj) (Kx Mx s L0 : nat) (HL : Is_true_s (Nat.eqb L0 (s + Mx)))
  (Hx : Is_true_s (aok Kx Mx x)) : morph na nb F (refocus Bo Kx) L0 :=
  multi (@ggapply0 term (scopes na nb) nat) x Kx Mx s L0 HL Hx.

(** The morphism of a scoped adjustment. *)
Definition apply {N M} (a : adj term N M) : morph na nb F (refocus Bo N) M :=
  gapply LAbs (radj_n (adj_raw a)) N M 0 M (Is_true_s_intro (Nat.eqb_refl M)) (adj_aok a).

Lemma apply_gapply0 {N M} (a : adj term N M) HL Hx : apply a = gapply0 (radj_n (adj_raw a)) N M 0 M HL Hx.
Proof. reflexivity. Qed.

Lemma pres_ext Kx L0 K L (x : descent (refocus Bo Kx) L0 K L) (u : P)
    (m1 m2 : morph na nb F (refocus Bo (projT1 u)) L) :
  (forall K' L' x' v', m1 K' L' x' v' = m2 K' L' x' v') ->
  wk x L (kl m1 here (projT2 u)) = wk x L (kl m2 here (projT2 u)).
Proof. intros H; f_equal; apply (kp_ext LW), H. Qed.

(** *** What [gapply0] computes *)

Lemma gapply_abs n : forall rt x Kx Mx s L0 HL Hx, nnest x < n ->
  forall K L (d : descent (refocus Bo Kx) L0 K L) v,
  gapply rt x Kx Mx s L0 HL Hx K L d v = gapply0 (absn rt x) Kx Mx s L0 HL Hx K L d v.
Proof. exact (multi (@ggapply_abs term (scopes na nb) nat) pres_ext n). Qed.

Lemma gapply0_inner x Kx Mx s L0 HL Hx {K L} (d : descent (refocus Bo Kx) L0 K L) v H :
  v_label (var_raw v) = None -> v_index (var_raw v) < ext_depth (main d) ->
  gapply0 x Kx Mx s L0 HL Hx K L d v = tv (out K L) (mk_var (var_raw v) H).
Proof. exact (multi (@ggapply0_inner term (scopes na nb) nat) x Kx Mx s L0 HL Hx d v H). Qed.

Lemma gapply0_var x Kx Mx s L0 HL Hx {K L} (d : descent (refocus Bo Kx) L0 K L) v w H :
  outer (ext_depth (main d)) (var_raw v) -> napply x (down (ext_depth (main d)) (var_raw v)) = inl w ->
  gapply0 x Kx Mx s L0 HL Hx K L d v = tv (out K L) (mk_var (up (s + ext_depth (main d)) w) H).
Proof. exact (multi (@ggapply0_var term (scopes na nb) nat) pres_ext x Kx Mx s L0 HL Hx d v w H). Qed.

Lemma gapply0_pay x Kx Mx s L0 HL Hx {K L} (d : descent (refocus Bo Kx) L0 K L) v u ρ HL' Hρ :
  outer (ext_depth (main d)) (var_raw v) -> napply x (down (ext_depth (main d)) (var_raw v)) = inr (u, ρ) ->
  gapply0 x Kx Mx s L0 HL Hx K L d v
  = wk d L (kl (gapply0 ρ (projT1 u) Mx (s + ext_depth (main d)) L HL' Hρ) here (projT2 u)).
Proof. exact (multi (@ggapply0_pay term (scopes na nb) nat) pres_ext x Kx Mx s L0 HL Hx d v u ρ HL' Hρ). Qed.

Lemma gapply0_s_eq x Kx Mx L0 s s' (E : s = s') HL HL' Hx :
  gapply0 x Kx Mx s L0 HL Hx = gapply0 x Kx Mx s' L0 HL' Hx.
Proof. subst; reflexivity. Qed.

Lemma gapply0_pe x y (E : x = y) Kx Mx s L0 HL Hx Hy : gapply0 x Kx Mx s L0 HL Hx = gapply0 y Kx Mx s L0 HL Hy.
Proof. subst; reflexivity. Qed.

Lemma kl_gapply0_s_eq x Kx Mx s s' L0 HL HL' Hx (E : s = s') (u : F @ refocus Bo Kx) :
  kl (gapply0 x Kx Mx s L0 HL Hx) here u = kl (gapply0 x Kx Mx s' L0 HL' Hx) here u.
Proof. subst; reflexivity. Qed.

Lemma apply_inner {N M K L} (a : adj term N M) (d : descent (refocus Bo N) M K L) v H :
  v_label (var_raw v) = None -> v_index (var_raw v) < ext_depth (main d) -> apply a K L d v = tv (out K L) (mk_var (var_raw v) H).
Proof. rewrite (apply_gapply0 a top_HL (top_aok a)); apply gapply0_inner. Qed.

Lemma apply_var {N M K L} (a : adj term N M) (d : descent (refocus Bo N) M K L) v w H :
  outer (ext_depth (main d)) (var_raw v) -> napply (radj_n (adj_raw a)) (down (ext_depth (main d)) (var_raw v)) = inl w ->
  apply a K L d v = tv (out K L) (mk_var (up (ext_depth (main d)) w) H).
Proof. rewrite (apply_gapply0 a top_HL (top_aok a)); apply gapply0_var. Qed.

Lemma apply_pay {N M K L} (a : adj term N M) (d : descent (refocus Bo N) M K L) v u ρ HL' Hρ :
  outer (ext_depth (main d)) (var_raw v) -> napply (radj_n (adj_raw a)) (down (ext_depth (main d)) (var_raw v)) = inr (u, ρ) ->
  apply a K L d v = wk d L (kl (gapply0 ρ (projT1 u) M (ext_depth (main d)) L HL' Hρ) here (projT2 u)).
Proof. rewrite (apply_gapply0 a top_HL (top_aok a)); apply gapply0_pay. Qed.

(** *** Natural

    A result along a descent is the result along its own binders,
    weakened. *)
Lemma gapply0_natural x Kx Mx s L0 HL Hx {K L} (d : descent (refocus Bo Kx) L0 K L) v :
  gapply0 x Kx Mx s L0 HL Hx K L d v
  = wk d L (gapply0 x Kx Mx s L0 HL Hx _ _ (dof (B := Bo) (main d)) v).
Proof.
  pose proof (depth_dof (B := Bo) (main d)) as Dd.
  set (d' := dof (B := Bo) (main d)) in *.
  destruct (option_cases (v_label (var_raw v))) as [[y El]|El];
    [|destruct (lt_dec (v_index (var_raw v)) (ext_depth (main d))) as [Hi|Hi]].
  2: { pose proof (W_inner (main d) _ El Hi) as H.
       assert (Hi' : v_index (var_raw v) < ext_depth (main d')) by (rewrite Dd; exact Hi).
       rewrite (gapply0_inner _ _ _ _ _ _ _ d v H El Hi), (gapply0_inner x Kx Mx s L0 HL Hx d' v H El Hi').
       symmetry; exact (wk_var d L _). }
  all: assert (Hr : outer (ext_depth (main d)) (var_raw v)) by (unfold outer; intros; first [lia|congruence]).
  all: assert (Hr' : outer (ext_depth (main d')) (var_raw v)) by (rewrite Dd; exact Hr).
  all: pose proof (Is_true_s_elim Hx) as Hx0.
  all: pose proof (outer_down_wf (main d) v Hr) as Hv'.
  all: destruct (napply x (down (ext_depth (main d)) (var_raw v))) as [w|[u ρ]] eqn:E.
  all: assert (E' := E); rewrite <- Dd in E'.
  1,3: assert (H : Is_true_s (wf_var L (up (s + ext_depth (main d)) w)))
         by (apply Is_true_s_intro, (pay_var_wf x Kx Mx s L0 (main d) (down (ext_depth (main d)) (var_raw v)) w Hx0);
             [apply Nat.eqb_eq, Is_true_s_elim, HL|exact Hv'|exact E]);
       assert (H' : Is_true_s (wf_var L (up (s + ext_depth (main d')) w))) by (rewrite Dd; exact H);
       rewrite (gapply0_var _ _ _ _ _ _ _ d v w H Hr E), (gapply0_var x Kx Mx s L0 HL Hx d' v w H' Hr' E');
       rewrite (wk_var d L); f_equal; apply var_eq; exact (f_equal (fun z => up (s + z) w) (eq_sym Dd)).
  all: assert (Hρ : Is_true_s (aok (projT1 u) Mx ρ)) by (apply Is_true_s_intro, (pay_payload_ok x Kx Mx _ u ρ Hx0 Hv' E)).
  all: pose proof (W_HL Mx s (main d) HL) as HL1.
  all: assert (HL2 : Is_true_s (Nat.eqb L ((s + ext_depth (main d')) + Mx))) by (rewrite Dd; exact HL1).
  all: rewrite (gapply0_pay _ _ _ _ _ _ _ d v u ρ HL1 Hρ Hr E), (gapply0_pay x Kx Mx s L0 HL Hx d' v u ρ HL2 Hρ Hr' E').
  all: f_equal; etransitivity; [|symmetry; exact (proj1 WF _ _ _ _)].
  all: apply kl_gapply0_s_eq.
  all: exact (f_equal (fun z => s + z) (eq_sym Dd)).
Qed.

(** Weakening by an adjustment is the shift. *)
Lemma up_shc_down dd d rv : outer dd rv -> up dd (shc d 0 (down dd rv)) = shc d dd rv.
Proof.
  destruct rv as [[y|] i]; unfold outer, up, down, shc; cbn [v_label v_index]; [reflexivity|].
  intros H; specialize (H eq_refl); destruct (Nat.ltb_spec i dd); [lia|]; cbn; f_equal; lia.
Qed.

Lemma napply_of_rapply (r : radj P) w w' : rapply r w = inl w' -> napply (radj_n r) w = inl w'.
Proof. unfold rapply; destruct (napply (radj_n r) w) as [x|[u y]]; cbn [rpack]; [congruence|discriminate]. Qed.

Lemma apply_wkext {N K} (e : ext N N K K) {K' L} (x : descent (refocus Bo N) K K' L) v :
  apply (wkext e) K' L x v
  = shift_m F tv (B := refocus Bo N) (M := K) (ext_depth e) (ext_depth_K e) K' L x v.
Proof.
  unfold shift_m.
  destruct (option_cases (v_label (var_raw v))) as [[y El]|El];
    [|destruct (lt_dec (v_index (var_raw v)) (ext_depth (main x))) as [Hi|Hi]].
  2: { rewrite (apply_inner (wkext e) x v (W_inner (main x) _ El Hi) El Hi).
       f_equal; apply var_eq; cbn [var_raw]; unfold shc; rewrite El; apply Nat.ltb_lt in Hi; rewrite Hi; reflexivity. }
  all: assert (Hr : outer (ext_depth (main x)) (var_raw v)) by (unfold outer; intros; first [lia|congruence]).
  all: pose proof (napply_of_rapply _ _ _ (rapply_wkext (T := term) e (down (ext_depth (main x)) (var_raw v)))) as Ew.
  all: assert (H : Is_true_s (wf_var L (up (ext_depth (main x)) (shc (ext_depth e) 0 (down (ext_depth (main x)) (var_raw v))))))
      by (apply Is_true_s_intro; rewrite (up_shc_down _ _ _ Hr);
          pose proof (Is_true_s_elim (var_ok v)) as W; rewrite (ext_depth_K (main x)) in W;
          pose proof (shc_wf (ext_depth e) N K (ext_depth (main x)) (var_raw v) (ext_depth_K e) W) as Hw;
          rewrite <- (ext_depth_L (main x)) in Hw; exact Hw).
  all: rewrite (apply_var (wkext e) x v _ H Hr Ew).
  all: f_equal; apply var_eq; cbn [var_raw]; exact (up_shc_down _ _ _ Hr).
Qed.

Lemma apply_natural {N M K L} (a : adj term N M) (d : descent (refocus Bo N) M K L) v :
  apply a K L d v = wk d L (apply a _ _ (dof (B := Bo) (main d)) v).
Proof. rewrite !(apply_gapply0 a top_HL (top_aok a)); apply gapply0_natural. Qed.

(** As a natural morphism. *)
Lemma gapply0_wkm x Kx Mx s L0 HL Hx K L (d : descent (refocus Bo Kx) L0 K L) v :
  gapply0 x Kx Mx s L0 HL Hx K L d v
  = wkm Bo (fun k l e v => gapply0 x Kx Mx s L0 HL Hx _ _ (dof e) v) K L d v.
Proof. apply gapply0_natural. Qed.


(** *** Identity *)

Lemma apply_identity {N K L} (x : descent (refocus Bo N) N K L) v :
  apply identity K L x v = unit_m na nb F tv (B := refocus Bo N) K L x v.
Proof.
  unfold unit_m; set (e := main x).
  rewrite (apply_gapply0 identity top_HL (top_aok identity)).
  destruct (option_cases (v_label (var_raw v))) as [[y El]|El];
    [|destruct (lt_dec (v_index (var_raw v)) (ext_depth e)) as [Hi|Hi]].
  2: { rewrite (gapply0_inner _ _ _ _ _ _ _ x v (W_inner e _ El Hi) El Hi).
       f_equal; apply var_eq; reflexivity. }
  all: assert (Hr : outer (ext_depth e) (var_raw v)) by (unfold outer; intros; first [lia|congruence]).
  all: assert (Hn : napply (radj_n (adj_raw (@identity term N))) (down (ext_depth e) (var_raw v))
                    = inl (down (ext_depth e) (var_raw v))) by apply napply_identity.
  all: assert (H : Is_true_s (wf_var L (up (0 + ext_depth e) (down (ext_depth e) (var_raw v)))))
         by (cbn [Nat.add]; rewrite (up_down _ _ Hr); apply (var_ok (ext_var e v))).
  all: rewrite (gapply0_var _ _ _ _ _ _ _ x v _ H Hr Hn).
  all: f_equal; apply var_eq; cbn; apply up_down, Hr.
Qed.

Theorem subst_identity {N} (t : F @ refocus Bo N) : kl (apply (N := N) identity) here t = t.
Proof.
  rewrite (kp_ext LW (apply identity) (unit_m na nb F tv (B := refocus Bo N)) (fun K L x v => apply_identity x v)).
  exact (kp_unit LW (B := refocus Bo N) here t).
Qed.

(** *** Under a binder of the sort: the lifted adjustment *)

(** A descent rebased under one binder of the sort at the root. *)
Definition dlift {N M K L} (x : descent (refocus Bo (S N)) (S M) K L) : descent (refocus Bo N) M K L :=
  fapp (sfocus (K := refocus Bo N) (L := M)) x.

Lemma main_dlift {N M K L} (x : descent (refocus Bo (S N)) (S M) K L) :
  main (dlift x) = ext_app (ext_under ext_here) (main x).
Proof. unfold dlift; rewrite main_fapp; reflexivity. Qed.

Lemma wk_dlift {N M K L} (x : descent (refocus Bo (S N)) (S M) K L) k u :
  wk (dlift x) k u = wk x k u.
Proof. unfold dlift; rewrite wk_fapp; f_equal; apply (proj1 WF). Qed.

Lemma apply_lift_rebase {N M K L} (a : adj term N M) (x : descent (refocus Bo (S N)) (S M) K L) v :
  apply a K L (dlift x) v = apply (lift a) K L x v.
Proof.
  exact (multi (@gtop_lift_rebase term (scopes na nb) nat) pres_ext (fun N M K L x => dlift x)
           (fun N M K L x => main_dlift x) (fun N M K L x u m => wk_dlift x _ _) a x v).
Qed.

Theorem kl_apply_lift {N M K L} (a : adj term N M) (x : descent (refocus Bo (S N)) (S M) K L) t :
  kl (apply a) (dlift x) t = kl (apply (lift a)) x t.
Proof.
  unfold dlift; rewrite <- (kp_rebase LW).
  apply (kp_ext LW); intros K' L' x' v; unfold rebase_m.
  exact (apply_lift_rebase a x' v).
Qed.

(** *** Along a step under no binder: nothing changes *)

Lemma apply_shere {N M K L} (a : adj term N M) (x : descent (refocus Bo N) M K L) v :
  apply a K L (fapp shere x) v = apply a K L x v.
Proof.
  assert (Em : main (fapp (shere (B := refocus Bo N) (M := M)) x) = main x)
    by (rewrite main_fapp; exact (ext_app_here_l (main x))).
  rewrite (apply_natural a (fapp _ x) v), (apply_natural a x v), wk_fapp, Em.
  f_equal; cbn [wk_with]; apply (proj1 WF).
Qed.

Theorem kl_apply_shere {N M K L} (a : adj term N M) (x : descent (refocus Bo N) M K L) t :
  kl (apply a) (fapp shere x) t = kl (apply a) x t.
Proof.
  rewrite <- (kp_rebase LW); apply (kp_ext LW); intros K' L' x' v; unfold rebase_m.
  exact (apply_shere a x' v).
Qed.

(** *** Composition *)

Ltac sqa := apply Is_true_s_intro.

(** [lia] over a depth and a scope that appears in its type: both
    generalised first. *)
Ltac glia x := lazymatch type of x with step _ _ _ _ _ ?L => generalize (ext_depth (main x)); generalize L; intros; lia end.

(** [a] along the sort's own binders. *)
Definition ha {M P'} (a : adj term M P') : forall k l, ext M P' k l -> var k -> F @ refocus Bo l :=
  fun k l e v => apply a _ _ (dof (B := Bo) e) v.

Lemma apply_wkm {M P'} (a : adj term M P') K L (x : descent (refocus Bo M) P' K L) v :
  apply a K L x v = wkm Bo (ha a) K L x v.
Proof. apply apply_natural. Qed.

Lemma ha_inner {M P' k l} (a : adj term M P') (e : ext M P' k l) v H :
  v_label (var_raw v) = None -> v_index (var_raw v) < ext_depth e -> ha a k l e v = tv (refocus Bo l) (mk_var (var_raw v) H).
Proof.
  intros El Hi; assert (Hi' : v_index (var_raw v) < ext_depth (main (dof (B := Bo) e))) by (rewrite depth_dof; exact Hi).
  exact (apply_inner a (dof (B := Bo) e) v H El Hi').
Qed.

Lemma ha_var {M P' k l} (a : adj term M P') (e : ext M P' k l) v z H :
  outer (ext_depth e) (var_raw v) -> napply (radj_n (adj_raw a)) (down (ext_depth e) (var_raw v)) = inl z ->
  ha a k l e v = tv (refocus Bo l) (mk_var (up (ext_depth e) z) H).
Proof.
  intros Hr E; pose proof (depth_dof (B := Bo) e) as D; unfold ha.
  assert (H' : Is_true_s (wf_var l (up (ext_depth (main (dof (B := Bo) e))) z))) by (rewrite D; exact H).
  rewrite (apply_var a (dof (B := Bo) e) v z H') by (rewrite D; assumption).
  f_equal; apply var_eq; exact (f_equal (fun q => up q z) D).
Qed.

Lemma ha_pay {M P' k l} (a : adj term M P') (e : ext M P' k l) v u ρ HL' Hρ :
  outer (ext_depth e) (var_raw v) -> napply (radj_n (adj_raw a)) (down (ext_depth e) (var_raw v)) = inr (u, ρ) ->
  ha a k l e v = kl (gapply0 ρ (projT1 u) P' (ext_depth e) l HL' Hρ) here (projT2 u).
Proof.
  intros Hr E; pose proof (depth_dof (B := Bo) e) as D; unfold ha.
  assert (HL2 : Is_true_s (Nat.eqb l (ext_depth (main (dof (B := Bo) e)) + P'))) by (rewrite D; exact HL').
  rewrite (apply_pay a (dof (B := Bo) e) v u ρ HL2 Hρ) by (rewrite D; assumption).
  refine (eq_trans (proj1 WF _ _ _ _) _); exact (kl_gapply0_s_eq ρ (projT1 u) P' _ _ l HL2 HL' Hρ D (projT2 u)).
Qed.

(** Substituting with [a] after applying an adjustment [ρ] to a payload
    term is applying [a ∘ ρ]: [a] at the root, rebased by [e']. *)
Lemma gapply0_compose n :
  forall ρ, nnest ρ < n ->
  forall Kx M P' Mid L (a : adj term M P') (e' : ext M P' Mid L) HL1 Hx1 HL2 Hx2 (u : F @ refocus Bo Kx),
  kl (wkm Bo (rebase1 e' (ha a))) here (kl (gapply0 ρ Kx M (ext_depth e') Mid HL1 Hx1) here u)
  = kl (gapply0 (Compose.compose (radj_n (adj_raw a)) ρ) Kx P' (ext_depth e') L HL2 Hx2) here u.
Proof.
  induction n as [|n IH]; intros ρ Hdep Kx M P' Mid L a e' HL1 Hx1 HL2 Hx2 u; [lia|].
  set (d := ext_depth e') in *.
  set (ρ'' := Compose.compose (radj_n (adj_raw a)) ρ) in *.
  set (g := wkm Bo (rebase1 e' (ha a))).
  set (f := gapply0 ρ Kx M d Mid HL1 Hx1).
  refine (eq_trans (eq_sym (kp_assoc LW (B := refocus Bo Kx) (M := L) Mid g f here u)) _).
  apply (kp_ext LW); intros K2 L2 x2 w; unfold comp_m.
  pose proof (Is_true_s_elim Hx1) as Hx1b; pose proof (Is_true_s_elim Hx2) as Hx2b.
  pose proof (depth_fleft Mid x2) as DL; pose proof (depth_fright Mid x2) as DR.
  set (el := fleft Mid x2) in *; set (er := fright Mid x2) in *.
  assert (DA : ext_depth (ext_app e' (main er)) = ext_depth (main x2) + d)
    by (rewrite ext_depth_app; exact (f_equal (fun z => z + d) DR)).
  destruct (option_cases (v_label (var_raw w))) as [[y El]|El]
    ; [|destruct (lt_dec (v_index (var_raw w)) (ext_depth (main x2))) as [Hb|Hb]].
  2: { assert (Hbl : v_index (var_raw w) < ext_depth (main el)) by lia.
       pose proof (W_inner (main el) _ El Hbl) as H1.
       unfold f; rewrite (gapply0_inner _ _ _ _ _ _ _ el w H1 El Hbl), (s_var _ _ _ _ _ LW).
       unfold g, wkm_with, rebase1; match goal with |- context [ha _ _ _ ?e ?v] => set (e3 := e); set (v3 := v) end; assert (DA3 : ext_depth e3 = ext_depth (main x2) + d) by exact DA.
       assert (Hi : v_index (var_raw w) < ext_depth e3) by lia.
       rewrite (ha_inner a e3 v3 (W_inner e3 _ El Hi) El Hi).
       rewrite (wk_var er L2).
       rewrite (gapply0_inner _ _ _ _ _ _ _ x2 w (W_inner (main x2) _ El Hb) El Hb).
       f_equal; apply var_eq; reflexivity. }
  all: assert (Hout : outer (ext_depth (main x2)) (var_raw w)) by (unfold outer; intros; first [lia|congruence]).
  all: assert (Houtl : outer (ext_depth (main el)) (var_raw w)) by (rewrite DL; exact Hout).
  all: pose proof (outer_down_wf (main x2) w Hout) as Hv'.
  all: set (w0 := down (ext_depth (main x2)) (var_raw w)) in *.
  all: assert (Ew0 : down (ext_depth (main el)) (var_raw w) = w0) by (unfold w0; rewrite DL; reflexivity).
  all: pose proof (napply_ncompose (adj_raw a) ρ w0 (aok_wf _ _ _ Hx1b)) as Hc; fold ρ'' in Hc.
  all: destruct (napply ρ w0) as [w'|[u3 ρ3]] eqn:E.
  (* a variable of the payload *)
  1,3: assert (E' : napply ρ (down (ext_depth (main el)) (var_raw w)) = inl w') by (rewrite Ew0; exact E);
    assert (H1 : Is_true_s (wf_var (fmid Mid x2) (up (d + ext_depth (main el)) w')))
      by (sqa; apply (pay_var_wf ρ Kx M d Mid (main el) w0 w' Hx1b);
          [apply Nat.eqb_eq, Is_true_s_elim, HL1|exact Hv'|exact E]);
    unfold f; rewrite (gapply0_var _ _ _ _ _ _ _ el w w' H1 Houtl E'), (s_var _ _ _ _ _ LW);
    unfold g, wkm_with, rebase1; match goal with |- context [ha _ _ _ ?e ?v] => set (e3 := e); set (v3 := v) end; assert (DA3 : ext_depth e3 = ext_depth (main x2) + d) by exact DA;
    assert (Hr : outer (ext_depth e3) (var_raw v3))
      by (change (outer (ext_depth e3) (up (d + ext_depth (main el)) w')); rewrite DA3, DL, Nat.add_comm; apply outer_up);
    assert (Hdn : down (ext_depth e3) (var_raw v3) = w')
      by (change (down (ext_depth e3) (up (d + ext_depth (main el)) w') = w'); rewrite DA3, DL, Nat.add_comm; apply down_up);
    assert (Hw' : wf_var M w' = true)
      by (pose proof (res_wf Kx M ρ w0 Hx1b Hv') as X; rewrite E in X; exact X);
    destruct (napply (radj_n (adj_raw a)) w') as [z|[u2 ρ2]] eqn:E2;
    [ assert (E2' : napply (radj_n (adj_raw a)) (down (ext_depth e3) (var_raw v3)) = inl z)
        by (rewrite Hdn; exact E2);
      assert (H2 : Is_true_s (wf_var L2 (up (ext_depth e3) z)))
        by (sqa; apply (top_var_wf a e3 w' z Hw' E2));
      rewrite (ha_var a e3 v3 z H2 Hr E2'), (wk_var er L2);
      assert (H3 : Is_true_s (wf_var L2 (up (d + ext_depth (main x2)) z))) by (rewrite DA3, Nat.add_comm in H2; exact H2);
      rewrite (gapply0_var _ _ _ _ _ _ _ x2 w z H3 Hout Hc);
      f_equal; apply var_eq; exact (f_equal (fun q => up q z) (eq_trans DA3 (Nat.add_comm _ _)))
    | assert (E2' : napply (radj_n (adj_raw a)) (down (ext_depth e3) (var_raw v3)) = inr (u2, ρ2))
        by (rewrite Hdn; exact E2);
      assert (Hρ2 : aok (projT1 u2) P' ρ2 = true) by (apply (top_payload_ok a w' u2 ρ2 Hw' E2));
      rewrite (ha_pay a e3 v3 u2 ρ2 (W_tHL e3) (Is_true_s_intro Hρ2) Hr E2');
      rewrite (wk_fright Mid x2);
      assert (HL3 : Is_true_s (Nat.eqb L2 ((d + ext_depth (main x2)) + P')))
        by (sqa; apply Nat.eqb_eq; assert (XL : L2 = ext_depth (main x2) + L) by exact (ext_depth_L (main x2)); apply Is_true_s_elim, Nat.eqb_eq in HL2; revert XL HL2; glia x2);
      rewrite (gapply0_pay _ _ _ _ _ _ _ x2 w u2 ρ2 HL3 (Is_true_s_intro Hρ2) Hout Hc);
      f_equal; apply kl_gapply0_s_eq; rewrite DA3; lia ].
  (* a nested payload *)
  all: assert (E' : napply ρ (down (ext_depth (main el)) (var_raw w)) = inr (u3, ρ3)) by (rewrite Ew0; exact E).
  all: pose proof (napply_depth_aok _ _ _ w0 _ _ Hx1b E) as Hd3.
  all: assert (Hρ3 : aok (projT1 u3) M ρ3 = true) by (apply (pay_payload_ok ρ Kx M w0 u3 ρ3 Hx1b Hv' E)).
  all: assert (Hρ3' : aok (projT1 u3) P' (Compose.compose (radj_n (adj_raw a)) ρ3) = true)
         by (apply (pay_payload_ok ρ'' Kx P' w0 u3 _ Hx2b Hv' Hc)).
  all: assert (HLa : Is_true_s (Nat.eqb (fmid Mid x2) ((d + ext_depth (main el)) + M))) by (apply (W_HL M d (main el) HL1)).
  all: unfold f; rewrite (gapply0_pay _ _ _ _ _ _ _ el w u3 ρ3 HLa (Is_true_s_intro Hρ3) Houtl E').
  all: rewrite (wk_fleft Mid x2), <- (wk_fright Mid x2); fold er.
  all: unfold g; rewrite (kl_wk (rebase1 e' (ha a)) er).
  all: assert (HLb : Is_true_s (Nat.eqb (fmid Mid x2) (ext_depth (ext_app e' (main er)) + M)))
         by (sqa; apply Is_true_s_elim, Nat.eqb_eq in HLa; apply Nat.eqb_eq; lia).
  all: rewrite (kl_gapply0_s_eq ρ3 _ M (d + ext_depth (main el)) (ext_depth (ext_app e' (main er))) (fmid Mid x2) HLa HLb _ ltac:(lia)).
  all: assert (HL3 : Is_true_s (Nat.eqb L2 ((d + ext_depth (main x2)) + P')))
         by (sqa; apply Nat.eqb_eq; assert (XL : L2 = ext_depth (main x2) + L) by exact (ext_depth_L (main x2)); apply Is_true_s_elim, Nat.eqb_eq in HL2; revert XL HL2; glia x2).
  all: rewrite (gapply0_pay _ _ _ _ _ _ _ x2 w u3 _ HL3 (Is_true_s_intro Hρ3') Hout Hc).
  all: rewrite (wk_fright Mid x2); f_equal.
  all: assert (HL4 : Is_true_s (Nat.eqb L2 (ext_depth (ext_app e' (main er)) + P')))
         by (sqa; apply Is_true_s_elim, Nat.eqb_eq in HL3; apply Nat.eqb_eq; lia).
  all: assert (Eq4 : ext_depth (ext_app e' (main er)) = d + ext_depth (main x2)) by lia.
  all: assert (Hn3 : nnest ρ3 < n) by lia.
  all: refine (eq_trans _ (kl_gapply0_s_eq (Compose.compose (radj_n (adj_raw a)) ρ3) (projT1 u3) P' _ _ L2 HL4 HL3 (Is_true_s_intro Hρ3') Eq4 (projT2 u3))).
  all: refine (eq_trans _ (IH ρ3 Hn3 (projT1 u3) M P' (fmid Mid x2) L2 a (ext_app e' (main er)) HLb (Is_true_s_intro Hρ3) HL4 (Is_true_s_intro Hρ3') (projT2 u3))).
  all: apply (kp_ext LW); intros K4 L4 x4 v4; unfold wkm_with, rebase1; rewrite ext_app_assoc; reflexivity.
Qed.

Lemma apply_compose {N M P'} (a : adj term M P') (b : adj term N M) {K L} (x : descent (refocus Bo N) P' K L) v :
  comp_m na nb F skleisli (B := refocus Bo N) (M := P') M (apply a) (apply b) K L x v = apply (compose a b) K L x v.
Proof.
  unfold comp_m.
  pose proof (depth_fleft M x) as DL; pose proof (depth_fright M x) as DR.
  set (d := ext_depth (main x)) in *.
  set (el := fleft M x) in *; set (er := fright M x) in *.
  destruct (option_cases (v_label (var_raw v))) as [[y El]|El];
    [|destruct (lt_dec (v_index (var_raw v)) d) as [Hi|Hi]].
  2: { assert (Hi1 : v_index (var_raw v) < ext_depth (main el)) by lia.
       pose proof (W_inner (main el) _ El Hi1) as H0.
       rewrite (apply_inner b el v H0 El Hi1), (s_var _ _ _ _ _ LW).
       assert (Hi2 : v_index (var_raw v) < ext_depth (main er)) by lia.
       match goal with |- context [apply _ ?K' ?L' er ?q] => rewrite (apply_inner (K := K') (L := L') a er q (W_inner (main er) _ El Hi2) El Hi2) end.
       rewrite (apply_inner (compose a b) x v (W_inner (main x) _ El Hi) El Hi).
       f_equal; apply var_eq; reflexivity. }
  all: assert (Hr : outer d (var_raw v)) by (unfold outer; intros; first [lia|congruence]).
  all: assert (Hrl : outer (ext_depth (main el)) (var_raw v)) by (rewrite DL; exact Hr).
  all: pose proof (napply_rcompose (adj_raw a) (adj_raw b) (down d (var_raw v))) as Hc.
  all: pose proof (outer_down_wf (main x) v Hr) as Hv'; fold d in Hv'.
  all: destruct (napply (radj_n (adj_raw b)) (down d (var_raw v))) as [w|[u ρ]] eqn:E.
  (* [b] gives a variable *)
  1,3: assert (E' : napply (radj_n (adj_raw b)) (down (ext_depth (main el)) (var_raw v)) = inl w) by (rewrite DL; exact E);
    assert (H1 : Is_true_s (wf_var (fmid M x) (up (ext_depth (main el)) w)))
      by (apply Is_true_s_intro, (top_var_wf b (main el) (down d (var_raw v)) w); [exact Hv'|exact E]);
    rewrite (apply_var b el v w H1 Hrl E'), (s_var _ _ _ _ _ LW);
    lazymatch goal with |- ?l = _ => match l with context [apply _ ?K' ?L' _ ?q] => set (wv := q); set (Ka := K') end end;
    assert (Hr2 : outer (ext_depth (main er)) (var_raw wv))
      by (change (outer (ext_depth (main er)) (up (ext_depth (main el)) w)); rewrite DL, DR; apply outer_up);
    assert (Hdn : down (ext_depth (main er)) (var_raw wv) = w)
      by (change (down (ext_depth (main er)) (up (ext_depth (main el)) w) = w); rewrite DL, DR; apply down_up);
    assert (Hw : wf_var M w = true)
      by (pose proof (res_wf N M _ (down d (var_raw v)) (Is_true_s_elim (top_aok b)) Hv') as X; cbv beta in X; rewrite E in X; exact X);
    destruct (napply (radj_n (adj_raw a)) w) as [z|[u2 ρ2]] eqn:E2;
    [ assert (E2' : napply (radj_n (adj_raw a)) (down (ext_depth (main er)) (var_raw wv)) = inl z) by (rewrite Hdn; exact E2);
      assert (H2 : Is_true_s (wf_var L (up (ext_depth (main er)) z)))
        by (apply Is_true_s_intro, (top_var_wf a (main er) w z Hw E2));
      rewrite (apply_var (K := Ka) a er wv z H2 Hr2 E2');
      assert (H3 : Is_true_s (wf_var L (up d z))) by (rewrite DR in H2; exact H2);
      rewrite (apply_var (compose a b) x v z H3 Hr) by (cbn [adj_raw compose]; fold d; exact Hc);
      f_equal; apply var_eq; exact (f_equal (fun q => up q z) DR)
    | assert (E2' : napply (radj_n (adj_raw a)) (down (ext_depth (main er)) (var_raw wv)) = inr (u2, ρ2)) by (rewrite Hdn; exact E2);
      pose proof (top_payload_ok a w u2 ρ2 Hw E2) as Hρ2;
      rewrite (apply_pay (K := Ka) a er wv u2 ρ2 (W_tHL (main er)) (Is_true_s_intro Hρ2) Hr2 E2');
      rewrite (apply_pay (compose a b) x v u2 ρ2 (W_tHL (main x)) (Is_true_s_intro Hρ2) Hr)
        by (cbn [adj_raw compose]; fold d; exact Hc);
      rewrite (wk_fright M x); f_equal; exact (kl_gapply0_s_eq ρ2 (projT1 u2) P' _ _ L _ _ (Is_true_s_intro Hρ2) DR (projT2 u2)) ].
  (* [b] gives a payload *)
  all: assert (E' : napply (radj_n (adj_raw b)) (down (ext_depth (main el)) (var_raw v)) = inr (u, ρ)) by (rewrite DL; exact E).
  all: pose proof (top_payload_ok b _ u ρ Hv' E) as Hρ.
  all: rewrite (apply_pay b el v u ρ (W_tHL (main el)) (Is_true_s_intro Hρ) Hrl E').
  all: assert (Hρ' : aok (projT1 u) P' (Compose.compose (radj_n (adj_raw a)) ρ) = true)
         by (apply (top_payload_ok (compose a b) (down d (var_raw v)) u);
             [exact Hv'|cbn [adj_raw compose]; fold d; rewrite Hc; reflexivity]).
  all: rewrite (apply_pay (compose a b) x v u _ (W_tHL (main x)) (Is_true_s_intro Hρ') Hr)
         by (cbn [adj_raw compose]; fold d; rewrite Hc; reflexivity).
  all: rewrite (wk_fleft M x), <- (wk_fright M x); fold er.
  all: rewrite (kp_ext LW (apply a) (wkm Bo (ha a)) (apply_wkm a) er).
  all: rewrite (kl_wk (ha a) er), (wk_fright M x); f_equal.
  all: assert (HL1 : Is_true_s (Nat.eqb (fmid M x) (ext_depth (main er) + M)))
         by (apply Is_true_s_intro, Nat.eqb_eq; rewrite DR, <- DL; exact (ext_depth_L (main el))).
  all: rewrite (kl_gapply0_s_eq ρ _ M (ext_depth (main el)) (ext_depth (main er)) (fmid M x) (W_tHL (main el)) HL1 _ ltac:(lia)).
  all: assert (HL2 : Is_true_s (Nat.eqb L (ext_depth (main er) + P')))
         by (apply Is_true_s_intro, Nat.eqb_eq; rewrite DR; exact (ext_depth_L (main x))).
  all: rewrite (kl_gapply0_s_eq _ _ P' d (ext_depth (main er)) L (W_tHL (main x)) HL2 _ ltac:(lia)).
  all: apply (gapply0_compose (S (nnest ρ))); lia.
Qed.

Theorem subst_compose {N M P'} (a : adj term M P') (b : adj term N M) (t : F @ refocus Bo N) :
  kl (apply a) here (kl (apply b) here t) = kl (apply (compose a b)) here t.
Proof.
  refine (eq_trans (eq_sym (kp_assoc LW (B := refocus Bo N) (M := P') M (apply a) (apply b) here t)) _).
  apply (kp_ext LW); intros; apply apply_compose.
Qed.


(** *** Related results give the same substitution ([names]'s law) *)

Definition sub0 : forall N M, adj term N M -> F @ refocus Bo N -> F @ refocus Bo M :=
  fun N M a t => kl (apply a) here t.

Local Notation tvb := (svar_at Bo).

(** A result read at the output scope [M], used under [d] binders, at
    the root. *)
Definition rvn (M : nat) (r : result) (d L : nat) (HL : Is_true_s (Nat.eqb L (d + M))) (t : F @ refocus Bo L) : Prop :=
  match r with
  | inl w => exists H : wf_var L (up d w) = true, t = tv (refocus Bo L) (mk_var (up d w) (Is_true_s_intro H))
  | inr (u, ρ) => exists Hρ : aok (projT1 u) M ρ = true,
      t = kl (gapply0 ρ (projT1 u) M d L HL (Is_true_s_intro Hρ)) here (projT2 u)
  end.

Definition rv (M : nat) (r : rresult P) := rvn M (lower r).

(** [kp_ext] at the root, at the type a result is read at. *)
Lemma kl_ext_root {k l} (f g : morph na nb F (refocus Bo k) l) (E : forall K L x v, f K L x v = g K L x v) t :
  @eq (F @ refocus Bo l) (kl f here t) (kl g here t).
Proof. exact (kp_ext LW f g E here t). Qed.

Lemma rvn_det M r d L HL HL' t t' : rvn M r d L HL t -> rvn M r d L HL' t' -> t = t'.
Proof. unfold rvn; destruct r as [w|[u ρ]]; intros [H1 ->] [H2 ->]; reflexivity. Qed.

Lemma rvn_cast M r d d' L HL HL' t : d = d' -> rvn M r d L HL t -> rvn M r d' L HL' t.
Proof. intros <-; exact (fun H => H). Qed.

Lemma rvn_conv M r d L HL t t' : t = t' -> rvn M r d L HL t -> rvn M r d L HL t'.
Proof. intros <-; exact (fun H => H). Qed.

Lemma rvn_arg M (W : nadj) a b d L HL t : a = b -> rvn M (napply W a) d L HL t -> rvn M (napply W b) d L HL t.
Proof. intros <-; exact (fun H => H). Qed.

Lemma inner_or_outer d rv : (v_label rv = None /\ v_index rv < d) \/ outer d rv.
Proof.
  destruct rv as [[y|] i]; unfold outer; cbn; [right; discriminate|].
  destruct (lt_dec i d); [left; auto|right; intros _; lia].
Qed.

(** What [gapply0] gives along the sort's own binders [e], on an input
    outside them. *)
Lemma rvn_gapply0 x Kx Mx s L0 HL Hx {k l} (e : ext Kx L0 k l) v HL' :
  outer (ext_depth e) (var_raw v) ->
  rvn Mx (napply x (down (ext_depth e) (var_raw v))) (s + ext_depth e) l HL' (gapply0 x Kx Mx s L0 HL Hx _ _ (dof (B := Bo) e) v).
Proof.
  intros Hout; pose proof (depth_dof (B := Bo) e) as D.
  assert (Hout' : outer (ext_depth (main (dof (B := Bo) e))) (var_raw v)) by (rewrite D; exact Hout).
  pose proof (Is_true_s_elim Hx) as Hx0.
  pose proof (outer_down_wf e v Hout) as Hv'.
  unfold rvn; destruct (napply x _) as [w|[u ρ]] eqn:E; assert (E' := E); rewrite <- D in E'.
  - pose proof (pay_var_wf x Kx Mx s L0 e _ w Hx0 (proj1 (Nat.eqb_eq _ _) (Is_true_s_elim HL)) Hv' E) as Hw.
    exists Hw.
    assert (H' : Is_true_s (wf_var l (up (s + ext_depth (main (dof (B := Bo) e))) w))) by (rewrite D; exact (Is_true_s_intro Hw)).
    rewrite (gapply0_var x Kx Mx s L0 HL Hx (dof (B := Bo) e) v w H' Hout' E').
    f_equal; apply var_eq; exact (f_equal (fun q => up (s + q) w) D).
  - pose proof (pay_payload_ok x Kx Mx _ u ρ Hx0 Hv' E) as Hρ; exists Hρ.
    assert (HL2 : Is_true_s (Nat.eqb l ((s + ext_depth (main (dof (B := Bo) e))) + Mx))) by (rewrite D; exact HL').
    rewrite (gapply0_pay x Kx Mx s L0 HL Hx (dof (B := Bo) e) v u ρ HL2 (Is_true_s_intro Hρ) Hout' E').
    refine (eq_trans (proj1 WF _ _ _ _) _).
    exact (kl_gapply0_s_eq ρ (projT1 u) Mx _ _ l HL2 HL' (Is_true_s_intro Hρ) (f_equal (fun q => s + q) D) (projT2 u)).
Qed.

(** The same along a descent's own binders, stated over the descent. *)
Lemma rvn_gapply0_main x Kx Mx s L0 HL Hx {K L} (d : descent (refocus Bo Kx) L0 K L) v HL' :
  outer (ext_depth (main d)) (var_raw v) ->
  rvn Mx (napply x (down (ext_depth (main d)) (var_raw v))) (s + ext_depth (main d)) L HL'
    (gapply0 x Kx Mx s L0 HL Hx _ _ (dof (B := Bo) (main d)) v).
Proof. exact (rvn_gapply0 x Kx Mx s L0 HL Hx (main d) v HL'). Qed.

Lemma rvn_gapply0d x Kx Mx s L0 HL Hx {k l} (e : ext Kx L0 k l) v dd (Ed : ext_depth e = dd) HL' :
  outer dd (var_raw v) ->
  rvn Mx (napply x (down dd (var_raw v))) (s + dd) l HL' (gapply0 x Kx Mx s L0 HL Hx _ _ (dof (B := Bo) e) v).
Proof. intros; subst dd; apply rvn_gapply0; assumption. Qed.

(** A morphism along the sort's own binders that sends the variables
    outside [s] binders where [W] does, used under [d0] binders. *)
Definition hrel (W : nadj) (M s d0 : nat) {m L1} (h : forall k l, ext m L1 k l -> var k -> F @ refocus Bo l) : Prop :=
  forall k l (e : ext m L1 k l) v,
    (v_label (var_raw v) = None -> v_index (var_raw v) < s + ext_depth e ->
       exists H : wf_var l (var_raw v) = true, h k l e v = tv (refocus Bo l) (mk_var (var_raw v) (Is_true_s_intro H)))
    /\ (outer (s + ext_depth e) (var_raw v) -> forall HL,
          rvn M (napply W (down (s + ext_depth e) (var_raw v))) (d0 + ext_depth e) l HL (h k l e v)).

Lemma hrel_gapply0 W Mid Mout d0 L1 HL1 Hw :
  hrel W Mout 0 d0 (fun k l e v => gapply0 W Mid Mout d0 L1 HL1 Hw _ _ (dof (B := Bo) e) v).
Proof.
  intros k l e v; split.
  - intros Hl Hi; pose proof (W_inner e _ Hl Hi) as H.
    exists (Is_true_s_elim H).
    assert (Hi' : v_index (var_raw v) < ext_depth (main (dof (B := Bo) e))) by (rewrite depth_dof; exact Hi).
    exact (gapply0_inner W Mid Mout d0 L1 HL1 Hw (dof (B := Bo) e) v _ Hl Hi').
  - intros Hout HL; apply (rvn_gapply0 W Mid Mout d0 L1 HL1 Hw e v HL Hout).
Qed.

Lemma hrel_rebase W M s d0 {m L1 k0 l0} (e0 : ext m L1 k0 l0) h :
  hrel W M s d0 h -> hrel W M (s + ext_depth e0) (d0 + ext_depth e0) (rebase1 e0 h).
Proof.
  intros Hh k l e v; destruct (Hh k l (ext_app e0 e) v) as [H1 H2].
  rewrite ext_depth_app in H1, H2; unfold rebase1; split.
  - intros Hl Hi; apply H1; [exact Hl|lia].
  - intros Hout HL.
    assert (E1 : s + (ext_depth e + ext_depth e0) = s + ext_depth e0 + ext_depth e) by lia.
    assert (E2 : d0 + (ext_depth e + ext_depth e0) = d0 + ext_depth e0 + ext_depth e) by lia.
    assert (HL2 : Is_true_s (Nat.eqb l ((d0 + (ext_depth e + ext_depth e0)) + M)))
      by (apply Is_true_s_intro, Nat.eqb_eq; apply Is_true_s_elim, Nat.eqb_eq in HL; lia).
    rewrite <- E1 in Hout |- *.
    exact (rvn_cast _ _ _ _ l HL2 HL _ E2 (H2 Hout HL2)).
Qed.

(** Substituting with a morphism that sends the variables where [W] does
    after applying [y] to a payload term is applying [W ∘ y]. *)
Lemma comp_gapply (W : radj P) M n : forall y, nnest y < n ->
  forall Kx Mid s m HLm Hy d0 L1 HL1 Hz (h : forall k l, ext m L1 k l -> var k -> F @ refocus Bo l),
  hrel (radj_n W) M s d0 h ->
  forall u : F @ refocus Bo Kx,
  kl (wkm Bo h) here (kl (gapply0 y Kx Mid s m HLm Hy) here u)
  = kl (gapply0 (Compose.compose (radj_n W) y) Kx M d0 L1 HL1 Hz) here u.
Proof.
  induction n as [|n IH]; intros y Hn Kx Mid s m HLm Hy d0 L1 HL1 Hz h Hh u; [lia|].
  refine (eq_trans (eq_sym (kp_assoc LW (B := refocus Bo Kx) (M := L1) m (wkm Bo h) (gapply0 y Kx Mid s m HLm Hy) here u)) _).
  apply (kp_ext LW); intros K L x v; unfold comp_m.
  pose proof (depth_fleft m x) as DL; pose proof (depth_fright m x) as DR.
  set (el := fleft m x) in *; set (er := fright m x) in *.
  pose proof (Is_true_s_elim Hy) as Hy0; pose proof (Is_true_s_elim Hz) as Hz0.
  assert (Hwy : nwf y) by apply (aok_wf _ _ _ Hy0).
  destruct (inner_or_outer (ext_depth (main x)) (var_raw v)) as [[El Hi]|Hr].
  { assert (Hi1 : v_index (var_raw v) < ext_depth (main el)) by lia.
    pose proof (W_inner (main el) _ El Hi1) as H0.
    rewrite (gapply0_inner _ _ _ _ _ _ _ el v H0 El Hi1), (s_var _ _ _ _ _ LW).
    unfold wkm_with.
    match goal with |- context [h ?k ?l ?e ?q] =>
      destruct (proj1 (Hh k l e q) El ltac:(change (v_index (var_raw v) < s + ext_depth (main er)); rewrite DR; lia)) as [H3 ->] end.
    rewrite (wk_var er L).
    rewrite (gapply0_inner _ _ _ _ _ _ _ x v (W_inner (main x) _ El Hi) El Hi).
    f_equal; apply var_eq; reflexivity. }
  assert (Hrl : outer (ext_depth (main el)) (var_raw v)) by (rewrite DL; exact Hr).
  pose proof (W_HL M d0 (main x) HL1) as HLR.
  rewrite (gapply0_natural (Compose.compose (radj_n W) y) Kx M d0 L1 HL1 Hz x v).
  assert (HLl : Is_true_s (Nat.eqb (fmid m x) ((s + ext_depth (main x)) + Mid)))
    by (rewrite <- DL; exact (W_HL Mid s (main el) HLm)).
  rewrite (gapply0_natural y Kx Mid s m HLm Hy el v).
  pose proof (rvn_gapply0d _ _ _ _ _ HLm Hy (main el) v (ext_depth (main x)) DL HLl Hr) as RL0.
  match goal with |- context [gapply0 y Kx Mid s m HLm Hy ?K' ?L' ?d v] =>
    pose proof (rvn_conv _ _ _ _ _ _ (gapply0 y Kx Mid s m HLm Hy K' L' d v) eq_refl RL0) as RL end; clear RL0.
  pose proof (rvn_gapply0_main _ _ _ _ _ HL1 Hz x v HLR Hr) as RR.
  rewrite napply_ncompose in RR by exact Hwy.
  destruct (napply y (down (ext_depth (main x)) (var_raw v))) as [w|[u' y']] eqn:E.
  - (* a variable *)
    destruct RL as [H1 RL]; rewrite RL, (wk_var el), (s_var _ _ _ _ _ LW).
    unfold wkm_with.
    match goal with |- context [h ?k ?l ?e ?q] =>
      assert (Hup : outer (s + ext_depth e) (var_raw q))
        by (change (outer (s + ext_depth (main er)) (up (s + ext_depth (main x)) w)); rewrite DR; apply outer_up);
      pose proof (W_HL M d0 e HL1) as HLR';
      pose proof (proj2 (Hh k l e q) Hup HLR') as H3;
      assert (Ew : down (s + ext_depth e) (var_raw q) = w)
        by (change (down (s + ext_depth (main er)) (up (s + ext_depth (main x)) w) = w); rewrite DR; apply down_up);
      pose proof (rvn_arg _ _ _ _ _ _ _ _ Ew H3) as H4;
      rewrite (rvn_det _ _ _ _ _ _ _ _ (rvn_cast _ _ _ (d0 + ext_depth (main x)) _ HLR' HLR _ ltac:(exact (f_equal (Nat.add d0) DR)) H4) RR)
    end.
    rewrite (wk_fright m x); reflexivity.
  - (* a payload *)
    destruct RL as [Hρ' RL]; destruct RR as [Hz' RR].
    rewrite RL, (wk_fleft m x), <- (wk_fright m x); fold er.
    rewrite (kl_wk h er), RR, (wk_fright m x); f_equal.
    pose proof (hrel_rebase _ M s d0 (main er) h Hh) as Hh'; rewrite DR in Hh'.
    exact (IH y' ltac:(pose proof (napply_depth_aok _ _ _ _ _ _ Hy0 E); lia) (projT1 u') Mid (s + ext_depth (main x)) (fmid m x) HLl
             (Is_true_s_intro Hρ') (d0 + ext_depth (main x)) L HLR (Is_true_s_intro Hz') (rebase1 (main er) h) Hh' (projT2 u')).
Qed.

(** ** Related results *)

Definition rv_le (M : nat) (r r' : rresult P) : Prop :=
  (rwf M r = true -> rwf M r' = true) /\ (forall d L HL t, rv M r d L HL t -> rv M r' d L HL t).

Lemma rv_le_refl M r : rv_le M r r.
Proof. split; auto. Qed.

Lemma rv_le_trans M r r' r'' : rv_le M r r' -> rv_le M r' r'' -> rv_le M r r''.
Proof. intros [W1 V1] [W2 V2]; split; auto. Qed.

Lemma apply_rv {N M} (a a' : adj term N M) :
  (forall v : var N, rv_le M (rapply (adj_raw a) (var_raw v)) (rapply (adj_raw a') (var_raw v))) ->
  forall K L (x : descent (refocus Bo N) M K L) v, apply a K L x v = apply a' K L x v.
Proof.
  intros H K L x v; rewrite (apply_natural a x v), (apply_natural a' x v); f_equal.
  set (e := main x).
  destruct (inner_or_outer (ext_depth e) (var_raw v)) as [[El Hi]|Hr].
  { assert (Hi' : v_index (var_raw v) < ext_depth (main (dof (B := Bo) e))) by (rewrite depth_dof; exact Hi).
    rewrite (apply_inner a (dof (B := Bo) e) v (W_inner e _ El Hi) El Hi'), (apply_inner a' (dof (B := Bo) e) v (W_inner e _ El Hi) El Hi').
    reflexivity. }
  pose proof (outer_down_wf e v Hr) as Hv'.
  pose proof (rvn_conv _ _ _ _ _ _ (apply a _ _ (dof (B := Bo) e) v) eq_refl
                (rvn_gapply0 _ _ _ _ _ top_HL (top_aok a) e v (W_tHL e) Hr)) as R1.
  pose proof (rvn_conv _ _ _ _ _ _ (apply a' _ _ (dof (B := Bo) e) v) eq_refl
                (rvn_gapply0 _ _ _ _ _ top_HL (top_aok a') e v (W_tHL e) Hr)) as R2.
  rewrite <- lower_rapply in R1, R2.
  destruct (H (mk_var (down (ext_depth e) (var_raw v)) (Is_true_s_intro Hv'))) as [_ Hrv].
  exact (rvn_det _ _ _ _ _ _ _ _ (Hrv _ _ _ _ R1) R2).
Qed.

Theorem subst_rv {N M} (a a' : adj term N M) :
  (forall v : var N, rv_le M (rapply (adj_raw a) (var_raw v)) (rapply (adj_raw a') (var_raw v))) ->
  forall t, sub0 N M a t = sub0 N M a' t.
Proof. intros H t; exact (kp_ext LW (apply a) (apply a') (apply_rv a a' H) here t). Qed.

Lemma lawbase_not_inl w r' : ~ lawbase tvb sub0 (inl w) r'.
Proof.
  intros [[K [M [u [c [E _]]]]]|[[K [M [u [c [W [E _]]]]]]|[K [w' [W [E _]]]]]]; discriminate.
Qed.

Lemma drel_inl r r' : drel (lawbase tvb sub0) r r' -> forall w, r = inl w -> r' = inl w.
Proof.
  induction 1 as [r|r r' Hb|u W W' ρ _ _|r r' r'' _ IH1 _ IH2]; intros w E.
  - exact E.
  - subst; destruct (lawbase_not_inl _ _ Hb).
  - discriminate.
  - apply IH2, IH1, E.
Qed.

Lemma rv_le_pay M (W W' : radj P) :
  (forall v, drel (lawbase tvb sub0) (rapply W v) (rapply W' v)) -> (forall v, rv_le M (rapply W v) (rapply W' v)) ->
  forall n ρ u, rdepth ρ < n -> rv_le M (inr (u, rcompose W ρ)) (inr (u, rcompose W' ρ)).
Proof.
  intros HW IHW n; induction n as [|n IH]; intros ρ u Hn; [lia|].
  assert (Wf : rwf M (inr (u, rcompose W ρ)) = true -> rwf M (inr (u, rcompose W' ρ)) = true).
  { change (scoped (projT1 u) M (rcompose W ρ) = true -> scoped (projT1 u) M (rcompose W' ρ) = true).
    intros Hs; apply scoped_spec in Hs as [Ht Hv]; apply scoped_spec; split.
    - intros i Hi; specialize (Ht i Hi); rewrite rapply_compose in Ht |- *.
      destruct (rapply ρ (mk_rvar None i)) as [w|[u' ρ']] eqn:E; [|discriminate].
      exact (drel_inl _ _ (HW w) _ Ht).
    - intros v Hv0; specialize (Hv v Hv0); rewrite rapply_compose in Hv |- *.
      destruct (rapply ρ v) as [w|[u' ρ']] eqn:E; [apply (proj1 (IHW w)), Hv|].
      apply (proj1 (IH ρ' u' ltac:(pose proof (rdepth_payload ρ v u' ρ' E); lia))), Hv. }
  split; [exact Wf|].
  unfold rv, rvn; cbn [lower]; intros d L HL t [Hρ ->].
  assert (Hρ' : aok (projT1 u) M (radj_n (rcompose W' ρ)) = true)
    by (rewrite aok_scoped; apply Wf; change (aok (projT1 u) M (radj_n (rcompose W ρ)) = true) in Hρ;
        rewrite aok_scoped in Hρ; exact Hρ).
  exists Hρ'.
  apply kl_ext_root; intros K' L' x v.
  rewrite (gapply0_natural (radj_n (rcompose W ρ)) (projT1 u) M d L HL (Is_true_s_intro Hρ) x v), (gapply0_natural (radj_n (rcompose W' ρ)) (projT1 u) M d L HL (Is_true_s_intro Hρ') x v); apply (f_equal (wk x L')).
  set (e := main x).
  destruct (inner_or_outer (ext_depth e) (var_raw v)) as [[El Hi]|Hr].
  { assert (Hi' : v_index (var_raw v) < ext_depth (main (dof (B := Bo) e))) by (rewrite depth_dof; exact Hi).
    rewrite !(gapply0_inner _ _ _ _ _ _ _ (dof (B := Bo) e) v (W_inner e _ El Hi) El Hi'); reflexivity. }
  all: pose proof (W_HL M d e HL) as HL2.
  all: pose proof (rvn_gapply0d _ _ _ _ _ HL (Is_true_s_intro Hρ) e v (ext_depth e) eq_refl HL2 Hr) as R1.
  all: pose proof (rvn_gapply0d _ _ _ _ _ HL (Is_true_s_intro Hρ') e v (ext_depth e) eq_refl HL2 Hr) as R2.
  all: rewrite <- lower_rapply, rapply_compose in R1, R2.
  all: destruct (rapply ρ (down (ext_depth e) (var_raw v))) as [w|[u' ρ']] eqn:E.
  1: exact (rvn_det _ _ _ _ _ _ _ _ (proj2 (IHW w) _ _ _ _ R1) R2).
  all: exact (rvn_det _ _ _ _ _ _ _ _
                (proj2 (IH ρ' u' ltac:(pose proof (rdepth_payload ρ _ u' ρ' E); lia)) _ _ _ _ R1) R2).
Qed.

Lemma scoped_unique K M M' (a : radj P) : scoped K M a = true -> scoped K M' a = true -> M = M'.
Proof.
  intros H1 H2; apply scoped_spec in H1 as [T1 _]; apply scoped_spec in H2 as [T2 _].
  specialize (T1 K (le_n K)); specialize (T2 K (le_n K)); rewrite T1 in T2.
  injection T2; lia.
Qed.

Lemma aok_identity M : aok M M (radj_n (@ridentity P)) = true.
Proof. rewrite aok_scoped; apply scoped_identity. Qed.

(** [apply c] at the root, as [gapply0] along the sort's own binders. *)
Lemma sub0_gapply0 {K M} (c : adj term K M) (u : F @ refocus Bo K) :
  sub0 K M c u = kl (gapply0 (radj_n (adj_raw c)) K M 0 M top_HL (top_aok c)) here u.
Proof. reflexivity. Qed.

Lemma matbase_rv M r r' : matbase sub0 r r' -> rv_le M r r'.
Proof.
  intros [K [M' [u [c [-> ->]]]]].
  assert (Hc := adj_scoped c).
  split.
  - change (scoped K M (adj_raw c) = true -> scoped M' M (@ridentity P) = true).
    intros Hs; rewrite (scoped_unique K M' M _ Hc Hs); apply scoped_identity.
  - unfold rv, rvn; cbn [lower projT1 projT2]; intros d L HL t [Hρ ->].
    assert (Hs : scoped K M (adj_raw c) = true) by (rewrite <- aok_scoped; exact Hρ).
    assert (EM := scoped_unique K M' M _ Hc Hs); subst M'.
    exists (aok_identity M); rewrite (sub0_gapply0 c u).
    assert (Ec : Compose.compose (radj_n (@ridentity P)) (radj_n (adj_raw c)) = radj_n (adj_raw c))
      by exact (f_equal radj_n (rcompose_identity_l (adj_raw c))).
    assert (Hz : Is_true_s (aok K M (Compose.compose (radj_n (@ridentity P)) (radj_n (adj_raw c)))))
      by (apply Is_true_s_intro; rewrite Ec; exact Hρ).
    symmetry.
    refine (eq_trans (kl_ext_root _ _ (gapply0_wkm (radj_n (@ridentity P)) M M d L HL (Is_true_s_intro (aok_identity M))) _) _).
    refine (eq_trans (comp_gapply ridentity M (S (nnest (radj_n (adj_raw c)))) (radj_n (adj_raw c)) ltac:(lia) K M 0 M top_HL (top_aok c) d L HL
               Hz _ (hrel_gapply0 _ M M d L HL (Is_true_s_intro (aok_identity M))) u) _).
    exact (f_equal (fun f => kl f here u) (gapply0_pe _ _ Ec _ _ _ _ _ _ _)).
Qed.

Lemma nbase_rv M r r' : nbase sub0 r r' -> rv_le M r r'.
Proof.
  intros [K [M' [u [c [W [-> ->]]]]]].
  assert (Hc := adj_scoped c).
  split.
  - change (scoped M' M W = true -> scoped K M (rcompose W (adj_raw c)) = true).
    intros Hs; exact (scoped_compose K M' M W _ Hs Hc).
  - unfold rv, rvn; cbn [lower projT1 projT2]; intros d L HL t [Hρ ->].
    assert (Hs : scoped M' M W = true) by (rewrite <- aok_scoped; exact Hρ).
    assert (Hz : aok K M (radj_n (rcompose W (adj_raw c))) = true)
      by (rewrite aok_scoped; exact (scoped_compose K M' M W _ Hs Hc)).
    exists Hz; rewrite (sub0_gapply0 c u).
    refine (eq_trans (kl_ext_root _ _ (gapply0_wkm (radj_n W) M' M d L HL (Is_true_s_intro Hρ)) _) _).
    exact (comp_gapply W M (S (nnest (radj_n (adj_raw c)))) (radj_n (adj_raw c)) ltac:(lia) K M' 0 M' top_HL (top_aok c) d L HL
             (Is_true_s_intro Hz) _ (hrel_gapply0 _ M' M d L HL (Is_true_s_intro Hρ)) u).
Qed.

Lemma vbase_rv M r r' : vbase tvb r r' -> rv_le M r r'.
Proof.
  intros [K [w [W [-> ->]]]].
  split.
  - change (scoped K M W = true -> result_wf M (rapply W (var_raw w)) = true).
    intros Hs; apply scoped_spec in Hs as [_ Hv]; apply Hv, Is_true_s_elim, var_ok.
  - unfold rv, rvn; cbn [lower projT1 projT2]; intros d L HL t [Hρ ->].
    unfold svar_at; rewrite (s_var _ _ _ _ _ LW), lower_rapply.
    rewrite (gapply0_natural (radj_n W) K M d L HL _ here w), wk_here.
    assert (Hout : outer (ext_depth (@ext_here K L)) (var_raw w)) by (unfold outer; cbn; lia).
    pose proof (rvn_gapply0 _ _ _ _ _ HL (Is_true_s_intro Hρ) ext_here w (W_HL M d ext_here HL) Hout) as R.
    cbn [ext_depth] in R; rewrite down0 in R.
    exact (rvn_cast _ _ _ _ L _ HL _ (Nat.add_0_r d) R).
Qed.

Lemma lawbase_rv M r r' : lawbase tvb sub0 r r' -> rv_le M r r'.
Proof. intros [H|[H|H]]; [apply matbase_rv|apply nbase_rv|apply vbase_rv]; exact H. Qed.

Lemma drel_rv M r r' : drel (lawbase tvb sub0) r r' -> rv_le M r r'.
Proof.
  induction 1 as [r|r r' Hb|u W W' ρ HW IH|r r' r'' _ IH1 _ IH2].
  - apply rv_le_refl.
  - apply lawbase_rv, Hb.
  - apply (rv_le_pay M W W' HW IH (S (rdepth ρ))); exact (Nat.lt_succ_diag_r _).
  - exact (rv_le_trans M _ _ _ IH1 IH2).
Qed.

Theorem subst_rel {N M} (a a' : adj term N M) :
  (forall v : var N, drel (lawbase tvb sub0) (rapply (adj_raw a) (var_raw v)) (rapply (adj_raw a') (var_raw v))) ->
  forall t, sub0 N M a t = sub0 N M a' t.
Proof. intros H; apply subst_rv; intros v; apply drel_rv, H. Qed.

Theorem subst_res {N N' M} (a : adj term N M) (v : var N) (a' : adj term N' M) (v' : var N') :
  drel (lawbase tvb sub0) (rapply (adj_raw a) (var_raw v)) (rapply (adj_raw a') (var_raw v')) ->
  sub0 N M a (tvb N v) = sub0 N' M a' (tvb N' v').
Proof.
  intros H; destruct (drel_rv M _ _ H) as [_ Hrv].
  unfold sub0, svar_at; rewrite !(s_var _ _ _ _ _ LW), (apply_natural a here v), (apply_natural a' here v'), !wk_here.
  assert (Hout : forall K (w : var K), outer (ext_depth (@ext_here K M)) (var_raw w)) by (intros; unfold outer; cbn; lia).
  pose proof (rvn_gapply0 _ _ _ _ _ top_HL (top_aok a) ext_here v (W_tHL ext_here) (Hout _ v)) as R1.
  pose proof (rvn_gapply0 _ _ _ _ _ top_HL (top_aok a') ext_here v' (W_tHL ext_here) (Hout _ v')) as R2.
  cbn [ext_depth] in R1, R2; rewrite down0 in R1, R2.
  rewrite <- lower_rapply in R1, R2.
  exact (rvn_det _ _ _ _ _ _ _ _ (Hrv _ _ _ _ R1) R2).
Qed.

(** *** Evaluating on a variable *)

Theorem apply_here_eval {N M} (a : adj term N M) (v : var N) :
  apply a _ _ here v = Indexed.eval (tvb M) (fun K ρ u => sub0 K M ρ u) a v.
Proof.
  unfold Indexed.eval, Indexed.apply_var.
  generalize (apply_wf a v); unfold Indexed.apply, rapply.
  assert (Hout : outer (ext_depth (main (here (B := refocus Bo N) (M := M)))) (var_raw v)) by (intros _; apply Nat.le_0_l).
  assert (Hd : down (ext_depth (main (here (B := refocus Bo N) (M := M)))) (var_raw v) = var_raw v) by apply down0.
  destruct (napply (radj_n (adj_raw a)) (var_raw v)) as [w|[u x]] eqn:E; intros H; cbn [rpack].
  - assert (H' : Is_true_s (wf_var M (up (ext_depth (main (here (B := refocus Bo N) (M := M)))) w)))
      by (change (Is_true_s (wf_var M (up 0 w))); rewrite up0; exact (Is_true_s_intro H)).
    rewrite (apply_var a here v w H' Hout) by (rewrite Hd; exact E).
    unfold svar_at; f_equal; apply var_eq; apply up0.
  - assert (Hx : nwf x) by exact (nwf_payload _ _ u x (radj_wf (adj_raw a)) E).
    assert (Hρ : aok (projT1 u) M x = true) by (apply (top_payload_ok a (var_raw v) u x); [apply Is_true_s_elim, var_ok|exact E]).
    rewrite (apply_pay a here v u x (W_tHL ext_here) (Is_true_s_intro Hρ) Hout) by (rewrite Hd; exact E).
    rewrite wk_here; cbn [projT1 projT2]; unfold sub0.
    apply kl_ext_root; intros K L e w.
    rewrite (apply_gapply0 _ top_HL (top_aok _)); cbn [adj_raw].
    assert (PE : forall y (Ey : x = y) Hy, gapply0 x (projT1 u) M 0 M top_HL (Is_true_s_intro Hρ) K L e w
                                          = gapply0 y (projT1 u) M 0 M top_HL Hy K L e w)
      by (intros y <- Hy; reflexivity).
    apply PE; symmetry; apply radj_n_to_adj, Hx.
Qed.

Theorem subst_tvar_eval {N M} (a : adj term N M) (v : var N) :
  sub0 N M a (tvb N v) = Indexed.eval (tvb M) (fun K ρ u => sub0 K M ρ u) a v.
Proof. unfold sub0, svar_at; rewrite (s_var _ _ _ _ _ LW); exact (apply_here_eval a v). Qed.

(** Substitution as the node [names] works on. *)
Definition subst_law : SubstLaw term tvb sub0 :=
  {| sl_var := @subst_tvar_eval; sl_rel := @subst_rel; sl_res := @subst_res; sl_id := @subst_identity; sl_comp := @subst_compose |}.

End Base.

End MSubst.

(** ** Another family over the sorts: its substitution and law

    A family [T] over sorts around the focus, containing the sort's
    family over the sorts [s] keeps: substituted along the carrier's
    [apply], at the other sorts' bases [Bt] (restricted, for the
    carrier). *)
Section Fam.

Context {aT bT : nat} {s : mask} {F : arity (radd (lkept s aT) (S (rkept s aT bT)))}
  {kp : SortKleisli _ _ F} {sy : SortSyntax _ _ F}
  {T : arity (radd aT (S bT))} {kt : FamKleisli aT bT s F T} {fs : FamSyntax aT bT s F T}
  {okc : OtherKl _ _ F} (WFc : wk_facts F svar kp (wks_of okc)).

Local Notation LW := (@slaws _ _ _ kp sy).

(** Rebased along a descent, the family's function along the carrier's
    morphism rebased along its restriction ([names] goes under binders
    so, with the carrier's [apply] lemmas as [E]). *)
Lemma fk_rebase_apply {B M K1 L1} (x1 : descent aT bT B M K1 L1) (f : morph_in s B M F) (g : morph_in s K1 L1 F)
    (E : forall K L y v, rebase_m (lkept s aT) (rkept s aT bT) (restrict s x1) f K L y v = g K L y v)
    {K L} (x : descent aT bT K1 L1 K L) t :
  fkleisli B M f (fapp x1 x) t = fkleisli K1 L1 g x t.
Proof. exact (eq_trans (eq_sym (fk_rebase fs f x1 x t)) (fk_ext fs _ _ E x t)). Qed.

Context (Bt : scopes aT bT).
Local Notation term := (sterm (zsub s Bt)).

Definition fsub0 : forall N M, adj term N M -> T @ refocus Bt N -> T @ refocus Bt M :=
  fun N M a t => fkleisli (refocus Bt N) M (apply (zsub s Bt) a) here t.

Lemma fam_rel N M (a a' : adj term N M) :
  (forall v : var N, drel (lawbase (svar_at (zsub s Bt)) (sub0 (zsub s Bt)))
                          (rapply (adj_raw a) (var_raw v)) (rapply (adj_raw a') (var_raw v))) ->
  forall t, fsub0 N M a t = fsub0 N M a' t.
Proof.
  intros H t; unfold fsub0.
  exact (fk_ext fs (B := refocus Bt N) (M := M) (apply (zsub s Bt) a) (apply (zsub s Bt) a')
           (apply_rv WFc (zsub s Bt) a a' (fun v => drel_rv WFc (zsub s Bt) M _ _ (H v))) here t).
Qed.

Lemma fam_id N (t : T @ refocus Bt N) : fsub0 N N identity t = t.
Proof.
  unfold fsub0.
  refine (eq_trans (fk_ext fs (B := refocus Bt N) (M := N) (apply (zsub s Bt) identity) (unit_m _ _ F svar (B := zsub s (refocus Bt N)))
             (fun K L x v => apply_identity (zsub s Bt) x v) here t) _).
  exact (fk_unit fs (B := refocus Bt N) here t).
Qed.

Lemma fam_comp N M P' (a : adj term M P') (b : adj term N M) (t : T @ refocus Bt N) :
  fsub0 M P' a (fsub0 N M b t) = fsub0 N P' (compose a b) t.
Proof.
  unfold fsub0.
  refine (eq_trans (eq_sym (fk_assoc fs (B := refocus Bt N) (M := P') M (apply (zsub s Bt) a) (apply (zsub s Bt) b) here t)) _).
  exact (fk_ext fs (B := refocus Bt N) (M := P') _ _ (fun K L x v => apply_compose WFc (zsub s Bt) a b x v) here t).
Qed.

Definition fam_law : FamLaw (subst_law WFc (zsub s Bt)) (fun k => T @ refocus Bt k) fsub0 :=
  {| fl_rel := fam_rel; fl_id := fam_id; fl_comp := fam_comp |}.

End Fam.
