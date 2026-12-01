(** * A substitution's weakening, from the commuting instances

    Under a binder of another sort, a substitution's payloads are
    weakened along it: by that sort's substitution on the family, by the
    weakening adjustment ([wkext]).  The weakening's laws come from the
    pair's commuting instance ([Pair.v]): the other sort's substitution
    keeps this sort's variables ([c_var]) and moves past its Kleisli
    function ([c_move]); with several other sorts, their weakenings move
    past each other by the instance of their pair.

    The weakening itself is generic ([wks_of], [Subst.v]): each other
    sort's function on the family, its shift.  Its facts ([wk_facts])
    are proved here for each shape (how many other sorts on each side of
    the substituted one, up to two in all: [W10], [W01], [W20], [W02],
    [W11]), once: the commuting instances they need are their
    parameters, found by search, and the two other sorts' shifts move
    past each other by the law of their pair on the family
    ([swap20_k] … [swap11_d]).  (A proof for any number of other sorts
    would need to see the same vector through two-hole zippers with
    different second holes, which agree only at known positions.) *)

From Stdlib Require Import Arith Lia List StrictProp.
From ShiftedNames.Core Require Import Repr Point Deep Label Var Adjustment Scoped Indexed Sorts Subst PMap Pair.
From ShiftedNames.Core Require Syntax.
Import Syntax (ext, ext_here, ext_under, ext_depth, ext_app, ext_depth_K, ext_depth_L, ext_depth_app).

(** ** Lifting past weakening

    An adjustment lifted under the binders of [e], after weakening by
    them, is the weakening after the adjustment: [compose (lifte e b)
    (wkext e) = compose (wkext (ext_out e)) b].  Adjustments are canonical,
    so this is shown pointwise ([rextensionality]). *)
Section LiftWeak.

#[local] Transparent compose identity.

Context {T : nat -> Type}.
Local Notation P := {k & T k}.

(** [b] lifted under the binders of [e]. *)
Fixpoint lifte {N M K L} (e : ext N M K L) (b : adj T N M) : adj T K L :=
  match e in ext _ _ K0 L0 return adj T K0 L0 with
  | ext_here => b
  | ext_under e' => lift (lifte e' b)
  end.

Fixpoint pushn (c : nat) (ρ : radj P) : radj P :=
  match c with 0 => ρ | S c => rpush_outer None (pushn c ρ) end.

Lemma push_compose_depth n : forall ρ, rdepth ρ < n ->
  rpush_outer None ρ = rcompose (rpush_outer None (@ridentity P)) ρ.
Proof.
  induction n as [|n IH]; intros ρ Hd; [lia|].
  apply rextensionality; intros v; rewrite rapply_push_outer, rapply_compose.
  destruct (rapply ρ v) as [w|[u ρ']] eqn:E.
  - rewrite rapply_push_outer, rapply_identity; reflexivity.
  - rewrite IH; [reflexivity|]; pose proof (rdepth_payload ρ v u ρ' E); lia.
Qed.

Lemma shc_S c w : shift_rvar (mk_rvar None 0) (shc c 0 w) = shc (S c) 0 w.
Proof. rewrite shift_rvar_shc, shc_shc; reflexivity. Qed.

Lemma unshift_shc c w : unshift_rvar (mk_rvar None 0) (shc (S c) 0 w) = shc c 0 w.
Proof.
  destruct w as [[x|] j]; unfold unshift_rvar, shc; cbn [v_label v_index label_eqb]; [reflexivity|].
  cbn; f_equal; lia.
Qed.

Lemma shc_not0 c w : rvar_eqb (shc (S c) 0 w) (mk_rvar None 0) = false.
Proof.
  destruct w as [[x|] j]; unfold shc, rvar_eqb; cbn [v_label v_index]; [reflexivity|].
  cbn; reflexivity.
Qed.

(** What [b] lifted does on a variable weakened by as many. *)
Lemma rapply_lifte {N M K L} (e : ext N M K L) (b : adj T N M) v :
  rapply (adj_raw (lifte e b)) (shc (ext_depth e) 0 v)
  = match rapply (adj_raw b) v with
    | inl w => inl (shc (ext_depth e) 0 w)
    | inr (u, ρ) => inr (u, pushn (ext_depth e) ρ)
    end.
Proof.
  induction e as [|K L e IH]; cbn [lifte ext_depth pushn].
  - rewrite shc_0; destruct (rapply (adj_raw b) v) as [w|[u ρ]]; [rewrite shc_0|]; reflexivity.
  - rewrite adj_raw_lift, rapply_lift, shc_not0, unshift_shc, IH.
    destruct (rapply (adj_raw b) v) as [w|[u ρ]]; [rewrite shc_S|]; reflexivity.
Qed.

Lemma compose_wkext_pushn {N M K L} (e : ext N M K L) ρ :
  rcompose (adj_raw (wkext (T := T) e)) ρ = pushn (ext_depth e) ρ.
Proof.
  revert ρ; induction e as [|K L e IH]; intros ρ; cbn [ext_depth pushn].
  - cbn [wkext adj_raw identity]; apply rcompose_identity_l.
  - destruct e as [|K0 L0 e0].
    + cbn [wkext pushn ext_depth]. symmetry; exact (push_compose_depth (S (rdepth ρ)) ρ (Nat.lt_succ_diag_r _)).
    + cbn [wkext]; cbn [wkext] in IH; unfold compose at 1; cbn [adj_raw].
      rewrite <- rcompose_assoc, IH.
      symmetry; exact (push_compose_depth (S (rdepth (pushn (ext_depth (ext_under e0)) ρ))) _ (Nat.lt_succ_diag_r _)).
Qed.

(** Weakening by binders of the same depth is the same adjustment. *)
Lemma wkext_depth {N M K L M' L'} (e : ext N M K L) (e' : ext N M' K L') :
  ext_depth e = ext_depth e' -> wkext (T := T) e = wkext e'.
Proof.
  intros H; apply adj_eq, rextensionality; intros v; rewrite !rapply_wkext, H; reflexivity.
Qed.

Theorem lifte_wkext {N M K L} (e : ext N M K L) (b : adj T N M) (e1 : ext N N K K) (e2 : ext M M L L) :
  ext_depth e1 = ext_depth e -> ext_depth e2 = ext_depth e ->
  compose (lifte e b) (wkext e1) = compose (wkext e2) b.
Proof.
  intros H1 H2; apply adj_eq; unfold compose; cbn [adj_raw].
  apply rextensionality; intros v; rewrite !rapply_compose, rapply_wkext, H1, rapply_lifte.
  destruct (rapply (adj_raw b) v) as [w|[u ρ]].
  - rewrite rapply_wkext, H2; reflexivity.
  - rewrite compose_wkext_pushn, H2; reflexivity.
Qed.

End LiftWeak.

(** ** Along the sort's own binders at the root: the lifted adjustment *)
Section AlongOwn.

Context {na nb : nat} {F : arity (radd na (S nb))} {kp : SortKleisli na nb F} {sy : SortSyntax na nb F}.
Context {ok : OtherKl na nb F} (WF : wk_facts F svar kp (wks_of ok)).

Lemma fapp_dof_under (Bo : scopes na nb) {N M K1 L1 K L} (e : ext N M K1 L1) (z : descent na nb (refocus Bo (S K1)) (S L1) K L) :
  fapp (dof (B := Bo) (ext_under e)) z = fapp (dof (B := Bo) e) (fapp (sfocus (K := refocus Bo K1) (L := L1)) z).
Proof.
  unfold fapp, sapp, dof, sfocus, smain; cbn [first second].
  rewrite !wapp_home_l.
  apply f_equal, f_equal2; [|reflexivity].
  symmetry; exact (ext_app_assoc e (ext_under ext_here) _).
Qed.

(** Along the sort's own binders [e] first, [b] is [b] lifted under them. *)
Lemma apply_lifte_rebase (Bo : scopes na nb) {N M K1 L1} (e : ext N M K1 L1) (b : adj (sterm Bo) N M)
    {K L} (z : descent na nb (refocus Bo K1) L1 K L) v :
  apply Bo b K L (fapp (dof (B := Bo) e) z) v = apply Bo (lifte e b) K L z v.
Proof.
  revert K L z v; induction e as [|K1 L1 e IH]; intros K L z v.
  - exact (f_equal (fun x => apply Bo b K L x v) (fapp_here_l z)).
  - rewrite fapp_dof_under, IH; cbn [lifte].
    exact (apply_lift_rebase WF Bo (lifte e b) z v).
Qed.

End AlongOwn.


(** The shift by [k] past a cut [c] binders further: under [c] binders
    of the sort, the shift lifted. *)
Lemma shc_wf' k c G H dd w : H = k + G -> wf_var (dd + G) w = true -> wf_var (dd + H) (shc k (c + dd) w) = true.
Proof.
  intros ->; destruct w as [[x|] j]; unfold shc, wf_var; cbn [v_label v_index]; [reflexivity|].
  intros Hj; apply Nat.ltb_lt in Hj.
  destruct (Nat.ltb_spec j (c + dd)); cbn [v_label v_index]; apply Nat.ltb_lt; lia.
Qed.

Definition shift_mc {a b} (F : arity (radd a (S b))) (tv : forall K, var (focus K) -> F @ K)
    {B : scopes a b} {M} (c k : nat) (E : M = k + focus B) : morph a b F B M :=
  fun K L x v =>
    tv (out K L) (mk_var (shc k (c + ext_depth (main x)) (var_raw v))
             (Is_true_s_intro
                (match eq_sym (ext_depth_L (main x)) in _ = l return wf_var l _ = true with
                 | eq_refl => shc_wf' k c _ _ _ _ E
                                (match ext_depth_K (main x) in _ = l return wf_var l _ = true with
                                 | eq_refl => Is_true_s_elim (var_ok v) end) end))).

Arguments shift_mc {a b} & F tv {B M} c k E.

(** ** One other sort's shifts, at any two-hole zipper

    The other sort is the focus of a two-hole zipper ([q]: where the
    substituted sort sits in its right part); its function without the
    substituted sort ([IKl]) and that function's laws. *)
Section XFrame.

Context {a b : nat} (dd : side) (q : nat) {s : mask} {C : arity (radd (lkept s a) (S (rkept s a b)))}
  {T : arity (radd (szl dd a) (S (szr dd b)))}
  {kx : IKl dd q s C T} {kc : SortKleisli (lkept s a) (rkept s a b) C} {sc : SortSyntax (lkept s a) (rkept s a b) C}
  {kxl : IKlLaws dd q kx}.

Local Notation ctv := (@svar _ _ C kc sc).
Local Notation LC := (@slaws _ _ C kc sc).
Local Notation LX := (@ikl_ok _ _ _ _ _ _ _ kx _ _ kxl).

(** The other sort's shift by [d] at the root. *)
Definition xsh (Z : two a b) {N K} (d : nat) (E : K = d + N) (t : T @ zi dd q (setx Z N)) : T @ zi dd q (setx Z K) :=
  kx (setx Z N) K (shift_m C ctv (B := zsub s (first (setx Z N))) d E) (setx Z N) K here t.

Lemma xsh_0 (Z : two a b) {N} (E : N = 0 + N) (t : T @ zi dd q (setx Z N)) : xsh Z 0 E t = t.
Proof.
  unfold xsh.
  refine (eq_trans (il_ext _ _ _ LX (setx Z N) N _ (unit_m _ _ C ctv (B := zsub s (first (setx Z N))))
                      (fun K L x v => shift_m_0 C ctv (B := zsub s (first (setx Z N))) E K L x v) _ _ here t) _).
  exact (il_unit _ _ _ LX (setx Z N) (setx Z N) here t).
Qed.

(** Two shifts are one. *)
Lemma xsh_xsh (Z : two a b) {n1 n2 n3} d1 d2 (E1 : n3 = d1 + n2) (E2 : n2 = d2 + n1) (E3 : n3 = (d1 + d2) + n1)
    (u : T @ zi dd q (setx Z n1)) :
  xsh Z d1 E1 (xsh Z d2 E2 u) = xsh Z (d1 + d2) E3 u.
Proof.
  unfold xsh.
  refine (eq_trans (eq_sym (il_assoc _ _ _ LX (setx Z n1) n3 n2 _ _ (setx Z n1) n3 here u)) _).
  apply (il_ext _ _ _ LX); intros K L z v; unfold comp_m.
  unfold shift_m; rewrite !(s_var _ _ _ _ _ LC); cbv beta; f_equal; apply var_eq; cbn [var_raw].
  match goal with |- shc d1 ?a (shc d2 ?b ?w) = shc _ ?c ?w =>
    replace a with c by exact (eq_sym (depth_fright n2 z)); replace b with c by exact (eq_sym (depth_fleft n2 z)) end.
  apply shc_shc.
Qed.

Lemma xsh_xsh_any (Z : two a b) {n1 n2 n3} d1 d2 d (E1 : n3 = d1 + n2) (E2 : n2 = d2 + n1) (E : n3 = d + n1)
    (u : T @ zi dd q (setx Z n1)) :
  d = d1 + d2 -> xsh Z d1 E1 (xsh Z d2 E2 u) = xsh Z d E u.
Proof. intros ->; apply xsh_xsh. Qed.

Lemma xsh_d (Z : two a b) {n n'} d d' (E : n' = d + n) (E' : n' = d' + n) (u : T @ zi dd q (setx Z n)) :
  d = d' -> xsh Z d E u = xsh Z d' E' u.
Proof. intros ->; reflexivity. Qed.

Lemma xsh_dd (Z : two a b) {n n'} d d' (E : n' = d + n) (E' : n' = d' + n) (u u' : T @ zi dd q (setx Z n)) :
  d = d' -> u = u' -> xsh Z d E u = xsh Z d' E' u'.
Proof. intros -> ->; reflexivity. Qed.

(** The shift by [e]'s binders is the other sort's substitution by the
    adjustment that weakens by them ([wkext]): how [names] writes it. *)
Lemma xsh_wkext {okc : OtherKl (lkept s a) (rkept s a b) C} (Z : two a b) {N K} (e : ext N N K K)
    (u : T @ zi dd q (setx Z N)) :
  xsh Z (ext_depth e) (ext_depth_K e) u
  = kx (setx Z N) K (apply (zsub s (first Z)) (wkext e)) (setx Z N) K here u.
Proof.
  symmetry.
  exact (il_ext _ _ _ LX (setx Z N) K _ _ (fun K' L' x v => apply_wkext (zsub s (first Z)) e x v) (setx Z N) K here u).
Qed.

Lemma depth_inp {N M K L} (e : ext N M K L) : ext_depth (ext_inp e) = ext_depth e.
Proof. induction e; cbn; [reflexivity|rewrite IHe; reflexivity]. Qed.

Lemma depth_out {N M K L} (e : ext N M K L) : ext_depth (ext_out e) = ext_depth e.
Proof. induction e; cbn; [reflexivity|rewrite IHe; reflexivity]. Qed.

(** The first sort's own binders along a descent, without the second
    sort and restricted to the carrier: the same. *)
Lemma depth_jfree {B K : two a b} {M L} (y : descent (szl dd a) (szr dd b) (zi dd q B) M (zi dd q K) L) :
  ext_depth (main (restrict s (jfree dd q y))) = ext_depth (main y).
Proof. destruct dd; reflexivity. Qed.

(** Along [y], a shift by [d] of a term shifted by [y]'s binders of the
    other sort: the other order. *)
Lemma xsh_y (B K : two a b) {n' nK nK'} d (E : n' = d + focus (first B))
    (y : descent (szl dd a) (szr dd b) (zi dd q B) n' (zi dd q (setx K nK)) nK') (u : T @ zi dd q (setx K (focus (first B)))) :
  kx B n' (shift_m C ctv (B := zsub s (first B)) d E) (setx K nK) nK' y (xsh K (ext_depth (main y)) (ext_depth_K (main y)) u)
  = xsh K (ext_depth (main y)) (ext_depth_L (main y)) (xsh K d E u).
Proof.
  set (c := ext_depth (main y)).
  rewrite <- (fapp_here_r y) at 1.
  refine (eq_trans (eq_sym (il_rebase _ _ _ LX B n' _ (setx K nK) nK' y (setx K nK) nK' here _)) _).
  unfold xsh.
  refine (eq_trans (eq_sym (il_assoc _ _ _ LX (setx K (focus (first B))) nK' nK _ _ (setx K (focus (first B))) nK' here u)) _).
  refine (eq_trans _ (il_assoc _ _ _ LX (setx K (focus (first B))) nK' n' _ _ (setx K (focus (first B))) nK' here u)).
  apply (il_ext _ _ _ LX); intros K2 L2 z v; unfold comp_m, rebase_m.
  unfold shift_m; rewrite !(s_var _ _ _ _ _ LC); cbv beta; f_equal; apply var_eq; cbn [var_raw].
  match goal with |- shc d ?a (shc c ?b ?w) = shc c ?a' (shc d ?b' ?w) =>
    replace a with (c + ext_depth (main z))
      by (symmetry; refine (eq_trans (depth_fapp _ _) _);
          refine (eq_trans (f_equal2 Nat.add (depth_fright nK z) (depth_jfree y)) _);
          apply Nat.add_comm);
    replace b with (ext_depth (main z)) by exact (eq_sym (depth_fleft nK z));
    replace a' with (ext_depth (main z)) by exact (eq_sym (depth_fright n' z));
    replace b' with (ext_depth (main z)) by exact (eq_sym (depth_fleft n' z)) end.
  apply shc_comm.
Qed.


(** The other sort's shift by [d], lifted under [c] of its binders, at the
    root. *)
Definition xshc (Z : two a b) {N K} (c d : nat) (E : K = d + N) (t : T @ zi dd q (setx Z N)) : T @ zi dd q (setx Z K) :=
  kx (setx Z N) K (shift_mc C ctv (B := zsub s (first (setx Z N))) c d E) (setx Z N) K here t.

(** Lifted under no binders, the shift. *)
Lemma xshc_0 (Z : two a b) {N K} d (E : K = d + N) (t : T @ zi dd q (setx Z N)) : xshc Z 0 d E t = xsh Z d E t.
Proof. reflexivity. Qed.

(** Along a descent, a shift is the shift lifted under the descent's
    binders of the sort, at its end. *)
Lemma xsh_along (B K : two a b) {n' nK nK'} d (E : n' = d + focus (first B))
    (y : descent (szl dd a) (szr dd b) (zi dd q B) n' (zi dd q (setx K nK)) nK') (E' : nK' = d + nK) (t : T @ zi dd q (setx K nK)) :
  kx B n' (shift_m C ctv (B := zsub s (first B)) d E) (setx K nK) nK' y t = xshc K (ext_depth (main y)) d E' t.
Proof.
  rewrite <- (fapp_here_r y) at 1.
  refine (eq_trans (eq_sym (il_rebase _ _ _ LX B n' _ (setx K nK) nK' y (setx K nK) nK' here t)) _).
  unfold xshc.
  apply (il_ext _ _ _ LX); intros K2 L2 z v; unfold rebase_m, shift_m, shift_mc.
  f_equal; apply var_eq; cbn [var_raw]; f_equal.
  refine (eq_trans (depth_fapp _ _) _); rewrite (depth_jfree y); apply Nat.add_comm.
Qed.

(** The lifted shift after the shift by its cut: the other order. *)
Lemma xshc_xsh (K : two a b) {n n' m m'} c d (Ec : m = c + n) (Ed : n' = d + n) (Ed' : m' = d + m) (Ec' : m' = c + n')
    (u : T @ zi dd q (setx K n)) :
  xshc K c d Ed' (xsh K c Ec u) = xsh K c Ec' (xsh K d Ed u).
Proof.
  unfold xshc, xsh.
  refine (eq_trans (eq_sym (il_assoc _ _ _ LX (setx K n) m' m _ _ (setx K n) m' here u)) _).
  refine (eq_trans _ (il_assoc _ _ _ LX (setx K n) m' n' _ _ (setx K n) m' here u)).
  apply (il_ext _ _ _ LX); intros K2 L2 z v; unfold comp_m.
  unfold shift_m, shift_mc; rewrite !(s_var _ _ _ _ _ LC); cbv beta; f_equal; apply var_eq; cbn [var_raw].
  match goal with |- shc d (c + ?a) (shc c ?b ?w) = shc c ?a' (shc d ?b' ?w) =>
    replace a with (ext_depth (main z)) by exact (eq_sym (depth_fright m z));
    replace b with (ext_depth (main z)) by exact (eq_sym (depth_fleft m z));
    replace a' with (ext_depth (main z)) by exact (eq_sym (depth_fright n' z));
    replace b' with (ext_depth (main z)) by exact (eq_sym (depth_fleft n' z)) end.
  apply shc_comm.
Qed.

End XFrame.

(** ** One other sort, to the left *)
Section W10.

Context {F : arity (radd 1 1)} {kp : SortKleisli 1 0 F} (tv : forall K, var (focus K) -> F @ K).
Context {s : mask} {C : arity (radd (lkept s 0) (S (rkept s 0 0)))} {kx : IKl (a := 0) (b := 0) SR 0 s C F}
  {kc : SortKleisli (lkept s 0) (rkept s 0 0) C} {sc : SortSyntax (lkept s 0) (rkept s 0 0) C} {kxl : IKlLaws SR 0 kx}.

Local Notation ctv := (@svar _ _ C kc sc).
Local Notation LC := (@slaws _ _ C kc sc).
Local Notation LX := (@ikl_ok _ _ _ _ _ _ _ kx _ _ kxl).

(** The substituted sort's zipper as the other sort's two-hole zipper. *)
Definition z10 (Kl : vec 1) (k : nat) (Kr : vec 0) : two 0 0 := pair (pair (second Kl) (pair (first Kl) Kr)) k.

(** The family's other-sort functions: this one. *)
Definition ok10 : OtherKl 1 0 F := ((OkEntry s C kc sc kx, tt), tt).

(** A payload weakened along the other sort's binders: its shift. *)
Definition wks10 : forall Kl Kl' Kr Kr', wit 1 Kl Kl Kl' Kl' -> wit 0 Kr Kr Kr' Kr' ->
    forall k, F @ zat Kl k Kr -> F @ zat Kl' k Kr' := wks_of ok10.

Lemma wks10_xsh Kl Kl' Kr Kr' (wl : wit 1 Kl Kl Kl' Kl') wr k u :
  wks10 Kl Kl' Kr Kr' wl wr k u = xsh SR 0 (z10 Kl k Kr) (ext_depth (first wl)) (ext_depth_K (first wl)) u.
Proof. destruct Kl as [n []], Kl' as [n' []], Kr, Kr'; reflexivity. Qed.

(** The same, stated on the weakening as [names] finds it. *)
Lemma wks_of10_xsh Kl Kl' Kr Kr' (wl : wit 1 Kl Kl Kl' Kl') wr k u :
  wks_of ok10 Kl Kl' Kr Kr' wl wr k u = xsh SR 0 (z10 Kl k Kr) (ext_depth (first wl)) (ext_depth_K (first wl)) u.
Proof. exact (wks10_xsh Kl Kl' Kr Kr' wl wr k u). Qed.

Lemma wks10_here Kl Kr k u : wks10 Kl Kl Kr Kr (whome 1 Kl Kl) (whome 0 Kr Kr) k u = u.
Proof. exact (eq_trans (wks10_xsh Kl Kl Kr Kr (whome 1 Kl Kl) (whome 0 Kr Kr) k u) (xsh_0 SR 0 (z10 Kl k Kr) _ u)). Qed.

(** Along two steps, the shifts add up. *)
Lemma wks10_app (Kl Kl' Kl'' : vec 1) (Kr Kr' Kr'' : vec 0) wl1 wl2 wr1 wr2 k u :
  wks10 Kl Kl'' Kr Kr'' (wapp 1 _ _ _ _ _ _ wl1 wl2) (wapp 0 _ _ _ _ _ _ wr1 wr2) k u
  = wks10 Kl' Kl'' Kr' Kr'' wl2 wr2 k (wks10 Kl Kl' Kr Kr' wl1 wr1 k u).
Proof.
  rewrite (wks10_xsh Kl Kl'' Kr Kr'' _ _ k u), (wks10_xsh Kl Kl' Kr Kr' wl1 wr1 k u),
    (wks10_xsh Kl' Kl'' Kr' Kr'' wl2 wr2 k).
  destruct Kl as [n []], Kl' as [n' []], Kl'' as [n'' []], Kr, Kr', Kr'', wl1 as [e1 []], wl2 as [e2 []].
  cbn [wapp first].
  refine (eq_trans _ (eq_sym (xsh_xsh SR 0 (z10 (pair n tt) k tt) (ext_depth e2) (ext_depth e1) _ _
             (eq_trans (ext_depth_K (ext_app e1 e2)) (f_equal (fun q => q + n) (ext_depth_app e1 e2))) u))).
  apply (xsh_d SR 0); apply ext_depth_app.
Qed.

Context {cm : Commute (a := 0) (b := 0) SR 0 F tv}.

(** The other sort's substitution keeps this sort's variables. *)
Lemma wks10_var (Kl Kl' : vec 1) (Kr Kr' : vec 0) (wl : wit 1 Kl Kl Kl' Kl') (wr : wit 0 Kr Kr Kr' Kr') k (v : var k) :
  wks10 Kl Kl' Kr Kr' wl wr k (tv (zat Kl k Kr) v) = tv (zat Kl' k Kr') v.
Proof.
  destruct Kl as [n []], Kl' as [n' []], Kr, Kr', wl as [e []].
  exact (c_var _ _ _ _ _ commute_ok (z10 (pair n tt) k tt) n' (shift_m C ctv (B := zsub s (first (z10 (pair n tt) k tt))) (ext_depth e) (ext_depth_K e))
           (z10 (pair n tt) k tt) n' here v).
Qed.


Section Kl.
Context (n n' k l : nat) (e : ext n n n' n') (h : forall k2 l2, ext k l k2 l2 -> var k2 -> F @ zat (pair n tt : vec 1) l2 (tt : vec 0)).

Let B := z10 (pair n tt) k tt.
Let g := shift_m C ctv (B := zsub s (first B)) (ext_depth e) (ext_depth_K e).
Let f : ymorph SR 0 (fun K : two 0 0 => F @ zi SR 0 K) B l :=
  fun K L y v => wkm_with (na := 1) (nb := 0) wks10 (B := zat (pair n tt : vec 1) k (tt : vec 0)) h (zj0 K) L (jto0 y) v.
Let f' : ymorph SR 0 (fun K : two 0 0 => F @ zi SR 0 K) (setx B n') l :=
  fun K L y v => wkm_with (na := 1) (nb := 0) wks10 (B := zat (pair n' tt : vec 1) k (tt : vec 0))
                   (fun k2 l2 e2 v => wks10 (pair n tt) (pair n' tt) tt tt (pair e tt) tt l2 (h k2 l2 e2 v)) (zj0 K) L (jto0 y) v.

Lemma wks10_kl_hyp K L (X : step2 SR 0 B (pair n' l) K L) v :
  kx (sety B l) n' g (sety K (second L)) (first L) (viR SR 0 X) (f K (second L) (vjL SR 0 X) v)
  = f' (setx K (first L)) (second L) (vjR SR 0 X) v.
Proof.
  destruct K as [[Kl0 [nK Kr0]] kK], L as [Li Lj]; destruct Kl0, Kr0.
  unfold f, f'; cbv beta delta [wkm_with wk_with].
  repeat match goal with |- context [wks10 ?a ?b ?c ?d ?e1 ?f1 ?g1 ?h1] => rewrite (wks10_xsh a b c d e1 f1 g1 h1) end.
  match goal with |- kx _ _ _ _ _ _ (xsh SR 0 ?Z ?d ?E ?u) = _ =>
    rewrite (xsh_dd SR 0 Z d (ext_depth (main (viR SR 0 X))) E (ext_depth_K (main (viR SR 0 X))) u u (depth_inp _) eq_refl) end.
  etransitivity; [exact (xsh_y SR 0 (sety B l) (sety (pair ⟪[] | nK | []⟫ kK : two 0 0) Lj) (ext_depth e) (ext_depth_K e) (viR SR 0 X) _)|].
  match goal with |- xsh SR 0 ?Z1 ?d1 ?E1 ?u1 = xsh SR 0 ?Z2 ?d2 ?E2 ?u2 =>
    change (xsh SR 0 Z1 d1 E1 u1 = xsh SR 0 Z1 d2 E2 u2); apply (xsh_dd SR 0); [exact (eq_sym (depth_out _))|] end.
  match goal with |- xsh SR 0 ?Z1 ?d1 ?E1 ?u1 = xsh SR 0 ?Z2 ?d2 ?E2 ?u2 =>
    change (xsh SR 0 Z1 d1 E1 u1 = xsh SR 0 Z1 d2 E2 u2); apply (xsh_dd SR 0); reflexivity end.
Qed.

End Kl.

Lemma wks10_kleisli (Kl Kl' : vec 1) (Kr Kr' : vec 0) wl wr k l (h : forall k2 l2, ext k l k2 l2 -> var k2 -> F @ zat Kl l2 Kr) T :
  wks10 Kl Kl' Kr Kr' wl wr l (skleisli (zat Kl k Kr) l (wkm_with (na := 1) (nb := 0) wks10 (B := zat Kl k Kr) h) here T)
  = skleisli (zat Kl' k Kr') l
      (wkm_with (na := 1) (nb := 0) wks10 (B := zat Kl' k Kr') (fun k2 l2 e v => wks10 Kl Kl' Kr Kr' wl wr l2 (h k2 l2 e v))) here
      (wks10 Kl Kl' Kr Kr' wl wr k T).
Proof.
  destruct Kl as [n []], Kl' as [n' []], Kr, Kr', wl as [e []], wr.
  exact (c_move _ _ _ _ _ commute_ok (z10 (pair n tt) k tt) (pair n' l) _ _ _ (wks10_kl_hyp n n' k l e h)
           (z10 (pair n tt) k tt) (pair n' l) (shere2 SR 0) T).
Qed.

(** The weakening's facts, for a family with one other sort, to the left. *)
Lemma w10_facts : wk_facts F tv kp (wks_of ok10).
Proof.
  split; [exact wks10_here|split; [exact wks10_app|split; [exact wks10_var|]]].
  intros Kl Kl' Kr Kr' wl wr k l h T; exact (wks10_kleisli Kl Kl' Kr Kr' wl wr k l h T).
Qed.

(** *** The other sort's substitution moves past this sort's

    [t [[a]] {{b}} = t {{b}} [[(fun k u => u {{b}}) <$> a]]]: [names]
    pushes the other sort's substitutions inside this sort's. *)

(** The carrier's own other-sort functions, and their facts. *)
Context {okc : OtherKl (lkept s 0) (rkept s 0 0) C} (WFc : wk_facts C ctv kc (wks_of okc)).

(** The other sort's substitution, at any scope of this sort. *)
Definition hb {n n'} (b : adj (sterm (zsub s (⟪[] | 0 | []⟫ : scopes 0 0))) n n') k (u : F n k) : F n' k :=
  kx (pair ⟪[] | n | []⟫ k : two 0 0) n' (apply (zsub s (⟪[] | n | []⟫ : scopes 0 0)) b) (pair ⟪[] | n | []⟫ k : two 0 0) n' here u.

Lemma xsh_hb {n K k} (e : ext n n K K) (E : K = ext_depth e + n) (u : F n k) :
  xsh SR 0 (pair ⟪[] | n | []⟫ k : two 0 0) (ext_depth e) E u = hb (wkext e) k u.
Proof.
  symmetry.
  exact (il_ext _ _ _ LX (pair ⟪[] | n | []⟫ k : two 0 0) K _ _ (fun K' L' x v => apply_wkext (zsub s (⟪[] | n | []⟫ : scopes 0 0)) e x v)
           (pair ⟪[] | n | []⟫ k : two 0 0) K here u).
Qed.

Lemma hb_comp {n m p k} (a : adj (sterm (zsub s (⟪[] | 0 | []⟫ : scopes 0 0))) m p) (b : adj (sterm (zsub s (⟪[] | 0 | []⟫ : scopes 0 0))) n m) (u : F n k) :
  hb a k (hb b k u) = hb (compose a b) k u.
Proof.
  unfold hb.
  refine (eq_trans (eq_sym (il_assoc _ _ _ LX (pair ⟪[] | n | []⟫ k : two 0 0) p m _ _ (pair ⟪[] | n | []⟫ k : two 0 0) p here u)) _).
  exact (il_ext _ _ _ LX (pair ⟪[] | n | []⟫ k : two 0 0) p _ _ (fun K L x v => apply_compose WFc (zsub s (⟪[] | n | []⟫ : scopes 0 0)) a b x v)
           (pair ⟪[] | n | []⟫ k : two 0 0) p here u).
Qed.

(** Along a descent, the substitution lifted under its sort's binders, at
    the root. *)
Lemma fk_along10 {n n' l nK nK' L} (b : adj (sterm (zsub s (⟪[] | 0 | []⟫ : scopes 0 0))) n n')
    (y : descent 0 1 (zi SR 0 (pair ⟪[] | n | []⟫ l : two 0 0)) n' (zi SR 0 (pair ⟪[] | nK | []⟫ L : two 0 0)) nK') (t : F nK L) :
  kx (pair ⟪[] | n | []⟫ l : two 0 0) n' (apply (zsub s (⟪[] | n | []⟫ : scopes 0 0)) b) (pair ⟪[] | nK | []⟫ L : two 0 0) nK' y t
  = hb (lifte (main y) b) L t.
Proof.
  rewrite <- (fapp_here_r y) at 1.
  refine (eq_trans (eq_sym (il_rebase _ _ _ LX _ _ _ (pair ⟪[] | nK | []⟫ L : two 0 0) nK' y (pair ⟪[] | nK | []⟫ L : two 0 0) nK' here t)) _).
  unfold hb.
  apply (il_ext _ _ _ LX); intros K2 L2 z v; unfold rebase_m.
  replace (restrict s (jfree SR 0 y)) with (dof (B := zsub s (⟪[] | n | []⟫ : scopes 0 0)) (main y))
    by (destruct y as [[] [e [er []]]]; reflexivity).
  exact (apply_lifte_rebase WFc (zsub s (⟪[] | n | []⟫ : scopes 0 0)) (main y) b z v).
Qed.

(** Along a descent, the substitution of a term weakened by its binders
    of the other sort: the weakening of the substitution. *)
Lemma fsub_y10 {n n' l nK nK' L} (b : adj (sterm (zsub s (⟪[] | 0 | []⟫ : scopes 0 0))) n n')
    (y : descent 0 1 (zi SR 0 (pair ⟪[] | n | []⟫ l : two 0 0)) n' (zi SR 0 (pair ⟪[] | nK | []⟫ L : two 0 0)) nK') (u : F n L) :
  kx (pair ⟪[] | n | []⟫ l : two 0 0) n' (apply (zsub s (⟪[] | n | []⟫ : scopes 0 0)) b) (pair ⟪[] | nK | []⟫ L : two 0 0) nK' y
     (xsh SR 0 (pair ⟪[] | n | []⟫ L : two 0 0) (ext_depth (main y)) (ext_depth_K (main y)) u)
  = xsh SR 0 (pair ⟪[] | n' | []⟫ L : two 0 0) (ext_depth (main y)) (ext_depth_L (main y)) (hb b L u).
Proof.
  refine (eq_trans (fk_along10 b y _) _).
  set (e := main y).
  rewrite (xsh_dd SR 0 (pair ⟪[] | n | []⟫ L : two 0 0) _ (ext_depth (ext_inp e)) _ (ext_depth_K (ext_inp e)) u u (eq_sym (depth_inp e)) eq_refl), xsh_hb.
  rewrite (xsh_dd SR 0 (pair ⟪[] | n' | []⟫ L : two 0 0) _ (ext_depth (ext_out e)) _ (ext_depth_K (ext_out e)) (hb b L u) (hb b L u) (eq_sym (depth_out e)) eq_refl), xsh_hb.
  rewrite !hb_comp.
  f_equal; exact (lifte_wkext e b (ext_inp e) (ext_out e) (depth_inp e) (depth_out e)).
Qed.

(** This sort's class, its weakening the one above. *)
Context (LF : sort_laws 1 0 F tv kp).
#[local] Instance sy10 : SortSyntax 1 0 F := {| svar := tv; slaws := LF |}.
#[local] Existing Instance ok10.
Let WF10 : wk_facts F (@svar _ _ F kp sy10) kp (wks_of ok10) := w10_facts.

Local Notation Bn n := (⟪[n] | 0 | []⟫ : scopes 1 0).

(** This sort's variables are kept. *)
Lemma hb_var {n n' k} (b : adj (sterm (zsub s (⟪[] | 0 | []⟫ : scopes 0 0))) n n') (v : var k) :
  hb b k (tv (zat (pair n tt : vec 1) k (tt : vec 0)) v) = tv (zat (pair n' tt : vec 1) k (tt : vec 0)) v.
Proof.
  exact (c_var _ _ _ _ _ commute_ok (pair ⟪[] | n | []⟫ k : two 0 0) n' (apply (zsub s (⟪[] | n | []⟫ : scopes 0 0)) b)
           (pair ⟪[] | n | []⟫ k : two 0 0) n' here v).
Qed.

Lemma comm10_gapply0 m0 : forall n n' (b : adj (sterm (zsub s (⟪[] | 0 | []⟫ : scopes 0 0))) n n') (ρ : @nadj {k & sterm (F := F) (Bn n) k}),
  nnest ρ < m0 -> forall Kx Mx s0 L0 HL Hx Hx' (u : F n Kx),
  hb b L0 (skleisli (refocus (Bn n) Kx) L0 (gapply0 (Bn n) ρ Kx Mx s0 L0 HL Hx) here u)
  = skleisli (refocus (Bn n') Kx) L0
      (gapply0 (Bn n') (nmap (@pmapf (sterm (Bn n)) (sterm (Bn n')) (hb b)) ρ) Kx Mx s0 L0 HL Hx') here (hb b Kx u).
Proof.
  induction m0 as [|m0 IH]; intros n n' b ρ Hn Kx Mx s0 L0 HL Hx Hx' u; [lia|].
  refine (c_move _ _ _ _ _ commute_ok (pair ⟪[] | n | []⟫ Kx : two 0 0) (pair n' L0) (apply (zsub s (⟪[] | n | []⟫ : scopes 0 0)) b)
            (fun K L y v => gapply0 (Bn n) ρ Kx Mx s0 L0 HL Hx (zj0 K) L (jto0 y) v)
            (fun K L y v => gapply0 (Bn n') (nmap (@pmapf (sterm (Bn n)) (sterm (Bn n')) (hb b)) ρ) Kx Mx s0 L0 HL Hx' (zj0 K) L (jto0 y) v)
            _ (pair ⟪[] | n | []⟫ Kx : two 0 0) (pair n' L0) (shere2 SR 0) u).
  intros K L X v.
  destruct K as [[Kl0 [nK Kr0]] kK], L as [Li Lj]; destruct Kl0, Kr0.
  cbv beta.
  rewrite (gapply0_natural WF10 (Bn n) ρ Kx Mx s0 L0 HL Hx (jto0 (vjL SR 0 X)) v).
  rewrite (gapply0_natural WF10 (Bn n') _ Kx Mx s0 L0 HL Hx' (jto0 (vjR SR 0 X)) v).
  unfold wk_with; change (wks_of ok10) with wks10.
  repeat match goal with |- context [wks10 ?a ?b ?c ?d ?e1 ?f1 ?g1 ?h1] => rewrite (wks10_xsh a b c d e1 f1 g1 h1) end.
  match goal with |- kx _ _ _ _ _ _ (xsh SR 0 ?Z ?d ?E ?u) = _ =>
    rewrite (xsh_dd SR 0 Z d (ext_depth (main (viR SR 0 X))) E (ext_depth_K (main (viR SR 0 X))) u u (depth_inp _) eq_refl) end.
  etransitivity; [exact (fsub_y10 b (viR SR 0 X) _)|].
  match goal with |- xsh SR 0 ?Z1 ?d1 ?E1 ?u1 = xsh SR 0 ?Z2 ?d2 ?E2 ?u2 =>
    change (xsh SR 0 Z1 d1 E1 u1 = xsh SR 0 Z1 d2 E2 u2); apply (xsh_dd SR 0); [exact (eq_sym (depth_out _))|] end.
  set (e := main (jto0 (vjL SR 0 X))).
  match goal with |- context [dof ?m] => lazymatch m with context [vjR] => change m with e end end.
  match goal with |- context [dof ?m] => lazymatch m with context [vjL] => change m with e end end.
  pose proof (Is_true_s_elim Hx) as Hx0.
  destruct (option_cases (v_label (var_raw v))) as [[y El]|El];
    [|destruct (lt_dec (v_index (var_raw v)) (ext_depth e)) as [Hi|Hi]].
  2: { pose proof (W_inner e _ El Hi) as H.
       rewrite (gapply0_inner (Bn n) ρ Kx Mx s0 L0 HL Hx (dof e) v H El Hi),
               (gapply0_inner (Bn n') _ Kx Mx s0 L0 HL Hx' (dof e) v H El Hi).
       apply hb_var. }
  all: assert (Hr : outer (ext_depth e) (var_raw v)) by (unfold outer; intros; first [lia|congruence]).
  all: pose proof (outer_down_wf e v Hr) as Hv'.
  all: pose proof (napply_nmap (@pmapf (sterm (Bn n)) (sterm (Bn n')) (hb b)) ρ (down (ext_depth e) (var_raw v))) as En.
  all: destruct (napply ρ (down (ext_depth e) (var_raw v))) as [w|[u0 ρ']] eqn:E; cbn [resmap] in En.
  1,3: assert (H : Is_true_s (wf_var Lj (up (s0 + ext_depth e) w)))
         by (apply Is_true_s_intro, (pay_var_wf ρ Kx Mx s0 L0 e (down (ext_depth e) (var_raw v)) w Hx0);
             [apply Nat.eqb_eq, Is_true_s_elim, HL|exact Hv'|exact E]);
       rewrite (gapply0_var (Bn n) ρ Kx Mx s0 L0 HL Hx (dof e) v w H Hr E),
               (gapply0_var (Bn n') _ Kx Mx s0 L0 HL Hx' (dof e) v w H Hr En);
       apply hb_var.
  all: assert (Hρ : Is_true_s (aok (projT1 u0) Mx ρ')) by (apply Is_true_s_intro, (pay_payload_ok ρ Kx Mx _ u0 ρ' Hx0 Hv' E)).
  all: assert (Hρ'' : Is_true_s (aok (projT1 u0) Mx (nmap (@pmapf (sterm (Bn n)) (sterm (Bn n')) (hb b)) ρ')))
         by (apply Is_true_s_intro; rewrite aok_nmap; exact (Is_true_s_elim Hρ)).
  all: pose proof (W_HL Mx s0 e HL) as HL1.
  all: rewrite (gapply0_pay (Bn n) ρ Kx Mx s0 L0 HL Hx (dof e) v u0 ρ' HL1 Hρ Hr E).
  all: rewrite (gapply0_pay (Bn n') _ Kx Mx s0 L0 HL Hx' (dof e) v (pmapf (hb b) u0) (nmap (pmapf (hb b)) ρ') HL1 Hρ'' Hr En).
  all: do 2 match goal with |- context [?t] => lazymatch t with wk_with _ (dof ?e1) ?k ?u1 =>
         let H := fresh in assert (H : t = u1) by exact (@wk_dof 1 0 F kp sy10 ok10 WF10 _ _ _ _ _ e1 k u1); rewrite H; clear H end end.
  all: assert (Hlt : nnest ρ' < m0) by (pose proof (napply_depth_aok _ _ _ _ _ _ Hx0 E); lia).
  all: exact (IH n n' b ρ' Hlt (projT1 u0) Mx _ _ HL1 Hρ Hρ'' (projT2 u0)).
Qed.

(** A term substitution, then the other sort's: the other sort's, then
    the term substitution with its payloads mapped by it. *)
Theorem comm10_sub0 {n n' K K'} (b : adj (sterm (zsub s (⟪[] | 0 | []⟫ : scopes 0 0))) n n')
    (a : adj (sterm (F := F) (Bn n)) K K') (t : F n K) :
  hb b K' (sub0 (Bn n) K K' a t) = sub0 (Bn n') K K' (pmap (hb b) a) (hb b K t).
Proof.
  unfold sub0.
  rewrite (apply_gapply0 (Bn n) a top_HL (top_aok a)), (apply_gapply0 (Bn n') (pmap (hb b) a) top_HL (top_aok (pmap (hb b) a))).
  exact (comm10_gapply0 (S (nnest (radj_n (adj_raw a)))) n n' b _ (Nat.lt_succ_diag_r _) K K' 0 K' top_HL (top_aok a) (top_aok (pmap (hb b) a)) t).
Qed.

End W10.

(** ** One other sort, to the right

    As to the left ([W10]), the other sort's zipper the right-hand frame
    ([frmR]) and the pair's law at a sort to the right ([SL]). *)
Section W01.

Context {F : arity (radd 0 2)} {kp : SortKleisli 0 1 F} (tv : forall K, var (focus K) -> F @ K).
Context {s : mask} {C : arity (radd (lkept s 0) (S (rkept s 0 0)))} {kx : IKl (a := 0) (b := 0) SL 0 s C F}
  {kc : SortKleisli (lkept s 0) (rkept s 0 0) C} {sc : SortSyntax (lkept s 0) (rkept s 0 0) C} {kxl : IKlLaws SL 0 kx}.

Local Notation ctv := (@svar _ _ C kc sc).
Local Notation LX := (@ikl_ok _ _ _ _ _ _ _ kx _ _ kxl).

(** The substituted sort's zipper as the other sort's two-hole zipper. *)
Definition z01 (Kl : vec 0) (k : nat) (Kr : vec 1) : two 0 0 := pair (pair Kl (pair (first Kr) (second Kr))) k.

Definition ok01 : OtherKl 0 1 F := (tt, (OkEntry s C kc sc kx, tt)).

Definition wks01 : forall Kl Kl' Kr Kr', wit 0 Kl Kl Kl' Kl' -> wit 1 Kr Kr Kr' Kr' ->
    forall k, F @ zat Kl k Kr -> F @ zat Kl' k Kr' := wks_of ok01.

Lemma wks01_xsh Kl Kl' Kr Kr' wl (wr : wit 1 Kr Kr Kr' Kr') k u :
  wks01 Kl Kl' Kr Kr' wl wr k u = xsh SL 0 (z01 Kl k Kr) (ext_depth (first wr)) (ext_depth_K (first wr)) u.
Proof. destruct Kr as [n []], Kr' as [n' []], Kl, Kl'; reflexivity. Qed.

Lemma wks_of01_xsh Kl Kl' Kr Kr' wl (wr : wit 1 Kr Kr Kr' Kr') k u :
  wks_of ok01 Kl Kl' Kr Kr' wl wr k u = xsh SL 0 (z01 Kl k Kr) (ext_depth (first wr)) (ext_depth_K (first wr)) u.
Proof. exact (wks01_xsh Kl Kl' Kr Kr' wl wr k u). Qed.

Lemma wks01_here Kl Kr k u : wks01 Kl Kl Kr Kr (whome 0 Kl Kl) (whome 1 Kr Kr) k u = u.
Proof. exact (eq_trans (wks01_xsh Kl Kl Kr Kr (whome 0 Kl Kl) (whome 1 Kr Kr) k u) (xsh_0 SL 0 (z01 Kl k Kr) _ u)). Qed.

Lemma wks01_app (Kl Kl' Kl'' : vec 0) (Kr Kr' Kr'' : vec 1) wl1 wl2 wr1 wr2 k u :
  wks01 Kl Kl'' Kr Kr'' (wapp 0 _ _ _ _ _ _ wl1 wl2) (wapp 1 _ _ _ _ _ _ wr1 wr2) k u
  = wks01 Kl' Kl'' Kr' Kr'' wl2 wr2 k (wks01 Kl Kl' Kr Kr' wl1 wr1 k u).
Proof.
  rewrite (wks01_xsh Kl Kl'' Kr Kr'' _ _ k u), (wks01_xsh Kl Kl' Kr Kr' wl1 wr1 k u),
    (wks01_xsh Kl' Kl'' Kr' Kr'' wl2 wr2 k).
  destruct Kr as [n []], Kr' as [n' []], Kr'' as [n'' []], Kl, Kl', Kl'', wr1 as [e1 []], wr2 as [e2 []].
  cbn [wapp first].
  refine (eq_trans _ (eq_sym (xsh_xsh SL 0 (z01 tt k (pair n tt)) (ext_depth e2) (ext_depth e1) _ _
             (eq_trans (ext_depth_K (ext_app e1 e2)) (f_equal (fun q => q + n) (ext_depth_app e1 e2))) u))).
  apply (xsh_d SL 0); apply ext_depth_app.
Qed.

Context {cm : Commute (a := 0) (b := 0) SL 0 F tv}.

Lemma wks01_var (Kl Kl' : vec 0) (Kr Kr' : vec 1) (wl : wit 0 Kl Kl Kl' Kl') (wr : wit 1 Kr Kr Kr' Kr') k (v : var k) :
  wks01 Kl Kl' Kr Kr' wl wr k (tv (zat Kl k Kr) v) = tv (zat Kl' k Kr') v.
Proof.
  destruct Kr as [n []], Kr' as [n' []], Kl, Kl', wr as [e []].
  exact (c_var _ _ _ _ _ commute_ok (z01 tt k (pair n tt)) n' (shift_m C ctv (B := zsub s (first (z01 tt k (pair n tt)))) (ext_depth e) (ext_depth_K e))
           (z01 tt k (pair n tt)) n' here v).
Qed.

Section Kl.
Context (n n' k l : nat) (e : ext n n n' n') (h : forall k2 l2, ext k l k2 l2 -> var k2 -> F @ zat (tt : vec 0) l2 (pair n tt : vec 1)).

Let B := z01 tt k (pair n tt).
Let g := shift_m C ctv (B := zsub s (first B)) (ext_depth e) (ext_depth_K e).
Let f : ymorph SL 0 (fun K : two 0 0 => F @ zi SL 0 K) B l :=
  fun K L y v => wkm_with (na := 0) (nb := 1) wks01 (B := zat (tt : vec 0) k (pair n tt : vec 1)) h (zjL0 K) L (jtoL0 y) v.
Let f' : ymorph SL 0 (fun K : two 0 0 => F @ zi SL 0 K) (setx B n') l :=
  fun K L y v => wkm_with (na := 0) (nb := 1) wks01 (B := zat (tt : vec 0) k (pair n' tt : vec 1))
                   (fun k2 l2 e2 v => wks01 tt tt (pair n tt) (pair n' tt) tt (pair e tt) l2 (h k2 l2 e2 v)) (zjL0 K) L (jtoL0 y) v.

Lemma wks01_kl_hyp K L (X : step2 SL 0 B (pair n' l) K L) v :
  kx (sety B l) n' g (sety K (second L)) (first L) (viR SL 0 X) (f K (second L) (vjL SL 0 X) v)
  = f' (setx K (first L)) (second L) (vjR SL 0 X) v.
Proof.
  destruct K as [[Kl0 [nK Kr0]] kK], L as [Li Lj]; destruct Kl0, Kr0.
  unfold f, f'; cbv beta delta [wkm_with wk_with].
  repeat match goal with |- context [wks01 ?a ?b ?c ?d ?e1 ?f1 ?g1 ?h1] => rewrite (wks01_xsh a b c d e1 f1 g1 h1) end.
  match goal with |- kx _ _ _ _ _ _ (xsh SL 0 ?Z ?d ?E ?u) = _ =>
    rewrite (xsh_dd SL 0 Z d (ext_depth (main (viR SL 0 X))) E (ext_depth_K (main (viR SL 0 X))) u u (depth_inp _) eq_refl) end.
  etransitivity; [exact (xsh_y SL 0 (sety B l) (sety (pair ⟪[] | nK | []⟫ kK : two 0 0) Lj) (ext_depth e) (ext_depth_K e) (viR SL 0 X) _)|].
  match goal with |- xsh SL 0 ?Z1 ?d1 ?E1 ?u1 = xsh SL 0 ?Z2 ?d2 ?E2 ?u2 =>
    change (xsh SL 0 Z1 d1 E1 u1 = xsh SL 0 Z1 d2 E2 u2); apply (xsh_dd SL 0); [exact (eq_sym (depth_out _))|] end.
  match goal with |- xsh SL 0 ?Z1 ?d1 ?E1 ?u1 = xsh SL 0 ?Z2 ?d2 ?E2 ?u2 =>
    change (xsh SL 0 Z1 d1 E1 u1 = xsh SL 0 Z1 d2 E2 u2); apply (xsh_dd SL 0); reflexivity end.
Qed.

End Kl.

Lemma wks01_kleisli (Kl Kl' : vec 0) (Kr Kr' : vec 1) wl wr k l (h : forall k2 l2, ext k l k2 l2 -> var k2 -> F @ zat Kl l2 Kr) T :
  wks01 Kl Kl' Kr Kr' wl wr l (skleisli (zat Kl k Kr) l (wkm_with (na := 0) (nb := 1) wks01 (B := zat Kl k Kr) h) here T)
  = skleisli (zat Kl' k Kr') l
      (wkm_with (na := 0) (nb := 1) wks01 (B := zat Kl' k Kr') (fun k2 l2 e v => wks01 Kl Kl' Kr Kr' wl wr l2 (h k2 l2 e v))) here
      (wks01 Kl Kl' Kr Kr' wl wr k T).
Proof.
  destruct Kr as [n []], Kr' as [n' []], Kl, Kl', wr as [e []], wl.
  exact (c_move _ _ _ _ _ commute_ok (z01 tt k (pair n tt)) (pair n' l) _ _ _ (wks01_kl_hyp n n' k l e h)
           (z01 tt k (pair n tt)) (pair n' l) (shere2 SL 0) T).
Qed.

(** The weakening's facts, for a family with one other sort, to the right. *)
Lemma w01_facts : wk_facts F tv kp (wks_of ok01).
Proof.
  split; [exact wks01_here|split; [exact wks01_app|split; [exact wks01_var|]]].
  intros Kl Kl' Kr Kr' wl wr k l h T; exact (wks01_kleisli Kl Kl' Kr Kr' wl wr k l h T).
Qed.

(** *** The other sort's substitution moves past this sort's

    As to the left ([comm10_sub0]). *)

Context {okc : OtherKl (lkept s 0) (rkept s 0 0) C} (WFc : wk_facts C ctv kc (wks_of okc)).

Definition hb01 {n n'} (b : adj (sterm (zsub s (⟪[] | 0 | []⟫ : scopes 0 0))) n n') k (u : F k n) : F k n' :=
  kx (pair ⟪[] | n | []⟫ k : two 0 0) n' (apply (zsub s (⟪[] | n | []⟫ : scopes 0 0)) b) (pair ⟪[] | n | []⟫ k : two 0 0) n' here u.

Lemma xsh_hb01 {n K k} (e : ext n n K K) (E : K = ext_depth e + n) (u : F k n) :
  xsh SL 0 (pair ⟪[] | n | []⟫ k : two 0 0) (ext_depth e) E u = hb01 (wkext e) k u.
Proof.
  symmetry.
  exact (il_ext _ _ _ LX (pair ⟪[] | n | []⟫ k : two 0 0) K _ _ (fun K' L' x v => apply_wkext (zsub s (⟪[] | n | []⟫ : scopes 0 0)) e x v)
           (pair ⟪[] | n | []⟫ k : two 0 0) K here u).
Qed.

Lemma hb01_comp {n m p k} (a : adj (sterm (zsub s (⟪[] | 0 | []⟫ : scopes 0 0))) m p) (b : adj (sterm (zsub s (⟪[] | 0 | []⟫ : scopes 0 0))) n m) (u : F k n) :
  hb01 a k (hb01 b k u) = hb01 (compose a b) k u.
Proof.
  unfold hb01.
  refine (eq_trans (eq_sym (il_assoc _ _ _ LX (pair ⟪[] | n | []⟫ k : two 0 0) p m _ _ (pair ⟪[] | n | []⟫ k : two 0 0) p here u)) _).
  exact (il_ext _ _ _ LX (pair ⟪[] | n | []⟫ k : two 0 0) p _ _ (fun K L x v => apply_compose WFc (zsub s (⟪[] | n | []⟫ : scopes 0 0)) a b x v)
           (pair ⟪[] | n | []⟫ k : two 0 0) p here u).
Qed.

Lemma fk_along01 {n n' l nK nK' L} (b : adj (sterm (zsub s (⟪[] | 0 | []⟫ : scopes 0 0))) n n')
    (y : descent 1 0 (zi SL 0 (pair ⟪[] | n | []⟫ l : two 0 0)) n' (zi SL 0 (pair ⟪[] | nK | []⟫ L : two 0 0)) nK') (t : F L nK) :
  kx (pair ⟪[] | n | []⟫ l : two 0 0) n' (apply (zsub s (⟪[] | n | []⟫ : scopes 0 0)) b) (pair ⟪[] | nK | []⟫ L : two 0 0) nK' y t
  = hb01 (lifte (main y) b) L t.
Proof.
  rewrite <- (fapp_here_r y) at 1.
  refine (eq_trans (eq_sym (il_rebase _ _ _ LX _ _ _ (pair ⟪[] | nK | []⟫ L : two 0 0) nK' y (pair ⟪[] | nK | []⟫ L : two 0 0) nK' here t)) _).
  unfold hb01.
  apply (il_ext _ _ _ LX); intros K2 L2 z v; unfold rebase_m.
  replace (restrict s (jfree SL 0 y)) with (dof (B := zsub s (⟪[] | n | []⟫ : scopes 0 0)) (main y))
    by (destruct y as [[el []] [e []]]; reflexivity).
  exact (apply_lifte_rebase WFc (zsub s (⟪[] | n | []⟫ : scopes 0 0)) (main y) b z v).
Qed.

Lemma fsub_y01 {n n' l nK nK' L} (b : adj (sterm (zsub s (⟪[] | 0 | []⟫ : scopes 0 0))) n n')
    (y : descent 1 0 (zi SL 0 (pair ⟪[] | n | []⟫ l : two 0 0)) n' (zi SL 0 (pair ⟪[] | nK | []⟫ L : two 0 0)) nK') (u : F L n) :
  kx (pair ⟪[] | n | []⟫ l : two 0 0) n' (apply (zsub s (⟪[] | n | []⟫ : scopes 0 0)) b) (pair ⟪[] | nK | []⟫ L : two 0 0) nK' y
     (xsh SL 0 (pair ⟪[] | n | []⟫ L : two 0 0) (ext_depth (main y)) (ext_depth_K (main y)) u)
  = xsh SL 0 (pair ⟪[] | n' | []⟫ L : two 0 0) (ext_depth (main y)) (ext_depth_L (main y)) (hb01 b L u).
Proof.
  refine (eq_trans (fk_along01 b y _) _).
  set (e := main y).
  rewrite (xsh_dd SL 0 (pair ⟪[] | n | []⟫ L : two 0 0) _ (ext_depth (ext_inp e)) _ (ext_depth_K (ext_inp e)) u u (eq_sym (depth_inp e)) eq_refl), xsh_hb01.
  rewrite (xsh_dd SL 0 (pair ⟪[] | n' | []⟫ L : two 0 0) _ (ext_depth (ext_out e)) _ (ext_depth_K (ext_out e)) (hb01 b L u) (hb01 b L u) (eq_sym (depth_out e)) eq_refl), xsh_hb01.
  rewrite !hb01_comp.
  f_equal; exact (lifte_wkext e b (ext_inp e) (ext_out e) (depth_inp e) (depth_out e)).
Qed.

Context (LF : sort_laws 0 1 F tv kp).
#[local] Instance sy01 : SortSyntax 0 1 F := {| svar := tv; slaws := LF |}.
#[local] Existing Instance ok01.
Let WF01 : wk_facts F (@svar _ _ F kp sy01) kp (wks_of ok01) := w01_facts.

Local Notation Bn n := (⟪[] | 0 | [n]⟫ : scopes 0 1).

Lemma hb01_var {n n' k} (b : adj (sterm (zsub s (⟪[] | 0 | []⟫ : scopes 0 0))) n n') (v : var k) :
  hb01 b k (tv (zat (tt : vec 0) k (pair n tt : vec 1)) v) = tv (zat (tt : vec 0) k (pair n' tt : vec 1)) v.
Proof.
  exact (c_var _ _ _ _ _ commute_ok (pair ⟪[] | n | []⟫ k : two 0 0) n' (apply (zsub s (⟪[] | n | []⟫ : scopes 0 0)) b)
           (pair ⟪[] | n | []⟫ k : two 0 0) n' here v).
Qed.

Lemma comm01_gapply0 m0 : forall n n' (b : adj (sterm (zsub s (⟪[] | 0 | []⟫ : scopes 0 0))) n n') (ρ : @nadj {k & sterm (F := F) (Bn n) k}),
  nnest ρ < m0 -> forall Kx Mx s0 L0 HL Hx Hx' (u : F Kx n),
  hb01 b L0 (skleisli (refocus (Bn n) Kx) L0 (gapply0 (Bn n) ρ Kx Mx s0 L0 HL Hx) here u)
  = skleisli (refocus (Bn n') Kx) L0
      (gapply0 (Bn n') (nmap (@pmapf (sterm (Bn n)) (sterm (Bn n')) (hb01 b)) ρ) Kx Mx s0 L0 HL Hx') here (hb01 b Kx u).
Proof.
  induction m0 as [|m0 IH]; intros n n' b ρ Hn Kx Mx s0 L0 HL Hx Hx' u; [lia|].
  refine (c_move _ _ _ _ _ commute_ok (pair ⟪[] | n | []⟫ Kx : two 0 0) (pair n' L0) (apply (zsub s (⟪[] | n | []⟫ : scopes 0 0)) b)
            (fun K L y v => gapply0 (Bn n) ρ Kx Mx s0 L0 HL Hx (zjL0 K) L (jtoL0 y) v)
            (fun K L y v => gapply0 (Bn n') (nmap (@pmapf (sterm (Bn n)) (sterm (Bn n')) (hb01 b)) ρ) Kx Mx s0 L0 HL Hx' (zjL0 K) L (jtoL0 y) v)
            _ (pair ⟪[] | n | []⟫ Kx : two 0 0) (pair n' L0) (shere2 SL 0) u).
  intros K L X v.
  destruct K as [[Kl0 [nK Kr0]] kK], L as [Li Lj]; destruct Kl0, Kr0.
  cbv beta.
  rewrite (gapply0_natural WF01 (Bn n) ρ Kx Mx s0 L0 HL Hx (jtoL0 (vjL SL 0 X)) v).
  rewrite (gapply0_natural WF01 (Bn n') _ Kx Mx s0 L0 HL Hx' (jtoL0 (vjR SL 0 X)) v).
  unfold wk_with; change (wks_of ok01) with wks01.
  repeat match goal with |- context [wks01 ?a ?b ?c ?d ?e1 ?f1 ?g1 ?h1] => rewrite (wks01_xsh a b c d e1 f1 g1 h1) end.
  match goal with |- kx _ _ _ _ _ _ (xsh SL 0 ?Z ?d ?E ?u) = _ =>
    rewrite (xsh_dd SL 0 Z d (ext_depth (main (viR SL 0 X))) E (ext_depth_K (main (viR SL 0 X))) u u (depth_inp _) eq_refl) end.
  etransitivity; [exact (fsub_y01 b (viR SL 0 X) _)|].
  match goal with |- xsh SL 0 ?Z1 ?d1 ?E1 ?u1 = xsh SL 0 ?Z2 ?d2 ?E2 ?u2 =>
    change (xsh SL 0 Z1 d1 E1 u1 = xsh SL 0 Z1 d2 E2 u2); apply (xsh_dd SL 0); [exact (eq_sym (depth_out _))|] end.
  set (e := main (jtoL0 (vjL SL 0 X))).
  match goal with |- context [dof ?m] => lazymatch m with context [vjR] => change m with e end end.
  match goal with |- context [dof ?m] => lazymatch m with context [vjL] => change m with e end end.
  pose proof (Is_true_s_elim Hx) as Hx0.
  destruct (option_cases (v_label (var_raw v))) as [[y El]|El];
    [|destruct (lt_dec (v_index (var_raw v)) (ext_depth e)) as [Hi|Hi]].
  2: { pose proof (W_inner e _ El Hi) as H.
       rewrite (gapply0_inner (Bn n) ρ Kx Mx s0 L0 HL Hx (dof e) v H El Hi),
               (gapply0_inner (Bn n') _ Kx Mx s0 L0 HL Hx' (dof e) v H El Hi).
       apply hb01_var. }
  all: assert (Hr : outer (ext_depth e) (var_raw v)) by (unfold outer; intros; first [lia|congruence]).
  all: pose proof (outer_down_wf e v Hr) as Hv'.
  all: pose proof (napply_nmap (@pmapf (sterm (Bn n)) (sterm (Bn n')) (hb01 b)) ρ (down (ext_depth e) (var_raw v))) as En.
  all: destruct (napply ρ (down (ext_depth e) (var_raw v))) as [w|[u0 ρ']] eqn:E; cbn [resmap] in En.
  1,3: assert (H : Is_true_s (wf_var Lj (up (s0 + ext_depth e) w)))
         by (apply Is_true_s_intro, (pay_var_wf ρ Kx Mx s0 L0 e (down (ext_depth e) (var_raw v)) w Hx0);
             [apply Nat.eqb_eq, Is_true_s_elim, HL|exact Hv'|exact E]);
       rewrite (gapply0_var (Bn n) ρ Kx Mx s0 L0 HL Hx (dof e) v w H Hr E),
               (gapply0_var (Bn n') _ Kx Mx s0 L0 HL Hx' (dof e) v w H Hr En);
       apply hb01_var.
  all: assert (Hρ : Is_true_s (aok (projT1 u0) Mx ρ')) by (apply Is_true_s_intro, (pay_payload_ok ρ Kx Mx _ u0 ρ' Hx0 Hv' E)).
  all: assert (Hρ'' : Is_true_s (aok (projT1 u0) Mx (nmap (@pmapf (sterm (Bn n)) (sterm (Bn n')) (hb01 b)) ρ')))
         by (apply Is_true_s_intro; rewrite aok_nmap; exact (Is_true_s_elim Hρ)).
  all: pose proof (W_HL Mx s0 e HL) as HL1.
  all: rewrite (gapply0_pay (Bn n) ρ Kx Mx s0 L0 HL Hx (dof e) v u0 ρ' HL1 Hρ Hr E).
  all: rewrite (gapply0_pay (Bn n') _ Kx Mx s0 L0 HL Hx' (dof e) v (pmapf (hb01 b) u0) (nmap (pmapf (hb01 b)) ρ') HL1 Hρ'' Hr En).
  all: do 2 match goal with |- context [?t] => lazymatch t with wk_with _ (dof ?e1) ?k ?u1 =>
         let H := fresh in assert (H : t = u1) by exact (@wk_dof 0 1 F kp sy01 ok01 WF01 _ _ _ _ _ e1 k u1); rewrite H; clear H end end.
  all: assert (Hlt : nnest ρ' < m0) by (pose proof (napply_depth_aok _ _ _ _ _ _ Hx0 E); lia).
  all: exact (IH n n' b ρ' Hlt (projT1 u0) Mx _ _ HL1 Hρ Hρ'' (projT2 u0)).
Qed.

Theorem comm01_sub0 {n n' K K'} (b : adj (sterm (zsub s (⟪[] | 0 | []⟫ : scopes 0 0))) n n')
    (a : adj (sterm (F := F) (Bn n)) K K') (t : F K n) :
  hb01 b K' (sub0 (Bn n) K K' a t) = sub0 (Bn n') K K' (pmap (hb01 b) a) (hb01 b K t).
Proof.
  unfold sub0.
  rewrite (apply_gapply0 (Bn n) a top_HL (top_aok a)), (apply_gapply0 (Bn n') (pmap (hb01 b) a) top_HL (top_aok (pmap (hb01 b) a))).
  exact (comm01_gapply0 (S (nnest (radj_n (adj_raw a)))) n n' b _ (Nat.lt_succ_diag_r _) K K' 0 K' top_HL (top_aok a) (top_aok (pmap (hb01 b) a)) t).
Qed.

End W01.


(** ** Two other sorts, to the left

    The nearer ([n]: left position 0, its zipper with the substituted
    sort right next to it) and the farther ([f]: left position 1, the
    nearer sort between).  A payload is weakened along the nearer sort's
    binders, then the farther's; the two shifts move past each other by
    the farther sort's law past the nearer on the family ([Swap20], from
    their [CommuteF] instance). *)
Section W20.

Context {F : arity (radd 2 1)} {kp : SortKleisli 2 0 F} (tv : forall K, var (focus K) -> F @ K).
Context {sn : mask} {Cn : arity (radd (lkept sn 1) (S (rkept sn 1 0)))} {kn : IKl (a := 1) (b := 0) SR 0 sn Cn F}
  {kcn : SortKleisli (lkept sn 1) (rkept sn 1 0) Cn} {scn : SortSyntax (lkept sn 1) (rkept sn 1 0) Cn} {knl : IKlLaws SR 0 kn}.
Context {sf : mask} {Cf : arity (radd (lkept sf 0) (S (rkept sf 0 1)))} {kf : IKl (a := 0) (b := 1) SR 1 sf Cf F}
  {kcf : SortKleisli (lkept sf 0) (rkept sf 0 1) Cf} {scf : SortSyntax (lkept sf 0) (rkept sf 0 1) Cf} {kfl : IKlLaws SR 1 kf}.

Local Notation LN := (@ikl_ok _ _ _ _ _ _ _ kn _ _ knl).
Local Notation LF' := (@ikl_ok _ _ _ _ _ _ _ kf _ _ kfl).
Local Notation ctn := (@svar _ _ Cn kcn scn).
Local Notation ctf := (@svar _ _ Cf kcf scf).

(** The substituted sort's zipper as each other sort's two-hole zipper. *)
Definition zn (Kl : vec 2) (k : nat) (Kr : vec 0) : two 1 0 := pair (pair (second Kl) (pair (first Kl) Kr)) k.
Definition zf (Kl : vec 2) (k : nat) (Kr : vec 0) : two 0 1 :=
  pair (pair (second (second Kl)) (pair (first (second Kl)) (pair (first Kl) Kr))) k.

(** Each other sort's shift. *)
Definition pn (Kl : vec 2) (n' : nat) k (Kr : vec 0) (e : ext (first Kl) (first Kl) n' n') (u : F @ zat Kl k Kr)
    : F @ zat (pair n' (second Kl) : vec 2) k Kr :=
  xsh SR 0 (kx := kn) (zn Kl k Kr) (ext_depth e) (ext_depth_K e) u.

Definition pf (Kl : vec 2) (f' : nat) k (Kr : vec 0) (e : ext (first (second Kl)) (first (second Kl)) f' f') (u : F @ zat Kl k Kr)
    : F @ zat (pair (first Kl) (pair f' (second (second Kl))) : vec 2) k Kr :=
  xsh SR 1 (kx := kf) (zf Kl k Kr) (ext_depth e) (ext_depth_K e) u.

(** The family's other-sort functions: these two. *)
Definition ok20 : OtherKl 2 0 F := ((OkEntry sn Cn kcn scn kn, (OkEntry sf Cf kcf scf kf, tt)), tt).

Definition wks20 : forall Kl Kl' Kr Kr', wit 2 Kl Kl Kl' Kl' -> wit 0 Kr Kr Kr' Kr' ->
    forall k, F @ zat Kl k Kr -> F @ zat Kl' k Kr' := wks_of ok20.

(** The nearer sort's shift, then the farther's. *)
Lemma wks20_eq Kl Kl' Kr Kr' (wl : wit 2 Kl Kl Kl' Kl') wr k u :
  wks20 Kl Kl' Kr Kr' wl wr k u
  = pf (pair (first Kl') (second Kl) : vec 2) (first (second Kl')) k Kr (first (second wl)) (pn Kl (first Kl') k Kr (first wl) u).
Proof. destruct Kl as [n [f []]], Kl' as [n' [f' []]], Kr, Kr'; reflexivity. Qed.

(** With the sides' units written out, the weakening is that by
    computation. *)
Ltac wks20_unfold :=
  repeat match goal with x : vec 0 |- _ => destruct x | x : unit |- _ => destruct x end;
  repeat match goal with |- context [wks20 ?Kl ?Kl' ?Kr ?Kr' ?wl ?wr ?k ?u] =>
    change (wks20 Kl Kl' Kr Kr' wl wr k u)
      with (pf (pair (first Kl') (second Kl) : vec 2) (first (second Kl')) k Kr (first (second wl)) (pn Kl (first Kl') k Kr (first wl) u))
  end.

Lemma pn_xsh Kl n' k Kr e u : pn Kl n' k Kr e u = xsh SR 0 (kx := kn) (zn Kl k Kr) (ext_depth e) (ext_depth_K e) u.
Proof. reflexivity. Qed.

Lemma pf_xsh Kl f' k Kr e u : pf Kl f' k Kr e u = xsh SR 1 (kx := kf) (zf Kl k Kr) (ext_depth e) (ext_depth_K e) u.
Proof. reflexivity. Qed.

(** The farther sort's shift moves past the nearer's (lifted) one: a
    hypothesis here, proved below from the pairs' commuting laws. *)
Definition swap20_stmt : Prop :=
  forall (n n' f f' k : nat) (Kr : vec 0) c d (E : n' = d + n) (φ : ext f f f' f')
             (u : F @ zat (pair n (pair f tt) : vec 2) k Kr),
    xshc SR 0 (kx := kn) (zn (pair n (pair f' tt)) k Kr) c d E (pf (pair n (pair f tt)) f' k Kr φ u)
    = pf (pair n' (pair f tt)) f' k Kr φ (xshc SR 0 (kx := kn) (zn (pair n (pair f tt)) k Kr) c d E u).

Context (sw : swap20_stmt) {cn : Commute (a := 1) (b := 0) SR 0 F (kx := kn) tv} {cf : Commute (a := 0) (b := 1) SR 1 F (kx := kf) tv}.

Lemma pn_here Kl k Kr u : pn Kl (first Kl) k Kr ext_here u = u.
Proof. exact (eq_trans (pn_xsh Kl (first Kl) k Kr ext_here u) (xsh_0 SR 0 (kx := kn) (zn Kl k Kr) _ u)). Qed.

Lemma pf_here Kl k Kr u : pf Kl (first (second Kl)) k Kr ext_here u = u.
Proof. exact (eq_trans (pf_xsh Kl (first (second Kl)) k Kr ext_here u) (xsh_0 SR 1 (kx := kf) (zf Kl k Kr) _ u)). Qed.

Lemma wks20_here Kl Kr k u : wks20 Kl Kl Kr Kr (whome 2 Kl Kl) (whome 0 Kr Kr) k u = u.
Proof.
  destruct Kl as [n [f []]]; wks20_unfold; cbn [whome first second].
  rewrite pn_here; exact (pf_here (pair n (pair f tt)) k _ u).
Qed.

(** The two other sorts' shifts move past each other. *)
Lemma pf_pn (n n' f f' k : nat) (Kr : vec 0) (en : ext n n n' n') (ef : ext f f f' f') (u : F @ zat (pair n (pair f tt) : vec 2) k Kr) :
  pn (pair n (pair f' tt)) n' k Kr en (pf (pair n (pair f tt)) f' k Kr ef u)
  = pf (pair n' (pair f tt)) f' k Kr ef (pn (pair n (pair f tt)) n' k Kr en u).
Proof.
  rewrite !pn_xsh, <- !(xshc_0 SR 0 (kx := kn)).
  exact (sw n n' f f' k Kr 0 (ext_depth en) (ext_depth_K en) ef u).
Qed.

Lemma wks20_app (Kl Kl' Kl'' : vec 2) (Kr Kr' Kr'' : vec 0) wl1 wl2 wr1 wr2 k u :
  wks20 Kl Kl'' Kr Kr'' (wapp 2 _ _ _ _ _ _ wl1 wl2) (wapp 0 _ _ _ _ _ _ wr1 wr2) k u
  = wks20 Kl' Kl'' Kr' Kr'' wl2 wr2 k (wks20 Kl Kl' Kr Kr' wl1 wr1 k u).
Proof.
  destruct Kl as [n [f []]], Kl' as [n' [f' []]], Kl'' as [n'' [f'' []]], Kr, Kr', Kr'',
    wl1 as [en1 [ef1 []]], wl2 as [en2 [ef2 []]].
  wks20_unfold; cbn [wapp first second].
  rewrite (pf_pn n' n'' f f' k tt en2 ef1).
  rewrite !pn_xsh, !pf_xsh.
  match goal with |- xsh SR 1 ?ZL ?dL ?EL (xsh SR 0 ?ZL' ?dL' ?EL' ?u0) = xsh SR 1 ?Z1 ?d1 ?E1 (xsh SR 1 ?Z2 ?d2 ?E2 (xsh SR 0 ?Z3 ?d3 ?E3 (xsh SR 0 ?Z4 ?d4 ?E4 ?u1))) =>
    change (xsh SR 1 Z1 d1 E1 (xsh SR 1 Z2 d2 E2 (xsh SR 0 Z3 d3 E3 (xsh SR 0 Z4 d4 E4 u1))))
      with (xsh SR 1 ZL d1 E1 (xsh SR 1 ZL d2 E2 (xsh SR 0 ZL' d3 E3 (xsh SR 0 ZL' d4 E4 u1))));
    rewrite (xsh_xsh_any SR 0 (kx := kn) ZL' d3 d4 dL' E3 E4 EL' u1 (ext_depth_app en1 en2));
    exact (eq_sym (xsh_xsh_any SR 1 (kx := kf) ZL d1 d2 dL E1 E2 EL (xsh SR 0 (kx := kn) ZL' dL' EL' u1) (ext_depth_app ef1 ef2)))
  end.
Qed.

(** The other sorts' substitutions keep this sort's variables. *)
Lemma wks20_var (Kl Kl' : vec 2) (Kr Kr' : vec 0) (wl : wit 2 Kl Kl Kl' Kl') (wr : wit 0 Kr Kr Kr' Kr') k (v : var k) :
  wks20 Kl Kl' Kr Kr' wl wr k (tv (zat Kl k Kr) v) = tv (zat Kl' k Kr') v.
Proof.
  destruct Kl as [n [f []]], Kl' as [n' [f' []]], Kr, Kr', wl as [en [ef []]].
  wks20_unfold; unfold pn, pf, xsh; cbn [first second].
  match goal with |- ?h ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?inner = _ =>
    refine (eq_trans (f_equal (h a1 a2 a3 a4 a5 a6)
      (c_var _ _ _ _ _ cn (zn (pair n (pair f tt)) k tt) n' (shift_m Cn ctn (B := zsub sn (first (zn (pair n (pair f tt)) k tt))) (ext_depth en) (ext_depth_K en))
             (zn (pair n (pair f tt)) k tt) n' here v : inner = _)) _) end.
  exact (c_var _ _ _ _ _ cf (zf (pair n' (pair f tt)) k tt) f' (shift_m Cf ctf (B := zsub sf (first (zf (pair n' (pair f tt)) k tt))) (ext_depth ef) (ext_depth_K ef))
           (zf (pair n' (pair f tt)) k tt) f' here v).
Qed.

(** The nearer sort's piece moves past this sort's Kleisli function. *)
Section KlN.
Context (n n' f k l : nat) (en : ext n n n' n') (h : forall k2 l2, ext k l k2 l2 -> var k2 -> F @ zat (pair n (pair f tt) : vec 2) l2 (tt : vec 0)).

Let B := zn (pair n (pair f tt)) k tt.
Let g := shift_m Cn ctn (B := zsub sn (first B)) (ext_depth en) (ext_depth_K en).
Let fm : ymorph SR 0 (fun K : two 1 0 => F @ zi SR 0 K) B l :=
  fun K L y v => wkm_with (na := 2) (nb := 0) wks20 (B := zat (pair n (pair f tt) : vec 2) k (tt : vec 0)) h (zj0 K) L (jto0 y) v.
Let fm' : ymorph SR 0 (fun K : two 1 0 => F @ zi SR 0 K) (setx B n') l :=
  fun K L y v => wkm_with (na := 2) (nb := 0) wks20 (B := zat (pair n' (pair f tt) : vec 2) k (tt : vec 0))
                   (fun k2 l2 e2 v => pn (pair n (pair f tt)) n' l2 tt en (h k2 l2 e2 v)) (zj0 K) L (jto0 y) v.

Lemma pn_kl_hyp K L (X : step2 SR 0 B (pair n' l) K L) v :
  kn (sety B l) n' g (sety K (second L)) (first L) (viR SR 0 X) (fm K (second L) (vjL SR 0 X) v)
  = fm' (setx K (first L)) (second L) (vjR SR 0 X) v.
Proof.
  destruct K as [[[nf []] [nK []]] kK], L as [Li Lj].
  unfold fm, fm'; cbv beta delta [wkm_with wk_with]; wks20_unfold.
  assert (E' : Li = ext_depth en + nK)
    by (pose proof (ext_depth_L (main (viR SR 0 X))); pose proof (ext_depth_K (main (viR SR 0 X))); pose proof (ext_depth_K en); cbn in *; lia).
  etransitivity; [exact (xsh_along SR 0 (kx := kn) (sety B l) (sety (pair ⟪[nf] | nK | []⟫ kK : two 1 0) Lj) (ext_depth en) (ext_depth_K en) (viR SR 0 X) E' _)|].
  match goal with |- xshc SR 0 _ ?c ?d ?E (pf ?Kl1 ?fo ?k1 ?Kr1 ?phi ?u1) = _ =>
    etransitivity; [exact (sw nK Li f nf Lj tt c d E phi u1)|] end.
  match goal with |- pf ?a ?b ?c ?d ?e ?u = pf ?a' ?b' ?c' ?d' ?e' ?u' =>
    change (pf a b c d e u = pf a b c d e u'); apply f_equal end.
  repeat match goal with |- context [pn ?a ?b ?c ?d ?e ?w] => rewrite (pn_xsh a b c d e w) end.
  match goal with |- xshc SR 0 ?Z ?c ?d ?E (xsh SR 0 ?Z1 ?d1 ?E1 ?w) = xsh SR 0 ?Z2 ?d2 ?E2 (xsh SR 0 ?Z3 ?d3 ?E3 ?w') =>
    change (xshc SR 0 (kx := kn) Z c d E (xsh SR 0 (kx := kn) Z d1 E1 w) = xsh SR 0 (kx := kn) Z d2 E2 (xsh SR 0 (kx := kn) Z d3 E3 w'));
    rewrite (xsh_dd SR 0 (kx := kn) Z d1 c E1 (ext_depth_K (main (viR SR 0 X))) w w (depth_inp _) eq_refl);
    rewrite (xshc_xsh SR 0 (kx := kn) Z c d (ext_depth_K (main (viR SR 0 X))) (ext_depth_K en) E (ext_depth_L (main (viR SR 0 X))) w);
    apply (xsh_dd SR 0); [exact (eq_sym (depth_out _))|apply (xsh_dd SR 0); reflexivity]
  end.
Qed.

Lemma pn_kleisli (T : F @ zat (pair n (pair f tt) : vec 2) k (tt : vec 0)) :
  pn (pair n (pair f tt)) n' l tt en (skleisli (zat (pair n (pair f tt) : vec 2) k (tt : vec 0)) l
       (wkm_with (na := 2) (nb := 0) wks20 (B := zat (pair n (pair f tt) : vec 2) k (tt : vec 0)) h) here T)
  = skleisli (zat (pair n' (pair f tt) : vec 2) k (tt : vec 0)) l
      (wkm_with (na := 2) (nb := 0) wks20 (B := zat (pair n' (pair f tt) : vec 2) k (tt : vec 0))
         (fun k2 l2 e2 v => pn (pair n (pair f tt)) n' l2 tt en (h k2 l2 e2 v))) here
      (pn (pair n (pair f tt)) n' k tt en T).
Proof. exact (c_move _ _ _ _ _ cn B (pair n' l) g fm fm' pn_kl_hyp B (pair n' l) (shere2 SR 0) T). Qed.

End KlN.

(** The farther sort's piece moves past this sort's Kleisli function. *)
Section KlF.
Context (n f f' k l : nat) (ef : ext f f f' f') (h : forall k2 l2, ext k l k2 l2 -> var k2 -> F @ zat (pair n (pair f tt) : vec 2) l2 (tt : vec 0)).

Let B := zf (pair n (pair f tt)) k tt.
Let g := shift_m Cf ctf (B := zsub sf (first B)) (ext_depth ef) (ext_depth_K ef).
Let fm : ymorph SR 1 (fun K : two 0 1 => F @ zi SR 1 K) B l :=
  fun K L y v => wkm_with (na := 2) (nb := 0) wks20 (B := zat (pair n (pair f tt) : vec 2) k (tt : vec 0)) h
                   (zj0 (zmv K)) L (jto0 (jmv 0 y)) v.
Let fm' : ymorph SR 1 (fun K : two 0 1 => F @ zi SR 1 K) (setx B f') l :=
  fun K L y v => wkm_with (na := 2) (nb := 0) wks20 (B := zat (pair n (pair f' tt) : vec 2) k (tt : vec 0))
                   (fun k2 l2 e2 v => pf (pair n (pair f tt)) f' l2 tt ef (h k2 l2 e2 v)) (zj0 (zmv K)) L (jto0 (jmv 0 y)) v.

Lemma pf_kl_hyp K L (X : step2 SR 1 B (pair f' l) K L) v :
  kf (sety B l) f' g (sety K (second L)) (first L) (viR SR 1 X) (fm K (second L) (vjL SR 1 X) v)
  = fm' (setx K (first L)) (second L) (vjR SR 1 X) v.
Proof.
  destruct K as [[[] [fK [nK []]]] kK], L as [Li Lj].
  unfold fm, fm'; cbv beta delta [wkm_with wk_with]; wks20_unfold.
  assert (E' : Li = ext_depth ef + fK)
    by (pose proof (ext_depth_L (main (viR SR 1 X))); pose proof (ext_depth_K (main (viR SR 1 X))); pose proof (ext_depth_K ef); cbn in *; lia).
  etransitivity; [exact (xsh_along SR 1 (kx := kf) (sety B l) (sety (pair ⟪[] | fK | [nK]⟫ kK : two 0 1) Lj) (ext_depth ef) (ext_depth_K ef) (viR SR 1 X) E' _)|].
  match goal with |- _ = pf ?a ?b ?c ?d ?e (pn ?a2 ?b2 ?c2 ?d2 ?e2 (pf ?a3 ?b3 ?c3 ?d3 ?e3 ?w)) =>
    etransitivity; [|exact (f_equal (pf a b c d e) (eq_sym (pf_pn n nK f f' Lj tt e2 e3 w)))] end.
  repeat match goal with |- context [pf ?a ?b ?c ?d ?e ?w] => rewrite (pf_xsh a b c d e w) end.
  match goal with |- xshc SR 1 ?Z ?c ?d ?E (xsh SR 1 ?Z1 ?d1 ?E1 ?w) = xsh SR 1 ?Z2 ?d2 ?E2 (xsh SR 1 ?Z3 ?d3 ?E3 ?w') =>
    change (xshc SR 1 (kx := kf) Z c d E (xsh SR 1 (kx := kf) Z d1 E1 w) = xsh SR 1 (kx := kf) Z d2 E2 (xsh SR 1 (kx := kf) Z d3 E3 w'));
    rewrite (xsh_dd SR 1 (kx := kf) Z d1 c E1 (ext_depth_K (main (viR SR 1 X))) w w (depth_inp _) eq_refl);
    rewrite (xshc_xsh SR 1 (kx := kf) Z c d (ext_depth_K (main (viR SR 1 X))) (ext_depth_K ef) E (ext_depth_L (main (viR SR 1 X))) w);
    apply (xsh_dd SR 1); [exact (eq_sym (depth_out _))|apply (xsh_dd SR 1); reflexivity]
  end.
Qed.

Lemma pf_kleisli (T : F @ zat (pair n (pair f tt) : vec 2) k (tt : vec 0)) :
  pf (pair n (pair f tt)) f' l tt ef (skleisli (zat (pair n (pair f tt) : vec 2) k (tt : vec 0)) l
       (wkm_with (na := 2) (nb := 0) wks20 (B := zat (pair n (pair f tt) : vec 2) k (tt : vec 0)) h) here T)
  = skleisli (zat (pair n (pair f' tt) : vec 2) k (tt : vec 0)) l
      (wkm_with (na := 2) (nb := 0) wks20 (B := zat (pair n (pair f' tt) : vec 2) k (tt : vec 0))
         (fun k2 l2 e2 v => pf (pair n (pair f tt)) f' l2 tt ef (h k2 l2 e2 v))) here
      (pf (pair n (pair f tt)) f' k tt ef T).
Proof. exact (c_move _ _ _ _ _ cf B (pair f' l) g fm fm' pf_kl_hyp B (pair f' l) (shere2 SR 1) T). Qed.

End KlF.

Lemma wks20_kleisli (Kl Kl' : vec 2) (Kr Kr' : vec 0) wl wr k l (h : forall k2 l2, ext k l k2 l2 -> var k2 -> F @ zat Kl l2 Kr) T :
  wks20 Kl Kl' Kr Kr' wl wr l (skleisli (zat Kl k Kr) l (wkm_with (na := 2) (nb := 0) wks20 (B := zat Kl k Kr) h) here T)
  = skleisli (zat Kl' k Kr') l
      (wkm_with (na := 2) (nb := 0) wks20 (B := zat Kl' k Kr') (fun k2 l2 e v => wks20 Kl Kl' Kr Kr' wl wr l2 (h k2 l2 e v))) here
      (wks20 Kl Kl' Kr Kr' wl wr k T).
Proof.
  destruct Kl as [n [f []]], Kl' as [n' [f' []]], Kr, Kr', wl as [en [ef []]], wr.
  refine (eq_trans (f_equal (pf (pair n' (pair f tt)) f' l tt ef) (pn_kleisli n n' f k l en h T)) _).
  exact (pf_kleisli n' f f' k l ef (fun k2 l2 e2 v => pn (pair n (pair f tt)) n' l2 tt en (h k2 l2 e2 v)) _).
Qed.

(** The weakening's facts, for a family with two other sorts, to the left. *)
Lemma w20_facts : wk_facts F tv kp (wks_of ok20).
Proof.
  split; [exact wks20_here|split; [exact wks20_app|split; [exact wks20_var|]]].
  intros Kl Kl' Kr Kr' wl wr k l h T; exact (wks20_kleisli Kl Kl' Kr Kr' wl wr k l h T).
Qed.

(** Along one binder of one of the two sorts, the weakening is that
    sort's substitution (the other's, along no binders, being nothing):
    how [names] writes it. *)
Lemma wks20_far1 (n f k : nat) (u : F @ zat (pair n (pair f tt) : vec 2) k (tt : vec 0)) :
  wks_of ok20 (pair n (pair f tt)) (pair n (pair (S f) tt)) tt tt (pair ext_here (pair (ext_under ext_here) tt)) tt k u
  = pf (pair n (pair f tt)) (S f) k tt (ext_under ext_here) u.
Proof. exact (f_equal (pf (pair n (pair f tt)) (S f) k tt (ext_under ext_here)) (pn_here (pair n (pair f tt)) k tt u)). Qed.

(** The same at any scopes, as [names] finds them. *)
Lemma wks20_far (Kl : vec 2) (Kr : vec 0) f' k (e : ext (first (second Kl)) (first (second Kl)) f' f') (u : F @ zat Kl k Kr) :
  wks_of ok20 Kl (pair (first Kl) (pair f' (second (second Kl)))) Kr Kr (pair ext_here (pair e tt)) tt k u
  = pf Kl f' k Kr e u.
Proof.
  destruct Kl as [n [f []]], Kr.
  exact (f_equal (pf (pair n (pair f tt)) f' k tt e) (pn_here (pair n (pair f tt)) k tt u)).
Qed.

Lemma wks20_near (Kl : vec 2) (Kr : vec 0) n' k (e : ext (first Kl) (first Kl) n' n') (u : F @ zat Kl k Kr) :
  wks_of ok20 Kl (pair n' (second Kl)) Kr Kr (pair e (pair ext_here tt)) tt k u
  = pn Kl n' k Kr e u.
Proof. destruct Kl as [n [f []]], Kr. exact (pf_here (pair n' (pair f tt)) k tt _). Qed.

Lemma wks20_near1 (n f k : nat) (u : F @ zat (pair n (pair f tt) : vec 2) k (tt : vec 0)) :
  wks_of ok20 (pair n (pair f tt)) (pair (S n) (pair f tt)) tt tt (pair (ext_under ext_here) (pair ext_here tt)) tt k u
  = pn (pair n (pair f tt)) (S n) k tt (ext_under ext_here) u.
Proof. exact (pf_here (pair (S n) (pair f tt)) k tt _). Qed.

End W20.



(** ** Two other sorts, to the right

    As to the left ([W20]), on the right-hand frames: the nearer sort's
    shift first, then the farther's, which moves past the nearer's
    ([swap02_stmt], proved below from the pairs' laws). *)
Section W02.

Context {F : arity (radd 0 3)} {kp : SortKleisli 0 2 F} (tv : forall K, var (focus K) -> F @ K).
Context {sn : mask} {Cn : arity (radd (lkept sn 0) (S (rkept sn 0 1)))} {kn : IKl (a := 0) (b := 1) SL 0 sn Cn F}
  {kcn : SortKleisli (lkept sn 0) (rkept sn 0 1) Cn} {scn : SortSyntax (lkept sn 0) (rkept sn 0 1) Cn} {knl : IKlLaws SL 0 kn}.
Context {sf : mask} {Cf : arity (radd (lkept sf 1) (S (rkept sf 1 0)))} {kf : IKl (a := 1) (b := 0) SL 1 sf Cf F}
  {kcf : SortKleisli (lkept sf 1) (rkept sf 1 0) Cf} {scf : SortSyntax (lkept sf 1) (rkept sf 1 0) Cf} {kfl : IKlLaws SL 1 kf}.

Local Notation ctn := (@svar _ _ Cn kcn scn).
Local Notation ctf := (@svar _ _ Cf kcf scf).

(** The substituted sort's zipper as each other sort's two-hole zipper. *)
Definition zn2 (Kl : vec 0) (k : nat) (Kr : vec 2) : two 0 1 := pair (pair Kl (pair (first Kr) (second Kr))) k.
Definition zf2 (Kl : vec 0) (k : nat) (Kr : vec 2) : two 1 0 :=
  pair (pair (pair (first Kr) Kl) (pair (first (second Kr)) (second (second Kr)))) k.

(** Each other sort's shift. *)
Definition pn2 (Kr : vec 2) (n' : nat) k (Kl : vec 0) (e : ext (first Kr) (first Kr) n' n') (u : F @ zat Kl k Kr)
    : F @ zat Kl k (pair n' (second Kr) : vec 2) :=
  xsh SL 0 (kx := kn) (zn2 Kl k Kr) (ext_depth e) (ext_depth_K e) u.

Definition pf2 (Kr : vec 2) (f' : nat) k (Kl : vec 0) (e : ext (first (second Kr)) (first (second Kr)) f' f') (u : F @ zat Kl k Kr)
    : F @ zat Kl k (pair (first Kr) (pair f' (second (second Kr))) : vec 2) :=
  xsh SL 1 (kx := kf) (zf2 Kl k Kr) (ext_depth e) (ext_depth_K e) u.

Definition ok02 : OtherKl 0 2 F := (tt, (OkEntry sn Cn kcn scn kn, (OkEntry sf Cf kcf scf kf, tt))).

Definition wks02 : forall Kl Kl' Kr Kr', wit 0 Kl Kl Kl' Kl' -> wit 2 Kr Kr Kr' Kr' ->
    forall k, F @ zat Kl k Kr -> F @ zat Kl' k Kr' := wks_of ok02.

Lemma wks02_eq Kl Kl' Kr Kr' wl (wr : wit 2 Kr Kr Kr' Kr') k u :
  wks02 Kl Kl' Kr Kr' wl wr k u
  = pf2 (pair (first Kr') (second Kr) : vec 2) (first (second Kr')) k Kl (first (second wr)) (pn2 Kr (first Kr') k Kl (first wr) u).
Proof. destruct Kr as [n [f []]], Kr' as [n' [f' []]], Kl, Kl'; reflexivity. Qed.

Ltac wks02_unfold :=
  repeat match goal with x : vec 0 |- _ => destruct x | x : unit |- _ => destruct x end;
  repeat match goal with |- context [wks02 ?Kl ?Kl' ?Kr ?Kr' ?wl ?wr ?k ?u] =>
    change (wks02 Kl Kl' Kr Kr' wl wr k u)
      with (pf2 (pair (first Kr') (second Kr) : vec 2) (first (second Kr')) k Kl (first (second wr)) (pn2 Kr (first Kr') k Kl (first wr) u))
  end.

Lemma pn2_xsh Kr n' k Kl e u : pn2 Kr n' k Kl e u = xsh SL 0 (kx := kn) (zn2 Kl k Kr) (ext_depth e) (ext_depth_K e) u.
Proof. reflexivity. Qed.

Lemma pf2_xsh Kr f' k Kl e u : pf2 Kr f' k Kl e u = xsh SL 1 (kx := kf) (zf2 Kl k Kr) (ext_depth e) (ext_depth_K e) u.
Proof. reflexivity. Qed.

Definition swap02_stmt : Prop :=
  forall (n n' f f' k : nat) (Kl : vec 0) c d (E : n' = d + n) (φ : ext f f f' f')
             (u : F @ zat Kl k (pair n (pair f tt) : vec 2)),
    xshc SL 0 (kx := kn) (zn2 Kl k (pair n (pair f' tt))) c d E (pf2 (pair n (pair f tt)) f' k Kl φ u)
    = pf2 (pair n' (pair f tt)) f' k Kl φ (xshc SL 0 (kx := kn) (zn2 Kl k (pair n (pair f tt))) c d E u).

Context (sw : swap02_stmt) {cn : Commute (a := 0) (b := 1) SL 0 F (kx := kn) tv} {cf : Commute (a := 1) (b := 0) SL 1 F (kx := kf) tv}.

Lemma pn2_here Kr k Kl u : pn2 Kr (first Kr) k Kl ext_here u = u.
Proof. exact (eq_trans (pn2_xsh Kr (first Kr) k Kl ext_here u) (xsh_0 SL 0 (kx := kn) (zn2 Kl k Kr) _ u)). Qed.

Lemma pf2_here Kr k Kl u : pf2 Kr (first (second Kr)) k Kl ext_here u = u.
Proof. exact (eq_trans (pf2_xsh Kr (first (second Kr)) k Kl ext_here u) (xsh_0 SL 1 (kx := kf) (zf2 Kl k Kr) _ u)). Qed.

Lemma wks02_here Kl Kr k u : wks02 Kl Kl Kr Kr (whome 0 Kl Kl) (whome 2 Kr Kr) k u = u.
Proof.
  destruct Kr as [n [f []]]; wks02_unfold; cbn [whome first second].
  rewrite (pn2_here (pair n (pair f tt))); exact (pf2_here (pair n (pair f tt)) k _ u).
Qed.

Lemma pf2_pn2 (n n' f f' k : nat) (Kl : vec 0) (en : ext n n n' n') (ef : ext f f f' f') (u : F @ zat Kl k (pair n (pair f tt) : vec 2)) :
  pn2 (pair n (pair f' tt)) n' k Kl en (pf2 (pair n (pair f tt)) f' k Kl ef u)
  = pf2 (pair n' (pair f tt)) f' k Kl ef (pn2 (pair n (pair f tt)) n' k Kl en u).
Proof.
  (* the shifts are the lifted ones under no binders, by conversion *)
  exact (sw n n' f f' k Kl 0 (ext_depth en) (ext_depth_K en) ef u).
Qed.

Lemma wks02_app (Kl Kl' Kl'' : vec 0) (Kr Kr' Kr'' : vec 2) wl1 wl2 wr1 wr2 k u :
  wks02 Kl Kl'' Kr Kr'' (wapp 0 _ _ _ _ _ _ wl1 wl2) (wapp 2 _ _ _ _ _ _ wr1 wr2) k u
  = wks02 Kl' Kl'' Kr' Kr'' wl2 wr2 k (wks02 Kl Kl' Kr Kr' wl1 wr1 k u).
Proof.
  destruct Kr as [n [f []]], Kr' as [n' [f' []]], Kr'' as [n'' [f'' []]], Kl, Kl', Kl'',
    wr1 as [en1 [ef1 []]], wr2 as [en2 [ef2 []]].
  wks02_unfold; cbn [wapp first second].
  rewrite (pf2_pn2 n' n'' f f' k tt en2 ef1).
  unfold pn2, pf2.
  match goal with |- xsh SL 1 ?ZL ?dL ?EL (xsh SL 0 ?ZL' ?dL' ?EL' ?u0) = xsh SL 1 ?Z1 ?d1 ?E1 (xsh SL 1 ?Z2 ?d2 ?E2 (xsh SL 0 ?Z3 ?d3 ?E3 (xsh SL 0 ?Z4 ?d4 ?E4 ?u1))) =>
    change (xsh SL 1 Z1 d1 E1 (xsh SL 1 Z2 d2 E2 (xsh SL 0 Z3 d3 E3 (xsh SL 0 Z4 d4 E4 u1))))
      with (xsh SL 1 ZL d1 E1 (xsh SL 1 ZL d2 E2 (xsh SL 0 ZL' d3 E3 (xsh SL 0 ZL' d4 E4 u1))));
    rewrite (xsh_xsh_any SL 0 (kx := kn) ZL' d3 d4 dL' E3 E4 EL' u1 (ext_depth_app en1 en2));
    exact (eq_sym (xsh_xsh_any SL 1 (kx := kf) ZL d1 d2 dL E1 E2 EL (xsh SL 0 (kx := kn) ZL' dL' EL' u1) (ext_depth_app ef1 ef2)))
  end.
Qed.

Lemma wks02_var (Kl Kl' : vec 0) (Kr Kr' : vec 2) (wl : wit 0 Kl Kl Kl' Kl') (wr : wit 2 Kr Kr Kr' Kr') k (v : var k) :
  wks02 Kl Kl' Kr Kr' wl wr k (tv (zat Kl k Kr) v) = tv (zat Kl' k Kr') v.
Proof.
  destruct Kr as [n [f []]], Kr' as [n' [f' []]], Kl, Kl', wr as [en [ef []]].
  wks02_unfold; unfold pn2, pf2, xsh; cbn [first second].
  match goal with |- ?h ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?inner = _ =>
    refine (eq_trans (f_equal (h a1 a2 a3 a4 a5 a6)
      (c_var _ _ _ _ _ cn (zn2 tt k (pair n (pair f tt))) n' (shift_m Cn ctn (B := zsub sn (first (zn2 tt k (pair n (pair f tt))))) (ext_depth en) (ext_depth_K en))
             (zn2 tt k (pair n (pair f tt))) n' here v : inner = _)) _) end.
  exact (c_var _ _ _ _ _ cf (zf2 tt k (pair n' (pair f tt))) f' (shift_m Cf ctf (B := zsub sf (first (zf2 tt k (pair n' (pair f tt))))) (ext_depth ef) (ext_depth_K ef))
           (zf2 tt k (pair n' (pair f tt))) f' here v).
Qed.

Section KlN.
Context (n n' f k l : nat) (en : ext n n n' n') (h : forall k2 l2, ext k l k2 l2 -> var k2 -> F @ zat (tt : vec 0) l2 (pair n (pair f tt) : vec 2)).

Let B := zn2 tt k (pair n (pair f tt)).
Let g := shift_m Cn ctn (B := zsub sn (first B)) (ext_depth en) (ext_depth_K en).
Let fm : ymorph SL 0 (fun K : two 0 1 => F @ zi SL 0 K) B l :=
  fun K L y v => wkm_with (na := 0) (nb := 2) wks02 (B := zat (tt : vec 0) k (pair n (pair f tt) : vec 2)) h (zjL0 K) L (jtoL0 y) v.
Let fm' : ymorph SL 0 (fun K : two 0 1 => F @ zi SL 0 K) (setx B n') l :=
  fun K L y v => wkm_with (na := 0) (nb := 2) wks02 (B := zat (tt : vec 0) k (pair n' (pair f tt) : vec 2))
                   (fun k2 l2 e2 v => pn2 (pair n (pair f tt)) n' l2 tt en (h k2 l2 e2 v)) (zjL0 K) L (jtoL0 y) v.

Lemma pn2_kl_hyp K L (X : step2 SL 0 B (pair n' l) K L) v :
  kn (sety B l) n' g (sety K (second L)) (first L) (viR SL 0 X) (fm K (second L) (vjL SL 0 X) v)
  = fm' (setx K (first L)) (second L) (vjR SL 0 X) v.
Proof.
  destruct K as [[[] [nK [nf []]]] kK], L as [Li Lj].
  unfold fm, fm'; cbv beta delta [wkm_with wk_with]; wks02_unfold.
  assert (E' : Li = ext_depth en + nK)
    by (pose proof (ext_depth_L (main (viR SL 0 X))); pose proof (ext_depth_K (main (viR SL 0 X))); pose proof (ext_depth_K en); cbn in *; lia).
  etransitivity; [exact (xsh_along SL 0 (kx := kn) (sety B l) (sety (pair ⟪[] | nK | [nf]⟫ kK : two 0 1) Lj) (ext_depth en) (ext_depth_K en) (viR SL 0 X) E' _)|].
  match goal with |- xshc SL 0 _ ?c ?d ?E (pf2 ?Kr1 ?fo ?k1 ?Kl1 ?phi ?u1) = _ =>
    etransitivity; [exact (sw nK Li f nf Lj tt c d E phi u1)|] end.
  match goal with |- pf2 ?a ?b ?c ?d ?e ?u = pf2 ?a' ?b' ?c' ?d' ?e' ?u' =>
    change (pf2 a b c d e u = pf2 a b c d e u'); apply f_equal end.
  unfold pn2.
  match goal with |- xshc SL 0 ?Z ?c ?d ?E (xsh SL 0 ?Z1 ?d1 ?E1 ?w) = xsh SL 0 ?Z2 ?d2 ?E2 (xsh SL 0 ?Z3 ?d3 ?E3 ?w') =>
    change (xshc SL 0 (kx := kn) Z c d E (xsh SL 0 (kx := kn) Z d1 E1 w) = xsh SL 0 (kx := kn) Z d2 E2 (xsh SL 0 (kx := kn) Z d3 E3 w'));
    rewrite (xsh_dd SL 0 (kx := kn) Z d1 c E1 (ext_depth_K (main (viR SL 0 X))) w w (depth_inp _) eq_refl);
    rewrite (xshc_xsh SL 0 (kx := kn) Z c d (ext_depth_K (main (viR SL 0 X))) (ext_depth_K en) E (ext_depth_L (main (viR SL 0 X))) w);
    apply (xsh_dd SL 0); [exact (eq_sym (depth_out _))|apply (xsh_dd SL 0); reflexivity]
  end.
Qed.

Lemma pn2_kleisli (T : F @ zat (tt : vec 0) k (pair n (pair f tt) : vec 2)) :
  pn2 (pair n (pair f tt)) n' l tt en (skleisli (zat (tt : vec 0) k (pair n (pair f tt) : vec 2)) l
       (wkm_with (na := 0) (nb := 2) wks02 (B := zat (tt : vec 0) k (pair n (pair f tt) : vec 2)) h) here T)
  = skleisli (zat (tt : vec 0) k (pair n' (pair f tt) : vec 2)) l
      (wkm_with (na := 0) (nb := 2) wks02 (B := zat (tt : vec 0) k (pair n' (pair f tt) : vec 2))
         (fun k2 l2 e2 v => pn2 (pair n (pair f tt)) n' l2 tt en (h k2 l2 e2 v))) here
      (pn2 (pair n (pair f tt)) n' k tt en T).
Proof. exact (c_move _ _ _ _ _ cn B (pair n' l) g fm fm' pn2_kl_hyp B (pair n' l) (shere2 SL 0) T). Qed.

End KlN.

Section KlF.
Context (n f f' k l : nat) (ef : ext f f f' f') (h : forall k2 l2, ext k l k2 l2 -> var k2 -> F @ zat (tt : vec 0) l2 (pair n (pair f tt) : vec 2)).

Let B := zf2 tt k (pair n (pair f tt)).
Let g := shift_m Cf ctf (B := zsub sf (first B)) (ext_depth ef) (ext_depth_K ef).
Let fm : ymorph SL 1 (fun K : two 1 0 => F @ zi SL 1 K) B l :=
  fun K L y v => wkm_with (na := 0) (nb := 2) wks02 (B := zat (tt : vec 0) k (pair n (pair f tt) : vec 2)) h
                   (zjL0 (zunmv K)) L (jtoL0 (jmvL 0 y)) v.
Let fm' : ymorph SL 1 (fun K : two 1 0 => F @ zi SL 1 K) (setx B f') l :=
  fun K L y v => wkm_with (na := 0) (nb := 2) wks02 (B := zat (tt : vec 0) k (pair n (pair f' tt) : vec 2))
                   (fun k2 l2 e2 v => pf2 (pair n (pair f tt)) f' l2 tt ef (h k2 l2 e2 v)) (zjL0 (zunmv K)) L (jtoL0 (jmvL 0 y)) v.

Lemma pf2_kl_hyp K L (X : step2 SL 1 B (pair f' l) K L) v :
  kf (sety B l) f' g (sety K (second L)) (first L) (viR SL 1 X) (fm K (second L) (vjL SL 1 X) v)
  = fm' (setx K (first L)) (second L) (vjR SL 1 X) v.
Proof.
  destruct K as [[[nK []] [fK []]] kK], L as [Li Lj].
  unfold fm, fm'; cbv beta delta [wkm_with wk_with]; wks02_unfold.
  assert (E' : Li = ext_depth ef + fK)
    by (pose proof (ext_depth_L (main (viR SL 1 X))); pose proof (ext_depth_K (main (viR SL 1 X))); pose proof (ext_depth_K ef); cbn in *; lia).
  etransitivity; [exact (xsh_along SL 1 (kx := kf) (sety B l) (sety (pair ⟪[nK] | fK | []⟫ kK : two 1 0) Lj) (ext_depth ef) (ext_depth_K ef) (viR SL 1 X) E' _)|].
  match goal with |- _ = pf2 ?a ?b ?c ?d ?e (pn2 ?a2 ?b2 ?c2 ?d2 ?e2 (pf2 ?a3 ?b3 ?c3 ?d3 ?e3 ?w)) =>
    etransitivity; [|exact (f_equal (pf2 a b c d e) (eq_sym (pf2_pn2 n nK f f' Lj tt e2 e3 w)))] end.
  unfold pf2.
  match goal with |- xshc SL 1 ?Z ?c ?d ?E (xsh SL 1 ?Z1 ?d1 ?E1 ?w) = xsh SL 1 ?Z2 ?d2 ?E2 (xsh SL 1 ?Z3 ?d3 ?E3 ?w') =>
    change (xshc SL 1 (kx := kf) Z c d E (xsh SL 1 (kx := kf) Z d1 E1 w) = xsh SL 1 (kx := kf) Z d2 E2 (xsh SL 1 (kx := kf) Z d3 E3 w'));
    rewrite (xsh_dd SL 1 (kx := kf) Z d1 c E1 (ext_depth_K (main (viR SL 1 X))) w w (depth_inp _) eq_refl);
    rewrite (xshc_xsh SL 1 (kx := kf) Z c d (ext_depth_K (main (viR SL 1 X))) (ext_depth_K ef) E (ext_depth_L (main (viR SL 1 X))) w);
    apply (xsh_dd SL 1); [exact (eq_sym (depth_out _))|apply (xsh_dd SL 1); reflexivity]
  end.
Qed.

Lemma pf2_kleisli (T : F @ zat (tt : vec 0) k (pair n (pair f tt) : vec 2)) :
  pf2 (pair n (pair f tt)) f' l tt ef (skleisli (zat (tt : vec 0) k (pair n (pair f tt) : vec 2)) l
       (wkm_with (na := 0) (nb := 2) wks02 (B := zat (tt : vec 0) k (pair n (pair f tt) : vec 2)) h) here T)
  = skleisli (zat (tt : vec 0) k (pair n (pair f' tt) : vec 2)) l
      (wkm_with (na := 0) (nb := 2) wks02 (B := zat (tt : vec 0) k (pair n (pair f' tt) : vec 2))
         (fun k2 l2 e2 v => pf2 (pair n (pair f tt)) f' l2 tt ef (h k2 l2 e2 v))) here
      (pf2 (pair n (pair f tt)) f' k tt ef T).
Proof. exact (c_move _ _ _ _ _ cf B (pair f' l) g fm fm' pf2_kl_hyp B (pair f' l) (shere2 SL 1) T). Qed.

End KlF.

Lemma wks02_kleisli (Kl Kl' : vec 0) (Kr Kr' : vec 2) wl wr k l (h : forall k2 l2, ext k l k2 l2 -> var k2 -> F @ zat Kl l2 Kr) T :
  wks02 Kl Kl' Kr Kr' wl wr l (skleisli (zat Kl k Kr) l (wkm_with (na := 0) (nb := 2) wks02 (B := zat Kl k Kr) h) here T)
  = skleisli (zat Kl' k Kr') l
      (wkm_with (na := 0) (nb := 2) wks02 (B := zat Kl' k Kr') (fun k2 l2 e v => wks02 Kl Kl' Kr Kr' wl wr l2 (h k2 l2 e v))) here
      (wks02 Kl Kl' Kr Kr' wl wr k T).
Proof.
  destruct Kr as [n [f []]], Kr' as [n' [f' []]], Kl, Kl', wr as [en [ef []]], wl.
  refine (eq_trans (f_equal (pf2 (pair n' (pair f tt)) f' l tt ef) (pn2_kleisli n n' f k l en h T)) _).
  exact (pf2_kleisli n' f f' k l ef (fun k2 l2 e2 v => pn2 (pair n (pair f tt)) n' l2 tt en (h k2 l2 e2 v)) _).
Qed.

(** The weakening's facts, for a family with two other sorts, to the right. *)
Lemma w02_facts : wk_facts F tv kp (wks_of ok02).
Proof.
  split; [exact wks02_here|split; [exact wks02_app|split; [exact wks02_var|]]].
  intros Kl Kl' Kr Kr' wl wr k l h T; exact (wks02_kleisli Kl Kl' Kr Kr' wl wr k l h T).
Qed.

(** Along one binder of one of the two sorts: that sort's substitution. *)
Lemma wks02_far (Kl : vec 0) (Kr : vec 2) f' k (e : ext (first (second Kr)) (first (second Kr)) f' f') (u : F @ zat Kl k Kr) :
  wks_of ok02 Kl Kl Kr (pair (first Kr) (pair f' (second (second Kr)))) tt (pair ext_here (pair e tt)) k u
  = pf2 Kr f' k Kl e u.
Proof.
  destruct Kr as [n [f []]], Kl.
  exact (f_equal (pf2 (pair n (pair f tt)) f' k tt e) (pn2_here (pair n (pair f tt)) k tt u)).
Qed.

Lemma wks02_near (Kl : vec 0) (Kr : vec 2) n' k (e : ext (first Kr) (first Kr) n' n') (u : F @ zat Kl k Kr) :
  wks_of ok02 Kl Kl Kr (pair n' (second Kr)) tt (pair e (pair ext_here tt)) k u
  = pn2 Kr n' k Kl e u.
Proof. destruct Kr as [n [f []]], Kl. exact (pf2_here (pair n' (pair f tt)) k tt _). Qed.

End W02.

(** ** One other sort on each side

    The left sort's shift first, then the right's, which moves past the
    left's ([swap11_stmt], proved below from the pairs' laws). *)
Section W11.

Context {F : arity (radd 1 2)} {kp : SortKleisli 1 1 F} (tv : forall K, var (focus K) -> F @ K).
Context {sl : mask} {Cl : arity (radd (lkept sl 0) (S (rkept sl 0 1)))} {kl : IKl (a := 0) (b := 1) SR 0 sl Cl F}
  {kcl : SortKleisli (lkept sl 0) (rkept sl 0 1) Cl} {scl : SortSyntax (lkept sl 0) (rkept sl 0 1) Cl} {kll : IKlLaws SR 0 kl}.
Context {sr : mask} {Cr : arity (radd (lkept sr 1) (S (rkept sr 1 0)))} {kr : IKl (a := 1) (b := 0) SL 0 sr Cr F}
  {kcr : SortKleisli (lkept sr 1) (rkept sr 1 0) Cr} {scr : SortSyntax (lkept sr 1) (rkept sr 1 0) Cr} {krl : IKlLaws SL 0 kr}.

Local Notation ctl := (@svar _ _ Cl kcl scl).
Local Notation ctr := (@svar _ _ Cr kcr scr).

(** The substituted sort's zipper as each other sort's two-hole zipper. *)
Definition zl11 (Kl : vec 1) (k : nat) (Kr : vec 1) : two 0 1 := pair (pair (second Kl) (pair (first Kl) Kr)) k.
Definition zr11 (Kl : vec 1) (k : nat) (Kr : vec 1) : two 1 0 := pair (pair Kl (pair (first Kr) (second Kr))) k.

Definition pl11 (Kl : vec 1) (l' : nat) k (Kr : vec 1) (e : ext (first Kl) (first Kl) l' l') (u : F @ zat Kl k Kr)
    : F @ zat (pair l' (second Kl) : vec 1) k Kr :=
  xsh SR 0 (kx := kl) (zl11 Kl k Kr) (ext_depth e) (ext_depth_K e) u.

Definition pr11 (Kl : vec 1) (r' : nat) k (Kr : vec 1) (e : ext (first Kr) (first Kr) r' r') (u : F @ zat Kl k Kr)
    : F @ zat Kl k (pair r' (second Kr) : vec 1) :=
  xsh SL 0 (kx := kr) (zr11 Kl k Kr) (ext_depth e) (ext_depth_K e) u.

Definition ok11 : OtherKl 1 1 F := ((OkEntry sl Cl kcl scl kl, tt), (OkEntry sr Cr kcr scr kr, tt)).

Definition wks11 : forall Kl Kl' Kr Kr', wit 1 Kl Kl Kl' Kl' -> wit 1 Kr Kr Kr' Kr' ->
    forall k, F @ zat Kl k Kr -> F @ zat Kl' k Kr' := wks_of ok11.

Lemma wks11_eq Kl Kl' Kr Kr' (wl : wit 1 Kl Kl Kl' Kl') (wr : wit 1 Kr Kr Kr' Kr') k u :
  wks11 Kl Kl' Kr Kr' wl wr k u = pr11 Kl' (first Kr') k Kr (first wr) (pl11 Kl (first Kl') k Kr (first wl) u).
Proof. destruct Kl as [l []], Kl' as [l' []], Kr as [r []], Kr' as [r' []]; reflexivity. Qed.

Ltac wks11_unfold :=
  repeat match goal with x : vec 0 |- _ => destruct x | x : unit |- _ => destruct x end;
  repeat match goal with |- context [wks11 ?Kl ?Kl' ?Kr ?Kr' ?wl ?wr ?k ?u] =>
    change (wks11 Kl Kl' Kr Kr' wl wr k u) with (pr11 Kl' (first Kr') k Kr (first wr) (pl11 Kl (first Kl') k Kr (first wl) u))
  end.

Definition swap11_stmt : Prop :=
  forall (l l' r r' k : nat) c d (E : l' = d + l) (φ : ext r r r' r') (u : F @ zat (pair l tt : vec 1) k (pair r tt : vec 1)),
    xshc SR 0 (kx := kl) (zl11 (pair l tt) k (pair r' tt)) c d E (pr11 (pair l tt) r' k (pair r tt) φ u)
    = pr11 (pair l' tt) r' k (pair r tt) φ (xshc SR 0 (kx := kl) (zl11 (pair l tt) k (pair r tt)) c d E u).

Context (sw : swap11_stmt) {cl : Commute (a := 0) (b := 1) SR 0 F (kx := kl) tv} {cr : Commute (a := 1) (b := 0) SL 0 F (kx := kr) tv}.

Lemma pl11_here Kl k Kr u : pl11 Kl (first Kl) k Kr ext_here u = u.
Proof. exact (xsh_0 SR 0 (kx := kl) (zl11 Kl k Kr) _ u). Qed.

Lemma pr11_here Kl k Kr u : pr11 Kl (first Kr) k Kr ext_here u = u.
Proof. exact (xsh_0 SL 0 (kx := kr) (zr11 Kl k Kr) _ u). Qed.

Lemma wks11_here Kl Kr k u : wks11 Kl Kl Kr Kr (whome 1 Kl Kl) (whome 1 Kr Kr) k u = u.
Proof.
  destruct Kl as [l []], Kr as [r []]; wks11_unfold; cbn [whome first second].
  rewrite (pl11_here (pair l tt)); exact (pr11_here (pair l tt) k (pair r tt) u).
Qed.

Lemma pr11_pl11 (l l' r r' k : nat) (el : ext l l l' l') (er : ext r r r' r') (u : F @ zat (pair l tt : vec 1) k (pair r tt : vec 1)) :
  pl11 (pair l tt) l' k (pair r' tt) el (pr11 (pair l tt) r' k (pair r tt) er u)
  = pr11 (pair l' tt) r' k (pair r tt) er (pl11 (pair l tt) l' k (pair r tt) el u).
Proof. exact (sw l l' r r' k 0 (ext_depth el) (ext_depth_K el) er u). Qed.

Lemma wks11_app (Kl Kl' Kl'' : vec 1) (Kr Kr' Kr'' : vec 1) wl1 wl2 wr1 wr2 k u :
  wks11 Kl Kl'' Kr Kr'' (wapp 1 _ _ _ _ _ _ wl1 wl2) (wapp 1 _ _ _ _ _ _ wr1 wr2) k u
  = wks11 Kl' Kl'' Kr' Kr'' wl2 wr2 k (wks11 Kl Kl' Kr Kr' wl1 wr1 k u).
Proof.
  destruct Kl as [l []], Kl' as [l' []], Kl'' as [l'' []], Kr as [r []], Kr' as [r' []], Kr'' as [r'' []],
    wl1 as [el1 []], wl2 as [el2 []], wr1 as [er1 []], wr2 as [er2 []].
  wks11_unfold; cbn [wapp first second].
  rewrite (pr11_pl11 l' l'' r r' k el2 er1).
  unfold pl11, pr11.
  match goal with |- xsh SL 0 ?ZL ?dL ?EL (xsh SR 0 ?ZL' ?dL' ?EL' ?u0) = xsh SL 0 ?Z1 ?d1 ?E1 (xsh SL 0 ?Z2 ?d2 ?E2 (xsh SR 0 ?Z3 ?d3 ?E3 (xsh SR 0 ?Z4 ?d4 ?E4 ?u1))) =>
    change (xsh SL 0 Z1 d1 E1 (xsh SL 0 Z2 d2 E2 (xsh SR 0 Z3 d3 E3 (xsh SR 0 Z4 d4 E4 u1))))
      with (xsh SL 0 ZL d1 E1 (xsh SL 0 ZL d2 E2 (xsh SR 0 ZL' d3 E3 (xsh SR 0 ZL' d4 E4 u1))));
    rewrite (xsh_xsh_any SR 0 (kx := kl) ZL' d3 d4 dL' E3 E4 EL' u1 (ext_depth_app el1 el2));
    exact (eq_sym (xsh_xsh_any SL 0 (kx := kr) ZL d1 d2 dL E1 E2 EL (xsh SR 0 (kx := kl) ZL' dL' EL' u1) (ext_depth_app er1 er2)))
  end.
Qed.

Lemma wks11_var (Kl Kl' : vec 1) (Kr Kr' : vec 1) (wl : wit 1 Kl Kl Kl' Kl') (wr : wit 1 Kr Kr Kr' Kr') k (v : var k) :
  wks11 Kl Kl' Kr Kr' wl wr k (tv (zat Kl k Kr) v) = tv (zat Kl' k Kr') v.
Proof.
  destruct Kl as [l []], Kl' as [l' []], Kr as [r []], Kr' as [r' []], wl as [el []], wr as [er []].
  wks11_unfold; unfold pl11, pr11, xsh; cbn [first second].
  match goal with |- ?h ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?inner = _ =>
    refine (eq_trans (f_equal (h a1 a2 a3 a4 a5 a6)
      (c_var _ _ _ _ _ cl (zl11 (pair l tt) k (pair r tt)) l' (shift_m Cl ctl (B := zsub sl (first (zl11 (pair l tt) k (pair r tt)))) (ext_depth el) (ext_depth_K el))
             (zl11 (pair l tt) k (pair r tt)) l' here v : inner = _)) _) end.
  exact (c_var _ _ _ _ _ cr (zr11 (pair l' tt) k (pair r tt)) r' (shift_m Cr ctr (B := zsub sr (first (zr11 (pair l' tt) k (pair r tt)))) (ext_depth er) (ext_depth_K er))
           (zr11 (pair l' tt) k (pair r tt)) r' here v).
Qed.

(** The left sort's piece moves past this sort's Kleisli function. *)
Section KlL.
Context (l l' r k lv : nat) (el : ext l l l' l') (h : forall k2 l2, ext k lv k2 l2 -> var k2 -> F @ zat (pair l tt : vec 1) l2 (pair r tt : vec 1)).

Let B := zl11 (pair l tt) k (pair r tt).
Let g := shift_m Cl ctl (B := zsub sl (first B)) (ext_depth el) (ext_depth_K el).
Let fm : ymorph SR 0 (fun K : two 0 1 => F @ zi SR 0 K) B lv :=
  fun K L y v => wkm_with (na := 1) (nb := 1) wks11 (B := zat (pair l tt : vec 1) k (pair r tt : vec 1)) h (zj0 K) L (jto0 y) v.
Let fm' : ymorph SR 0 (fun K : two 0 1 => F @ zi SR 0 K) (setx B l') lv :=
  fun K L y v => wkm_with (na := 1) (nb := 1) wks11 (B := zat (pair l' tt : vec 1) k (pair r tt : vec 1))
                   (fun k2 l2 e2 v => pl11 (pair l tt) l' l2 (pair r tt) el (h k2 l2 e2 v)) (zj0 K) L (jto0 y) v.

Lemma pl11_kl_hyp K L (X : step2 SR 0 B (pair l' lv) K L) v :
  kl (sety B lv) l' g (sety K (second L)) (first L) (viR SR 0 X) (fm K (second L) (vjL SR 0 X) v)
  = fm' (setx K (first L)) (second L) (vjR SR 0 X) v.
Proof.
  destruct K as [[[] [lK [rK []]]] kK], L as [Li Lj].
  unfold fm, fm'; cbv beta delta [wkm_with wk_with]; wks11_unfold.
  assert (E' : Li = ext_depth el + lK)
    by (pose proof (ext_depth_L (main (viR SR 0 X))); pose proof (ext_depth_K (main (viR SR 0 X))); pose proof (ext_depth_K el); cbn in *; lia).
  etransitivity; [exact (xsh_along SR 0 (kx := kl) (sety B lv) (sety (pair ⟪[] | lK | [rK]⟫ kK : two 0 1) Lj) (ext_depth el) (ext_depth_K el) (viR SR 0 X) E' _)|].
  match goal with |- xshc SR 0 _ ?c ?d ?E (pr11 ?Kl1 ?ro ?k1 ?Kr1 ?phi ?u1) = _ =>
    etransitivity; [exact (sw lK Li r rK Lj c d E phi u1)|] end.
  match goal with |- pr11 ?a ?b ?c ?d ?e ?u = pr11 ?a' ?b' ?c' ?d' ?e' ?u' =>
    change (pr11 a b c d e u = pr11 a b c d e u'); apply f_equal end.
  unfold pl11.
  match goal with |- xshc SR 0 ?Z ?c ?d ?E (xsh SR 0 ?Z1 ?d1 ?E1 ?w) = xsh SR 0 ?Z2 ?d2 ?E2 (xsh SR 0 ?Z3 ?d3 ?E3 ?w') =>
    change (xshc SR 0 (kx := kl) Z c d E (xsh SR 0 (kx := kl) Z d1 E1 w) = xsh SR 0 (kx := kl) Z d2 E2 (xsh SR 0 (kx := kl) Z d3 E3 w'));
    rewrite (xsh_dd SR 0 (kx := kl) Z d1 c E1 (ext_depth_K (main (viR SR 0 X))) w w (depth_inp _) eq_refl);
    rewrite (xshc_xsh SR 0 (kx := kl) Z c d (ext_depth_K (main (viR SR 0 X))) (ext_depth_K el) E (ext_depth_L (main (viR SR 0 X))) w);
    apply (xsh_dd SR 0); [exact (eq_sym (depth_out _))|apply (xsh_dd SR 0); reflexivity]
  end.
Qed.

Lemma pl11_kleisli (T : F @ zat (pair l tt : vec 1) k (pair r tt : vec 1)) :
  pl11 (pair l tt) l' lv (pair r tt) el (skleisli (zat (pair l tt : vec 1) k (pair r tt : vec 1)) lv
       (wkm_with (na := 1) (nb := 1) wks11 (B := zat (pair l tt : vec 1) k (pair r tt : vec 1)) h) here T)
  = skleisli (zat (pair l' tt : vec 1) k (pair r tt : vec 1)) lv
      (wkm_with (na := 1) (nb := 1) wks11 (B := zat (pair l' tt : vec 1) k (pair r tt : vec 1))
         (fun k2 l2 e2 v => pl11 (pair l tt) l' l2 (pair r tt) el (h k2 l2 e2 v))) here
      (pl11 (pair l tt) l' k (pair r tt) el T).
Proof. exact (c_move _ _ _ _ _ cl B (pair l' lv) g fm fm' pl11_kl_hyp B (pair l' lv) (shere2 SR 0) T). Qed.

End KlL.

(** The right sort's piece moves past this sort's Kleisli function. *)
Section KlR.
Context (l r r' k lv : nat) (er : ext r r r' r') (h : forall k2 l2, ext k lv k2 l2 -> var k2 -> F @ zat (pair l tt : vec 1) l2 (pair r tt : vec 1)).

Let B := zr11 (pair l tt) k (pair r tt).
Let g := shift_m Cr ctr (B := zsub sr (first B)) (ext_depth er) (ext_depth_K er).
Let fm : ymorph SL 0 (fun K : two 1 0 => F @ zi SL 0 K) B lv :=
  fun K L y v => wkm_with (na := 1) (nb := 1) wks11 (B := zat (pair l tt : vec 1) k (pair r tt : vec 1)) h (zjL0 K) L (jtoL0 y) v.
Let fm' : ymorph SL 0 (fun K : two 1 0 => F @ zi SL 0 K) (setx B r') lv :=
  fun K L y v => wkm_with (na := 1) (nb := 1) wks11 (B := zat (pair l tt : vec 1) k (pair r' tt : vec 1))
                   (fun k2 l2 e2 v => pr11 (pair l tt) r' l2 (pair r tt) er (h k2 l2 e2 v)) (zjL0 K) L (jtoL0 y) v.

Lemma pr11_kl_hyp K L (X : step2 SL 0 B (pair r' lv) K L) v :
  kr (sety B lv) r' g (sety K (second L)) (first L) (viR SL 0 X) (fm K (second L) (vjL SL 0 X) v)
  = fm' (setx K (first L)) (second L) (vjR SL 0 X) v.
Proof.
  destruct K as [[[lK []] [rK []]] kK], L as [Li Lj].
  unfold fm, fm'; cbv beta delta [wkm_with wk_with]; wks11_unfold.
  assert (E' : Li = ext_depth er + rK)
    by (pose proof (ext_depth_L (main (viR SL 0 X))); pose proof (ext_depth_K (main (viR SL 0 X))); pose proof (ext_depth_K er); cbn in *; lia).
  etransitivity; [exact (xsh_along SL 0 (kx := kr) (sety B lv) (sety (pair ⟪[lK] | rK | []⟫ kK : two 1 0) Lj) (ext_depth er) (ext_depth_K er) (viR SL 0 X) E' _)|].
  match goal with |- _ = pr11 ?a ?b ?c ?d ?e (pl11 ?a2 ?b2 ?c2 ?d2 ?e2 (pr11 ?a3 ?b3 ?c3 ?d3 ?e3 ?w)) =>
    etransitivity; [|exact (f_equal (pr11 a b c d e) (eq_sym (pr11_pl11 l lK r r' Lj e2 e3 w)))] end.
  unfold pr11.
  match goal with |- xshc SL 0 ?Z ?c ?d ?E (xsh SL 0 ?Z1 ?d1 ?E1 ?w) = xsh SL 0 ?Z2 ?d2 ?E2 (xsh SL 0 ?Z3 ?d3 ?E3 ?w') =>
    change (xshc SL 0 (kx := kr) Z c d E (xsh SL 0 (kx := kr) Z d1 E1 w) = xsh SL 0 (kx := kr) Z d2 E2 (xsh SL 0 (kx := kr) Z d3 E3 w'));
    rewrite (xsh_dd SL 0 (kx := kr) Z d1 c E1 (ext_depth_K (main (viR SL 0 X))) w w (depth_inp _) eq_refl);
    rewrite (xshc_xsh SL 0 (kx := kr) Z c d (ext_depth_K (main (viR SL 0 X))) (ext_depth_K er) E (ext_depth_L (main (viR SL 0 X))) w);
    apply (xsh_dd SL 0); [exact (eq_sym (depth_out _))|apply (xsh_dd SL 0); reflexivity]
  end.
Qed.

Lemma pr11_kleisli (T : F @ zat (pair l tt : vec 1) k (pair r tt : vec 1)) :
  pr11 (pair l tt) r' lv (pair r tt) er (skleisli (zat (pair l tt : vec 1) k (pair r tt : vec 1)) lv
       (wkm_with (na := 1) (nb := 1) wks11 (B := zat (pair l tt : vec 1) k (pair r tt : vec 1)) h) here T)
  = skleisli (zat (pair l tt : vec 1) k (pair r' tt : vec 1)) lv
      (wkm_with (na := 1) (nb := 1) wks11 (B := zat (pair l tt : vec 1) k (pair r' tt : vec 1))
         (fun k2 l2 e2 v => pr11 (pair l tt) r' l2 (pair r tt) er (h k2 l2 e2 v))) here
      (pr11 (pair l tt) r' k (pair r tt) er T).
Proof. exact (c_move _ _ _ _ _ cr B (pair r' lv) g fm fm' pr11_kl_hyp B (pair r' lv) (shere2 SL 0) T). Qed.

End KlR.

Lemma wks11_kleisli (Kl Kl' : vec 1) (Kr Kr' : vec 1) wl wr k lv (h : forall k2 l2, ext k lv k2 l2 -> var k2 -> F @ zat Kl l2 Kr) T :
  wks11 Kl Kl' Kr Kr' wl wr lv (skleisli (zat Kl k Kr) lv (wkm_with (na := 1) (nb := 1) wks11 (B := zat Kl k Kr) h) here T)
  = skleisli (zat Kl' k Kr') lv
      (wkm_with (na := 1) (nb := 1) wks11 (B := zat Kl' k Kr') (fun k2 l2 e v => wks11 Kl Kl' Kr Kr' wl wr l2 (h k2 l2 e v))) here
      (wks11 Kl Kl' Kr Kr' wl wr k T).
Proof.
  destruct Kl as [l []], Kl' as [l' []], Kr as [r []], Kr' as [r' []], wl as [el []], wr as [er []].
  refine (eq_trans (f_equal (pr11 (pair l' tt) r' lv (pair r tt) er) (pl11_kleisli l l' r k lv el h T)) _).
  exact (pr11_kleisli l' r r' k lv er (fun k2 l2 e2 v => pl11 (pair l tt) l' l2 (pair r tt) el (h k2 l2 e2 v)) _).
Qed.

(** The weakening's facts, for a family with one other sort on each side. *)
Lemma w11_facts : wk_facts F tv kp (wks_of ok11).
Proof.
  split; [exact wks11_here|split; [exact wks11_app|split; [exact wks11_var|]]].
  intros Kl Kl' Kr Kr' wl wr k lv h T; exact (wks11_kleisli Kl Kl' Kr Kr' wl wr k lv h T).
Qed.

(** Along one binder of one of the two sorts: that sort's substitution. *)
Lemma wks11_left (Kl Kr : vec 1) l' k (e : ext (first Kl) (first Kl) l' l') (u : F @ zat Kl k Kr) :
  wks_of ok11 Kl (pair l' (second Kl)) Kr Kr (pair e tt) (pair ext_here tt) k u = pl11 Kl l' k Kr e u.
Proof. destruct Kl as [l []], Kr as [r []]. exact (pr11_here (pair l' tt) k (pair r tt) _). Qed.

Lemma wks11_right (Kl Kr : vec 1) r' k (e : ext (first Kr) (first Kr) r' r') (u : F @ zat Kl k Kr) :
  wks_of ok11 Kl Kl Kr (pair r' (second Kr)) (pair ext_here tt) (pair e tt) k u = pr11 Kl r' k Kr e u.
Proof.
  destruct Kl as [l []], Kr as [r []].
  exact (f_equal (pr11 (pair l tt) r' k (pair r tt) e) (pl11_here (pair l tt) k (pair r tt) u)).
Qed.

End W11.

(** ** The two other sorts' shifts, swapped: from the pairs' laws

    [swap20_stmt] for the families at hand: the farther sort's law past
    the nearer on the family ([CommuteF]), whose hypothesis is the law on
    the nearer sort's carrier ([Commute]) when the carrier keeps the
    farther sort, and holds by computation when not.  Each sort's
    function is the user's family function, seen at each place it is
    used ([vw_*]): the masks are the shape's, so the views agree by
    computation, whatever the families. *)

Section Swap20K.

(** The nearer sort's carrier keeps the farther sort. *)
Context {F : arity (radd 2 1)} {Cn : arity (radd 1 1)} {Cf : arity (radd 0 1)}.
Context {ktn : FamKleisli 1 1 (true :: true :: false :: nil) Cn F} {ktf : FamKleisli 0 2 (true :: false :: false :: nil) Cf F}
  {kcn : SortKleisli 1 0 Cn} {scn : SortSyntax 1 0 Cn} {kcf : SortKleisli 0 0 Cf} {scf : SortSyntax 0 0 Cf}
  {ktc : FamKleisli 0 1 (true :: false :: nil) Cf Cn}.

Local Notation ctn := (@svar _ _ Cn kcn scn).

(** The nearer sort's function on [F], the family's sort set aside. *)
Definition vw_n : IKl (a := 1) (b := 0) SR 0 (true :: true :: nil) Cn F :=
  fun B mx g K L x t => @fkleisli 1 1 (true :: true :: false :: nil) Cn F ktn (zi SR 0 B) mx g (zi SR 0 K) L x t.
(** The farther sort's function on [F]: the family's sort set aside, or
    the nearer sort's. *)
Definition vw_f : IKl (a := 0) (b := 1) SR 1 (true :: false :: nil) Cf F :=
  fun B mx g K L x t => @fkleisli 0 2 (true :: false :: false :: nil) Cf F ktf (zi SR 1 B) mx g (zi SR 1 K) L x t.
Definition vw_fn : IKl (a := 0) (b := 1) SR 0 (true :: false :: nil) Cf F :=
  fun B mx g K L x t => @fkleisli 0 2 (true :: false :: false :: nil) Cf F ktf (zi SR 0 B) mx g (zi SR 0 K) L x t.
(** The farther sort's function on the nearer's carrier, the carrier's
    sort set aside. *)
Definition vw_c : IKl (a := 0) (b := 0) SR 0 (true :: nil) Cf Cn :=
  fun B mx g K L x t => @fkleisli 0 1 (true :: false :: nil) Cf Cn ktc (zi SR 0 B) mx g (zi SR 0 K) L x t.

(** The law's hypothesis: the pair's law on the nearer sort's carrier. *)
Definition fh_k : FHyp vw_fn ktn :=
  fun B M g f f' => forall K L (X : step2 SR 0 B M K L) A,
    fkleisli (kt := ktc) (zsub (true :: true :: false :: nil) (zi SR 0 (sety B (second M)))) (first M) g
      (restrict (true :: true :: false :: nil) (viR SR 0 X))
      (skleisli (kp := kcn) (zsub (true :: true :: false :: nil) (yz SR 0 B)) (second M) f
         (restrict (true :: true :: false :: nil) (ydesc SR 0 (vjL SR 0 X))) A)
    = skleisli (kp := kcn) (zsub (true :: true :: false :: nil) (yz SR 0 (setx B (first M)))) (second M) f'
        (restrict (true :: true :: false :: nil) (ydesc SR 0 (vjR SR 0 X)))
        (fkleisli (kt := ktc) (zsub (true :: true :: false :: nil) (zi SR 0 B)) (first M) g
           (restrict (true :: true :: false :: nil) (viL SR 0 X)) A).

Context {cF : CommuteF (kx := vw_fn) ktn (fh := fh_k)}
  {cc : Commute (a := 0) (b := 0) SR 0 Cn (kx := vw_c) ctn}.

Lemma swap20_k : swap20_stmt (F := F) (kn := vw_n) (kcn := kcn) (scn := scn) (kf := vw_f) (kcf := kcf) (scf := scf).
Proof.
  intros n n' f f' k Kr c d E φ u; destruct Kr; symmetry.
  refine (@commuteF_ok 0 1 SR 0 _ _ F vw_fn _ _ ktn fh_k cF (pair ⟪[] | f | [k]⟫ n) (pair f' n')
            (shift_m Cf (@svar _ _ Cf kcf scf) (B := zsub (true :: false :: nil) (⟪[] | f | [k]⟫ : scopes 0 1)) (ext_depth φ) (ext_depth_K φ))
            (shift_mc Cn ctn (B := zsub (true :: true :: false :: nil) (yz SR 0 (pair ⟪[] | f | [k]⟫ n : two 0 1))) c d E)
            (shift_mc Cn ctn (B := zsub (true :: true :: false :: nil) (yz SR 0 (setx (pair ⟪[] | f | [k]⟫ n : two 0 1) f'))) c d E)
            _ (pair ⟪[] | f | [k]⟫ n) (pair f' n') (shere2 SR 0) u).
  intros K L X A.
  refine (c_move _ _ _ _ _ (@commute_ok 0 0 SR 0 _ _ Cn vw_c _ ctn cc)
            (pair ⟪[] | f | []⟫ n : two 0 0) (pair f' n')
            (shift_m Cf (@svar _ _ Cf kcf scf) (B := zsub (true :: false :: nil) (⟪[] | f | [k]⟫ : scopes 0 1)) (ext_depth φ) (ext_depth_K φ))
            (fun K2 L2 y v => shift_mc Cn ctn (B := zsub (true :: true :: false :: nil) (yz SR 0 (pair ⟪[] | f | [k]⟫ n : two 0 1))) c d E
                                (zj0 K2) L2 (jto0 y) v : Cn @ refocus (zj0 K2) L2)
            (fun K2 L2 y v => shift_mc Cn ctn (B := zsub (true :: true :: false :: nil) (yz SR 0 (setx (pair ⟪[] | f | [k]⟫ n : two 0 1) f'))) c d E
                                (zj0 K2) L2 (jto0 y) v : Cn @ refocus (zj0 K2) L2)
            _ (pair (pair (zleft (first K)) (pair (focus (first K)) (second (zright (first K))))) (second K) : two 0 0) L
            (pair (first X) (pair (first (second X)) (pair (first (second (second X))) (second (second (second (second X)))))))
            A).
  intros K2 L2 X2 v.
  exact (c_var _ _ _ _ _ (@commute_ok 0 0 SR 0 _ _ Cn vw_c _ ctn cc) _ _ _ _ _ (viR SR 0 X2) _).
Qed.

End Swap20K.

Section Swap20D.

(** The nearer sort's carrier does not have the farther sort. *)
Context {F : arity (radd 2 1)} {Cn : arity (radd 0 1)} {Cf : arity (radd 0 1)}.
Context {ktn : FamKleisli 1 1 (false :: true :: false :: nil) Cn F} {ktf : FamKleisli 0 2 (true :: false :: false :: nil) Cf F}
  {kcn : SortKleisli 0 0 Cn} {scn : SortSyntax 0 0 Cn} {kcf : SortKleisli 0 0 Cf} {scf : SortSyntax 0 0 Cf}.

Local Notation ctn := (@svar _ _ Cn kcn scn).

Definition vw_n' : IKl (a := 1) (b := 0) SR 0 (false :: true :: nil) Cn F :=
  fun B mx g K L x t => @fkleisli 1 1 (false :: true :: false :: nil) Cn F ktn (zi SR 0 B) mx g (zi SR 0 K) L x t.
Definition vw_f' : IKl (a := 0) (b := 1) SR 1 (true :: false :: nil) Cf F :=
  fun B mx g K L x t => @fkleisli 0 2 (true :: false :: false :: nil) Cf F ktf (zi SR 1 B) mx g (zi SR 1 K) L x t.
Definition vw_fn' : IKl (a := 0) (b := 1) SR 0 (true :: false :: nil) Cf F :=
  fun B mx g K L x t => @fkleisli 0 2 (true :: false :: false :: nil) Cf F ktf (zi SR 0 B) mx g (zi SR 0 K) L x t.

(** The law's hypothesis: the carrier left alone by the farther sort. *)
Definition fh_d : FHyp vw_fn' ktn :=
  fun B M g f f' => forall K L (X : step2 SR 0 B M K L) A,
    skleisli (kp := kcn) (zsub (false :: true :: false :: nil) (yz SR 0 B)) (second M) f
      (restrict (false :: true :: false :: nil) (ydesc SR 0 (vjL SR 0 X))) A
    = skleisli (kp := kcn) (zsub (false :: true :: false :: nil) (yz SR 0 (setx B (first M)))) (second M) f'
        (restrict (false :: true :: false :: nil) (ydesc SR 0 (vjR SR 0 X))) A.

Context {cF : CommuteF (kx := vw_fn') ktn (fh := fh_d)}.

Lemma swap20_d : swap20_stmt (F := F) (kn := vw_n') (kcn := kcn) (scn := scn) (kf := vw_f') (kcf := kcf) (scf := scf).
Proof.
  intros n n' f f' k Kr c d E φ u; destruct Kr; symmetry.
  refine (@commuteF_ok 0 1 SR 0 _ _ F vw_fn' _ _ ktn fh_d cF (pair ⟪[] | f | [k]⟫ n) (pair f' n')
            (shift_m Cf (@svar _ _ Cf kcf scf) (B := zsub (true :: false :: nil) (⟪[] | f | [k]⟫ : scopes 0 1)) (ext_depth φ) (ext_depth_K φ))
            (shift_mc Cn ctn (B := zsub (false :: true :: false :: nil) (yz SR 0 (pair ⟪[] | f | [k]⟫ n : two 0 1))) c d E)
            (shift_mc Cn ctn (B := zsub (false :: true :: false :: nil) (yz SR 0 (setx (pair ⟪[] | f | [k]⟫ n : two 0 1) f'))) c d E)
            _ (pair ⟪[] | f | [k]⟫ n) (pair f' n') (shere2 SR 0) u).
  intros K L X A; destruct K as [[[] [fK [kK []]]] nK]; reflexivity.
Qed.

End Swap20D.

(** The same for two other sorts to the right ([swap02_stmt]). *)
Section Swap02K.

(** The nearer sort's carrier keeps the farther sort. *)
Context {F : arity (radd 0 3)} {Cn : arity (radd 0 2)} {Cf : arity (radd 0 1)}.
Context {ktn : FamKleisli 1 1 (false :: true :: true :: nil) Cn F} {ktf : FamKleisli 2 0 (false :: false :: true :: nil) Cf F}
  {kcn : SortKleisli 0 1 Cn} {scn : SortSyntax 0 1 Cn} {kcf : SortKleisli 0 0 Cf} {scf : SortSyntax 0 0 Cf}
  {ktc : FamKleisli 1 0 (false :: true :: nil) Cf Cn}.

Local Notation ctn := (@svar _ _ Cn kcn scn).

Definition vw2_n : IKl (a := 0) (b := 1) SL 0 (true :: true :: nil) Cn F :=
  fun B mx g K L x t => @fkleisli 1 1 (false :: true :: true :: nil) Cn F ktn (zi SL 0 B) mx g (zi SL 0 K) L x t.
Definition vw2_f : IKl (a := 1) (b := 0) SL 1 (false :: true :: nil) Cf F :=
  fun B mx g K L x t => @fkleisli 2 0 (false :: false :: true :: nil) Cf F ktf (zi SL 1 B) mx g (zi SL 1 K) L x t.
Definition vw2_fn : IKl (a := 1) (b := 0) SL 0 (false :: true :: nil) Cf F :=
  fun B mx g K L x t => @fkleisli 2 0 (false :: false :: true :: nil) Cf F ktf (zi SL 0 B) mx g (zi SL 0 K) L x t.
Definition vw2_c : IKl (a := 0) (b := 0) SL 0 (true :: nil) Cf Cn :=
  fun B mx g K L x t => @fkleisli 1 0 (false :: true :: nil) Cf Cn ktc (zi SL 0 B) mx g (zi SL 0 K) L x t.

Definition fh2_k : FHyp vw2_fn ktn :=
  fun B M g f f' => forall K L (X : step2 SL 0 B M K L) A,
    fkleisli (kt := ktc) (zsub (false :: true :: true :: nil) (zi SL 0 (sety B (second M)))) (first M) g
      (restrict (false :: true :: true :: nil) (viR SL 0 X))
      (skleisli (kp := kcn) (zsub (false :: true :: true :: nil) (yz SL 0 B)) (second M) f
         (restrict (false :: true :: true :: nil) (ydesc SL 0 (vjL SL 0 X))) A)
    = skleisli (kp := kcn) (zsub (false :: true :: true :: nil) (yz SL 0 (setx B (first M)))) (second M) f'
        (restrict (false :: true :: true :: nil) (ydesc SL 0 (vjR SL 0 X)))
        (fkleisli (kt := ktc) (zsub (false :: true :: true :: nil) (zi SL 0 B)) (first M) g
           (restrict (false :: true :: true :: nil) (viL SL 0 X)) A).

Context {cF : CommuteF (kx := vw2_fn) ktn (fh := fh2_k)}
  {cc : Commute (a := 0) (b := 0) SL 0 Cn (kx := vw2_c) ctn}.

Lemma swap02_k : swap02_stmt (F := F) (kn := vw2_n) (kcn := kcn) (scn := scn) (kf := vw2_f) (kcf := kcf) (scf := scf).
Proof.
  intros n n' f f' k Kl c d E φ u; destruct Kl; symmetry.
  refine (@commuteF_ok 1 0 SL 0 _ _ F vw2_fn _ _ ktn fh2_k cF (pair ⟪[k] | f | []⟫ n) (pair f' n')
            (shift_m Cf (@svar _ _ Cf kcf scf) (B := zsub (false :: true :: nil) (⟪[k] | f | []⟫ : scopes 1 0)) (ext_depth φ) (ext_depth_K φ))
            (shift_mc Cn ctn (B := zsub (false :: true :: true :: nil) (yz SL 0 (pair ⟪[k] | f | []⟫ n : two 1 0))) c d E)
            (shift_mc Cn ctn (B := zsub (false :: true :: true :: nil) (yz SL 0 (setx (pair ⟪[k] | f | []⟫ n : two 1 0) f'))) c d E)
            _ (pair ⟪[k] | f | []⟫ n) (pair f' n') (shere2 SL 0) u).
  intros K L X A.
  refine (c_move _ _ _ _ _ (@commute_ok 0 0 SL 0 _ _ Cn vw2_c _ ctn cc)
            (pair ⟪[] | f | []⟫ n : two 0 0) (pair f' n')
            (shift_m Cf (@svar _ _ Cf kcf scf) (B := zsub (false :: true :: nil) (⟪[k] | f | []⟫ : scopes 1 0)) (ext_depth φ) (ext_depth_K φ))
            (fun K2 L2 y v => shift_mc Cn ctn (B := zsub (false :: true :: true :: nil) (yz SL 0 (pair ⟪[k] | f | []⟫ n : two 1 0))) c d E
                                (zjL0 K2) L2 (jtoL0 y) v : Cn @ refocus (zjL0 K2) L2)
            (fun K2 L2 y v => shift_mc Cn ctn (B := zsub (false :: true :: true :: nil) (yz SL 0 (setx (pair ⟪[k] | f | []⟫ n : two 1 0) f'))) c d E
                                (zjL0 K2) L2 (jtoL0 y) v : Cn @ refocus (zjL0 K2) L2)
            _ (pair (pair (second (zleft (first K))) (pair (focus (first K)) (zright (first K)))) (second K) : two 0 0) L
            (pair (pair (first (first X)) (second (second (first X)))) (pair (first (second X)) (second (second X))))
            A).
  intros K2 L2 X2 v.
  exact (c_var _ _ _ _ _ (@commute_ok 0 0 SL 0 _ _ Cn vw2_c _ ctn cc) _ _ _ _ _ (viR SL 0 X2) _).
Qed.

End Swap02K.

Section Swap02D.

(** The nearer sort's carrier does not have the farther sort. *)
Context {F : arity (radd 0 3)} {Cn : arity (radd 0 1)} {Cf : arity (radd 0 1)}.
Context {ktn : FamKleisli 1 1 (false :: true :: false :: nil) Cn F} {ktf : FamKleisli 2 0 (false :: false :: true :: nil) Cf F}
  {kcn : SortKleisli 0 0 Cn} {scn : SortSyntax 0 0 Cn} {kcf : SortKleisli 0 0 Cf} {scf : SortSyntax 0 0 Cf}.

Local Notation ctn := (@svar _ _ Cn kcn scn).

Definition vw2_n' : IKl (a := 0) (b := 1) SL 0 (true :: false :: nil) Cn F :=
  fun B mx g K L x t => @fkleisli 1 1 (false :: true :: false :: nil) Cn F ktn (zi SL 0 B) mx g (zi SL 0 K) L x t.
Definition vw2_f' : IKl (a := 1) (b := 0) SL 1 (false :: true :: nil) Cf F :=
  fun B mx g K L x t => @fkleisli 2 0 (false :: false :: true :: nil) Cf F ktf (zi SL 1 B) mx g (zi SL 1 K) L x t.
Definition vw2_fn' : IKl (a := 1) (b := 0) SL 0 (false :: true :: nil) Cf F :=
  fun B mx g K L x t => @fkleisli 2 0 (false :: false :: true :: nil) Cf F ktf (zi SL 0 B) mx g (zi SL 0 K) L x t.

Definition fh2_d : FHyp vw2_fn' ktn :=
  fun B M g f f' => forall K L (X : step2 SL 0 B M K L) A,
    skleisli (kp := kcn) (zsub (false :: true :: false :: nil) (yz SL 0 B)) (second M) f
      (restrict (false :: true :: false :: nil) (ydesc SL 0 (vjL SL 0 X))) A
    = skleisli (kp := kcn) (zsub (false :: true :: false :: nil) (yz SL 0 (setx B (first M)))) (second M) f'
        (restrict (false :: true :: false :: nil) (ydesc SL 0 (vjR SL 0 X))) A.

Context {cF : CommuteF (kx := vw2_fn') ktn (fh := fh2_d)}.

Lemma swap02_d : swap02_stmt (F := F) (kn := vw2_n') (kcn := kcn) (scn := scn) (kf := vw2_f') (kcf := kcf) (scf := scf).
Proof.
  intros n n' f f' k Kl c d E φ u; destruct Kl; symmetry.
  refine (@commuteF_ok 1 0 SL 0 _ _ F vw2_fn' _ _ ktn fh2_d cF (pair ⟪[k] | f | []⟫ n) (pair f' n')
            (shift_m Cf (@svar _ _ Cf kcf scf) (B := zsub (false :: true :: nil) (⟪[k] | f | []⟫ : scopes 1 0)) (ext_depth φ) (ext_depth_K φ))
            (shift_mc Cn ctn (B := zsub (false :: true :: false :: nil) (yz SL 0 (pair ⟪[k] | f | []⟫ n : two 1 0))) c d E)
            (shift_mc Cn ctn (B := zsub (false :: true :: false :: nil) (yz SL 0 (setx (pair ⟪[k] | f | []⟫ n : two 1 0) f'))) c d E)
            _ (pair ⟪[k] | f | []⟫ n) (pair f' n') (shere2 SL 0) u).
  intros K L X A; destruct K as [[[kK []] [fK []]] nK]; reflexivity.
Qed.

End Swap02D.

(** The same for one other sort on each side ([swap11_stmt]): the right
    sort's law past the left one's on the family, the left one beyond the
    family from the right one ([q = 1]). *)
Section Swap11K.

(** The left sort's carrier keeps the right sort. *)
Context {F : arity (radd 1 2)} {Cl : arity (radd 0 2)} {Cr : arity (radd 0 1)}.
Context {ktl : FamKleisli 0 2 (true :: false :: true :: nil) Cl F} {ktr : FamKleisli 2 0 (false :: false :: true :: nil) Cr F}
  {kcl : SortKleisli 0 1 Cl} {scl : SortSyntax 0 1 Cl} {kcr : SortKleisli 0 0 Cr} {scr : SortSyntax 0 0 Cr}
  {ktc : FamKleisli 1 0 (false :: true :: nil) Cr Cl}.

Local Notation ctl := (@svar _ _ Cl kcl scl).

Definition vw11_l : IKl (a := 0) (b := 1) SR 0 (true :: true :: nil) Cl F :=
  fun B mx g K L x t => @fkleisli 0 2 (true :: false :: true :: nil) Cl F ktl (zi SR 0 B) mx g (zi SR 0 K) L x t.
Definition vw11_r : IKl (a := 1) (b := 0) SL 0 (false :: true :: nil) Cr F :=
  fun B mx g K L x t => @fkleisli 2 0 (false :: false :: true :: nil) Cr F ktr (zi SL 0 B) mx g (zi SL 0 K) L x t.
Definition vw11_rl : IKl (a := 1) (b := 0) SL 1 (false :: true :: nil) Cr F :=
  fun B mx g K L x t => @fkleisli 2 0 (false :: false :: true :: nil) Cr F ktr (zi SL 1 B) mx g (zi SL 1 K) L x t.
Definition vw11_c : IKl (a := 0) (b := 0) SL 0 (true :: nil) Cr Cl :=
  fun B mx g K L x t => @fkleisli 1 0 (false :: true :: nil) Cr Cl ktc (zi SL 0 B) mx g (zi SL 0 K) L x t.

Definition fh11_k : FHyp vw11_rl ktl :=
  fun B M g f f' => forall K L (X : step2 SL 1 B M K L) A,
    fkleisli (kt := ktc) (zsub (true :: false :: true :: nil) (zi SL 1 (sety B (second M)))) (first M) g
      (restrict (true :: false :: true :: nil) (viR SL 1 X))
      (skleisli (kp := kcl) (zsub (true :: false :: true :: nil) (yz SL 1 B)) (second M) f
         (restrict (true :: false :: true :: nil) (ydesc SL 1 (vjL SL 1 X))) A)
    = skleisli (kp := kcl) (zsub (true :: false :: true :: nil) (yz SL 1 (setx B (first M)))) (second M) f'
        (restrict (true :: false :: true :: nil) (ydesc SL 1 (vjR SL 1 X)))
        (fkleisli (kt := ktc) (zsub (true :: false :: true :: nil) (zi SL 1 B)) (first M) g
           (restrict (true :: false :: true :: nil) (viL SL 1 X)) A).

Context {cF : CommuteF (kx := vw11_rl) ktl (fh := fh11_k)}
  {cc : Commute (a := 0) (b := 0) SL 0 Cl (kx := vw11_c) ctl}.

Lemma swap11_k : swap11_stmt (F := F) (kl := vw11_l) (kcl := kcl) (scl := scl) (kr := vw11_r) (kcr := kcr) (scr := scr).
Proof.
  intros l l' r r' k c d E φ u; symmetry.
  refine (@commuteF_ok 1 0 SL 1 _ _ F vw11_rl _ _ ktl fh11_k cF (pair ⟪[k] | r | []⟫ l) (pair r' l')
            (shift_m Cr (@svar _ _ Cr kcr scr) (B := zsub (false :: true :: nil) (⟪[k] | r | []⟫ : scopes 1 0)) (ext_depth φ) (ext_depth_K φ))
            (shift_mc Cl ctl (B := zsub (true :: false :: true :: nil) (yz SL 1 (pair ⟪[k] | r | []⟫ l : two 1 0))) c d E)
            (shift_mc Cl ctl (B := zsub (true :: false :: true :: nil) (yz SL 1 (setx (pair ⟪[k] | r | []⟫ l : two 1 0) r'))) c d E)
            _ (pair ⟪[k] | r | []⟫ l) (pair r' l') (shere2 SL 1) u).
  intros K L X A.
  refine (c_move _ _ _ _ _ (@commute_ok 0 0 SL 0 _ _ Cl vw11_c _ ctl cc)
            (pair ⟪[] | r | []⟫ l : two 0 0) (pair r' l')
            (shift_m Cr (@svar _ _ Cr kcr scr) (B := zsub (false :: true :: nil) (⟪[k] | r | []⟫ : scopes 1 0)) (ext_depth φ) (ext_depth_K φ))
            (fun K2 L2 y v => shift_mc Cl ctl (B := zsub (true :: false :: true :: nil) (yz SL 1 (pair ⟪[k] | r | []⟫ l : two 1 0))) c d E
                                (zjL0 K2) L2 (jtoL0 y) v : Cl @ refocus (zjL0 K2) L2)
            (fun K2 L2 y v => shift_mc Cl ctl (B := zsub (true :: false :: true :: nil) (yz SL 1 (setx (pair ⟪[k] | r | []⟫ l : two 1 0) r'))) c d E
                                (zjL0 K2) L2 (jtoL0 y) v : Cl @ refocus (zjL0 K2) L2)
            _ (pair (pair (second (zleft (first K))) (pair (focus (first K)) (zright (first K)))) (second K) : two 0 0) L
            (pair (second (first X)) (pair (first (second X)) (second (second X))))
            A).
  intros K2 L2 X2 v.
  exact (c_var _ _ _ _ _ (@commute_ok 0 0 SL 0 _ _ Cl vw11_c _ ctl cc) _ _ _ _ _ (viR SL 0 X2) _).
Qed.

End Swap11K.

Section Swap11D.

(** The left sort's carrier does not have the right sort. *)
Context {F : arity (radd 1 2)} {Cl : arity (radd 0 1)} {Cr : arity (radd 0 1)}.
Context {ktl : FamKleisli 0 2 (true :: false :: false :: nil) Cl F} {ktr : FamKleisli 2 0 (false :: false :: true :: nil) Cr F}
  {kcl : SortKleisli 0 0 Cl} {scl : SortSyntax 0 0 Cl} {kcr : SortKleisli 0 0 Cr} {scr : SortSyntax 0 0 Cr}.

Local Notation ctl := (@svar _ _ Cl kcl scl).

Definition vw11_l' : IKl (a := 0) (b := 1) SR 0 (true :: false :: nil) Cl F :=
  fun B mx g K L x t => @fkleisli 0 2 (true :: false :: false :: nil) Cl F ktl (zi SR 0 B) mx g (zi SR 0 K) L x t.
Definition vw11_r' : IKl (a := 1) (b := 0) SL 0 (false :: true :: nil) Cr F :=
  fun B mx g K L x t => @fkleisli 2 0 (false :: false :: true :: nil) Cr F ktr (zi SL 0 B) mx g (zi SL 0 K) L x t.
Definition vw11_rl' : IKl (a := 1) (b := 0) SL 1 (false :: true :: nil) Cr F :=
  fun B mx g K L x t => @fkleisli 2 0 (false :: false :: true :: nil) Cr F ktr (zi SL 1 B) mx g (zi SL 1 K) L x t.

Definition fh11_d : FHyp vw11_rl' ktl :=
  fun B M g f f' => forall K L (X : step2 SL 1 B M K L) A,
    skleisli (kp := kcl) (zsub (true :: false :: false :: nil) (yz SL 1 B)) (second M) f
      (restrict (true :: false :: false :: nil) (ydesc SL 1 (vjL SL 1 X))) A
    = skleisli (kp := kcl) (zsub (true :: false :: false :: nil) (yz SL 1 (setx B (first M)))) (second M) f'
        (restrict (true :: false :: false :: nil) (ydesc SL 1 (vjR SL 1 X))) A.

Context {cF : CommuteF (kx := vw11_rl') ktl (fh := fh11_d)}.

Lemma swap11_d : swap11_stmt (F := F) (kl := vw11_l') (kcl := kcl) (scl := scl) (kr := vw11_r') (kcr := kcr) (scr := scr).
Proof.
  intros l l' r r' k c d E φ u; symmetry.
  refine (@commuteF_ok 1 0 SL 1 _ _ F vw11_rl' _ _ ktl fh11_d cF (pair ⟪[k] | r | []⟫ l) (pair r' l')
            (shift_m Cr (@svar _ _ Cr kcr scr) (B := zsub (false :: true :: nil) (⟪[k] | r | []⟫ : scopes 1 0)) (ext_depth φ) (ext_depth_K φ))
            (shift_mc Cl ctl (B := zsub (true :: false :: false :: nil) (yz SL 1 (pair ⟪[k] | r | []⟫ l : two 1 0))) c d E)
            (shift_mc Cl ctl (B := zsub (true :: false :: false :: nil) (yz SL 1 (setx (pair ⟪[k] | r | []⟫ l : two 1 0) r'))) c d E)
            _ (pair ⟪[k] | r | []⟫ l) (pair r' l') (shere2 SL 1) u).
  intros K L X A; destruct K as [[[kK []] [rK []]] lK]; reflexivity.
Qed.

End Swap11D.

(** ** No other sorts: nothing to weaken *)
Lemma w00_facts {F : arity (radd 0 1)} (tv : forall K, var (focus K) -> F @ K) {kp : SortKleisli 0 0 F} (o : OtherKl 0 0 F) :
  wk_facts F tv kp (wks_of o).
Proof.
  destruct o as [[] []].
  split; [intros [] [] k u; reflexivity|].
  split; [intros [] [] [] [] [] [] wl1 wl2 wr1 wr2 k u; reflexivity|].
  split; [intros [] [] [] [] wl wr k v; reflexivity|].
  intros [] [] [] [] wl wr k l h T; reflexivity.
Qed.


(** A family's weakening's facts, from the lemma for its shape (the pairs'
    commuting instances found by search). *)
Ltac wk_facts_build :=
  lazymatch goal with |- @wk_facts ?a ?b ?F ?tv0 ?kp (wks_of ?o) =>
    (* the variables as the user's instances have them *)
    let tv := eval hnf in tv0 in
    first
      [ exact (@w00_facts F tv kp o)
      | exact (@w10_facts F kp tv _ _ _ _ _ _ _)
      | exact (@w01_facts F kp tv _ _ _ _ _ _ _)
      | exact (@w20_facts F kp tv _ _ _ _ _ _ _ _ _ _ _ _ (swap20_k (cF := _) (cc := _)) _ _)
      | exact (@w20_facts F kp tv _ _ _ _ _ _ _ _ _ _ _ _ (swap20_d (cF := _)) _ _)
      | exact (@w02_facts F kp tv _ _ _ _ _ _ _ _ _ _ _ _ (swap02_k (cF := _) (cc := _)) _ _)
      | exact (@w02_facts F kp tv _ _ _ _ _ _ _ _ _ _ _ _ (swap02_d (cF := _)) _ _)
      | exact (@w11_facts F kp tv _ _ _ _ _ _ _ _ _ _ _ _ (swap11_k (cF := _) (cc := _)) _ _)
      | exact (@w11_facts F kp tv _ _ _ _ _ _ _ _ _ _ _ _ (swap11_d (cF := _)) _ _) ]
  end.

(** Along one binder of another sort, a family's weakening is that sort's
    substitution by [⟦ \ · as _ ⟧] ([xsh_wkext]): the equation [names]
    shows the weakened payloads by, for the family's shape. *)
Ltac wks_display :=
  intros ?k ?u;
  (* the arguments given from the goal: left to unification, they would
     be solved from the equation's type first, by unfolding *)
  lazymatch goal with
  | |- @wks_of 1 0 ?F _ ?Kl ?Kl' ?Kr ?Kr' ?wl ?wr ?k ?u = _ =>
      refine (eq_trans (wks_of10_xsh (F := F) Kl Kl' Kr Kr' wl wr k u) _)
  | |- @wks_of 0 1 ?F _ ?Kl ?Kl' ?Kr ?Kr' ?wl ?wr ?k ?u = _ =>
      refine (eq_trans (wks_of01_xsh (F := F) Kl Kl' Kr Kr' wl wr k u) _)
  | |- @wks_of 2 0 ?F _ ?Kl _ ?Kr _ _ _ ?k ?u = _ =>
      first
        [ refine (eq_trans (wks20_far (F := F) Kl Kr _ k _ u) _)
        | refine (eq_trans (wks20_near (F := F) Kl Kr _ k _ u) _) ];
      lazymatch goal with
      | |- pf ?Kl ?f ?k ?Kr ?e ?u = _ => refine (eq_trans (pf_xsh Kl f k Kr e u) _)
      | |- pn ?Kl ?n ?k ?Kr ?e ?u = _ => refine (eq_trans (pn_xsh Kl n k Kr e u) _)
      end
  | |- @wks_of 0 2 ?F _ ?Kl _ ?Kr _ _ _ ?k ?u = _ =>
      first
        [ refine (eq_trans (wks02_far (F := F) Kl Kr _ k _ u) _)
        | refine (eq_trans (wks02_near (F := F) Kl Kr _ k _ u) _) ];
      unfold pf2, pn2
  | |- @wks_of 1 1 ?F _ ?Kl _ ?Kr _ _ _ ?k ?u = _ =>
      first
        [ refine (eq_trans (wks11_left (F := F) Kl Kr _ k _ u) _)
        | refine (eq_trans (wks11_right (F := F) Kl Kr _ k _ u) _) ];
      unfold pl11, pr11
  end;
  lazymatch goal with
  | |- xsh ?dd ?q ?Z (ext_depth ?e) _ ?u = _ => refine (eq_trans (xsh_wkext dd q Z e u) _)
  end;
  reflexivity.

(** The facts, where a lemma of [Subst.v] asks for them: found as above,
    once the lemma's other arguments have fixed the family. *)
Notation wk_found := ltac:(wk_facts_build) (only parsing).
