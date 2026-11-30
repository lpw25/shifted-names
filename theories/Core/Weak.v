(** * A substitution's weakening, from the commuting instances

    Under a binder of another sort, a substitution's payloads are
    weakened along it: by that sort's substitution on the family, by the
    weakening adjustment ([wkext]).  The weakening's laws come from the
    pair's commuting instance ([Pair.v]): the other sort's substitution
    keeps this sort's variables ([c_var]) and moves past its Kleisli
    function ([c_move]); with several other sorts, their weakenings move
    past each other by the instance of their pair.

    A family's weakening is built for its shape (how many other sorts on
    each side of the substituted one), once, here: the commuting
    instances it needs are its parameters, found by search.  (A
    construction for any number of other sorts would need to see the
    same vector through two-hole zippers with different second holes,
    which agree only at known positions.) *)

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

#[export] Existing Instance weak10.

(** ** Two other sorts, to the left

    The nearer ([n]: left position 0, its zipper with the substituted
    sort right next to it) and the farther ([f]: left position 1, the
    nearer sort between).  A payload is weakened along the nearer sort's
    binders, then the farther's; the two shifts move past each other by
    the farther sort's law past the nearer on the family ([Swap20], from
    their [CommuteF] instance). *)
Section W20.

Context {F : arity (radd 2 1)} {kp : SortKleisli 2 0 F} (tv : forall K, var (focus K) -> F @ K).
Context {sn : mask} {Cn : arity (radd (lkept sn 1) (S (rkept sn 1 0)))} {kn : IKl (a := 1) (b := 0) 0 sn Cn F}
  {kcn : SortKleisli (lkept sn 1) (rkept sn 1 0) Cn} {scn : SortSyntax (lkept sn 1) (rkept sn 1 0) Cn} {knl : IKlLaws 0 kn}.
Context {sf : mask} {Cf : arity (radd (lkept sf 0) (S (rkept sf 0 1)))} {kf : IKl (a := 0) (b := 1) 1 sf Cf F}
  {kcf : SortKleisli (lkept sf 0) (rkept sf 0 1) Cf} {scf : SortSyntax (lkept sf 0) (rkept sf 0 1) Cf} {kfl : IKlLaws 1 kf}.

Local Notation LN := (@ikl_ok _ _ _ _ _ _ kn _ _ knl).
Local Notation LF' := (@ikl_ok _ _ _ _ _ _ kf _ _ kfl).

(** The substituted sort's zipper as each other sort's two-hole zipper. *)
Definition zn (Kl : vec 2) (k : nat) (Kr : vec 0) : two 1 0 := pair (pair (second Kl) (pair (first Kl) Kr)) k.
Definition zf (Kl : vec 2) (k : nat) (Kr : vec 0) : two 0 1 :=
  pair (pair (second (second Kl)) (pair (first (second Kl)) (pair (first Kl) Kr))) k.

(** Each other sort's substitution by the weakening adjustment. *)
Definition pn (Kl : vec 2) (n' : nat) k (Kr : vec 0) (e : ext (first Kl) (first Kl) n' n') (u : F @ zat Kl k Kr)
    : F @ zat (pair n' (second Kl) : vec 2) k Kr :=
  kn (setx (zn Kl k Kr) (first Kl)) n' (apply (zsub sn (first (zn Kl k Kr))) (wkext e)) (setx (zn Kl k Kr) (first Kl)) n' here u.

Definition pf (Kl : vec 2) (f' : nat) k (Kr : vec 0) (e : ext (first (second Kl)) (first (second Kl)) f' f') (u : F @ zat Kl k Kr)
    : F @ zat (pair (first Kl) (pair f' (second (second Kl))) : vec 2) k Kr :=
  kf (setx (zf Kl k Kr) (first (second Kl))) f' (apply (zsub sf (first (zf Kl k Kr))) (wkext e))
     (setx (zf Kl k Kr) (first (second Kl))) f' here u.

Definition wks20 : forall Kl Kl' Kr Kr', wit 2 Kl Kl Kl' Kl' -> wit 0 Kr Kr Kr' Kr' ->
    forall k, F @ zat Kl k Kr -> F @ zat Kl' k Kr' :=
  fun Kl Kl' Kr Kr' wl wr k u =>
    pf (pair (first Kl') (second Kl) : vec 2) (first (second Kl')) k Kr (first (second wl)) (pn Kl (first Kl') k Kr (first wl) u).

Lemma pn_xsh Kl n' k Kr e u : pn Kl n' k Kr e u = xsh 0 (kx := kn) (zn Kl k Kr) (ext_depth e) (ext_depth_K e) u.
Proof.
  exact (il_ext _ _ _ LN (setx (zn Kl k Kr) (first Kl)) n' _ _
           (fun K' L' x v => apply_wkext (zsub sn (first (zn Kl k Kr))) e x v) (setx (zn Kl k Kr) (first Kl)) n' here u).
Qed.

Lemma pf_xsh Kl f' k Kr e u : pf Kl f' k Kr e u = xsh 1 (kx := kf) (zf Kl k Kr) (ext_depth e) (ext_depth_K e) u.
Proof.
  exact (il_ext _ _ _ LF' (setx (zf Kl k Kr) (first (second Kl))) f' _ _
           (fun K' L' x v => apply_wkext (zsub sf (first (zf Kl k Kr))) e x v) (setx (zf Kl k Kr) (first (second Kl))) f' here u).
Qed.

(** The farther sort's shift moves past the nearer's (lifted) one. *)
Class Swap20 : Prop :=
  swap20 : forall (n n' f f' k : nat) (Kr : vec 0) c d (E : n' = d + n) (φ : ext f f f' f')
             (u : F @ zat (pair n (pair f tt) : vec 2) k Kr),
    xshc 0 (kx := kn) (zn (pair n (pair f' tt)) k Kr) c d E (pf (pair n (pair f tt)) f' k Kr φ u)
    = pf (pair n' (pair f tt)) f' k Kr φ (xshc 0 (kx := kn) (zn (pair n (pair f tt)) k Kr) c d E u).

Context {sw : Swap20} {cn : Commute (a := 1) (b := 0) 0 F (kx := kn) tv} {cf : Commute (a := 0) (b := 1) 1 F (kx := kf) tv}.

Lemma pn_here Kl k Kr u : pn Kl (first Kl) k Kr ext_here u = u.
Proof. exact (eq_trans (pn_xsh Kl (first Kl) k Kr ext_here u) (xsh_0 0 (kx := kn) (zn Kl k Kr) _ u)). Qed.

Lemma pf_here Kl k Kr u : pf Kl (first (second Kl)) k Kr ext_here u = u.
Proof. exact (eq_trans (pf_xsh Kl (first (second Kl)) k Kr ext_here u) (xsh_0 1 (kx := kf) (zf Kl k Kr) _ u)). Qed.

Lemma wks20_here Kl Kr k u : wks20 Kl Kl Kr Kr (whome 2 Kl Kl) (whome 0 Kr Kr) k u = u.
Proof.
  destruct Kl as [n [f []]]; unfold wks20; cbn [whome first second].
  rewrite pn_here; exact (pf_here (pair n (pair f tt)) k Kr u).
Qed.

(** The two other sorts' shifts move past each other. *)
Lemma pf_pn (n n' f f' k : nat) (Kr : vec 0) (en : ext n n n' n') (ef : ext f f f' f') (u : F @ zat (pair n (pair f tt) : vec 2) k Kr) :
  pn (pair n (pair f' tt)) n' k Kr en (pf (pair n (pair f tt)) f' k Kr ef u)
  = pf (pair n' (pair f tt)) f' k Kr ef (pn (pair n (pair f tt)) n' k Kr en u).
Proof.
  rewrite !pn_xsh, <- !(xshc_0 0 (kx := kn)).
  exact (swap20 n n' f f' k Kr 0 (ext_depth en) (ext_depth_K en) ef u).
Qed.

Lemma wks20_app (Kl Kl' Kl'' : vec 2) (Kr Kr' Kr'' : vec 0) wl1 wl2 wr1 wr2 k u :
  wks20 Kl Kl'' Kr Kr'' (wapp 2 _ _ _ _ _ _ wl1 wl2) (wapp 0 _ _ _ _ _ _ wr1 wr2) k u
  = wks20 Kl' Kl'' Kr' Kr'' wl2 wr2 k (wks20 Kl Kl' Kr Kr' wl1 wr1 k u).
Proof.
  destruct Kl as [n [f []]], Kl' as [n' [f' []]], Kl'' as [n'' [f'' []]], Kr, Kr', Kr'',
    wl1 as [en1 [ef1 []]], wl2 as [en2 [ef2 []]].
  unfold wks20; cbn [wapp first second].
  rewrite (pf_pn n' n'' f f' k tt en2 ef1).
  rewrite !pn_xsh, !pf_xsh.
  match goal with |- xsh 1 ?ZL ?dL ?EL (xsh 0 ?ZL' ?dL' ?EL' ?u0) = xsh 1 ?Z1 ?d1 ?E1 (xsh 1 ?Z2 ?d2 ?E2 (xsh 0 ?Z3 ?d3 ?E3 (xsh 0 ?Z4 ?d4 ?E4 ?u1))) =>
    change (xsh 1 Z1 d1 E1 (xsh 1 Z2 d2 E2 (xsh 0 Z3 d3 E3 (xsh 0 Z4 d4 E4 u1))))
      with (xsh 1 ZL d1 E1 (xsh 1 ZL d2 E2 (xsh 0 ZL' d3 E3 (xsh 0 ZL' d4 E4 u1))));
    rewrite (xsh_xsh_any 0 (kx := kn) ZL' d3 d4 dL' E3 E4 EL' u1 (ext_depth_app en1 en2));
    exact (eq_sym (xsh_xsh_any 1 (kx := kf) ZL d1 d2 dL E1 E2 EL (xsh 0 (kx := kn) ZL' dL' EL' u1) (ext_depth_app ef1 ef2)))
  end.
Qed.

(** The other sorts' substitutions keep this sort's variables. *)
Lemma wks20_var (Kl Kl' : vec 2) (Kr Kr' : vec 0) (wl : wit 2 Kl Kl Kl' Kl') (wr : wit 0 Kr Kr Kr' Kr') k (v : var k) :
  wks20 Kl Kl' Kr Kr' wl wr k (tv (zat Kl k Kr) v) = tv (zat Kl' k Kr') v.
Proof.
  destruct Kl as [n [f []]], Kl' as [n' [f' []]], Kr, Kr', wl as [en [ef []]].
  unfold wks20, pn, pf; cbn [first second].
  rewrite (c_var _ _ _ _ cn (zn (pair n (pair f tt)) k tt) n' (apply (zsub sn (first (zn (pair n (pair f tt)) k tt))) (wkext en))
             (zn (pair n (pair f tt)) k tt) n' here v).
  exact (c_var _ _ _ _ cf (zf (pair n' (pair f tt)) k tt) f' (apply (zsub sf (first (zf (pair n' (pair f tt)) k tt))) (wkext ef))
           (zf (pair n' (pair f tt)) k tt) f' here v).
Qed.

(** The nearer sort's piece moves past this sort's Kleisli function. *)
Section KlN.
Context (n n' f k l : nat) (en : ext n n n' n') (h : forall k2 l2, ext k l k2 l2 -> var k2 -> F @ zat (pair n (pair f tt) : vec 2) l2 (tt : vec 0)).

Let B := zn (pair n (pair f tt)) k tt.
Let g := apply (zsub sn (first B)) (wkext en).
Let fm : ymorph SR 0 (fun K : two 1 0 => F @ zi SR 0 K) B l :=
  fun K L y v => wkm_with (na := 2) (nb := 0) wks20 (B := zat (pair n (pair f tt) : vec 2) k (tt : vec 0)) h (zj0 K) L (jto0 y) v.
Let fm' : ymorph SR 0 (fun K : two 1 0 => F @ zi SR 0 K) (setx B n') l :=
  fun K L y v => wkm_with (na := 2) (nb := 0) wks20 (B := zat (pair n' (pair f tt) : vec 2) k (tt : vec 0))
                   (fun k2 l2 e2 v => pn (pair n (pair f tt)) n' l2 tt en (h k2 l2 e2 v)) (zj0 K) L (jto0 y) v.

Lemma pn_kl_hyp K L (X : step2 SR 0 B (pair n' l) K L) v :
  kn (sety B l) n' g (sety K (second L)) (first L) (viR 0 X) (fm K (second L) (vjL 0 X) v)
  = fm' (setx K (first L)) (second L) (vjR 0 X) v.
Proof.
  refine (eq_trans (il_ext _ _ _ LN (sety B l) n' g (shift_m Cn (@svar _ _ Cn kcn scn) (B := zsub sn (first (sety B l))) (ext_depth en) (ext_depth_K en))
                     (fun K' L' x v' => apply_wkext (zsub sn (first B)) en x v') _ _ (viR 0 X) _) _).
  destruct K as [[[nf []] [nK []]] kK], L as [Li Lj].
  unfold fm, fm'; cbv beta delta [wkm_with wk_with]; unfold wks20.
  assert (E' : Li = ext_depth en + nK)
    by (pose proof (ext_depth_L (main (viR 0 X))); pose proof (ext_depth_K (main (viR 0 X))); pose proof (ext_depth_K en); cbn in *; lia).
  etransitivity; [exact (xsh_along 0 (kx := kn) (sety B l) (sety (pair ⟪[nf] | nK | []⟫ kK : two 1 0) Lj) (ext_depth en) (ext_depth_K en) (viR 0 X) E' _)|].
  match goal with |- xshc 0 _ ?c ?d ?E (pf ?Kl1 ?fo ?k1 ?Kr1 ?phi ?u1) = _ =>
    etransitivity; [exact (swap20 nK Li f nf Lj tt c d E phi u1)|] end.
  match goal with |- pf ?a ?b ?c ?d ?e ?u = pf ?a' ?b' ?c' ?d' ?e' ?u' =>
    change (pf a b c d e u = pf a b c d e u'); apply f_equal end.
  repeat match goal with |- context [pn ?a ?b ?c ?d ?e ?w] => rewrite (pn_xsh a b c d e w) end.
  match goal with |- xshc 0 ?Z ?c ?d ?E (xsh 0 ?Z1 ?d1 ?E1 ?w) = xsh 0 ?Z2 ?d2 ?E2 (xsh 0 ?Z3 ?d3 ?E3 ?w') =>
    change (xshc 0 (kx := kn) Z c d E (xsh 0 (kx := kn) Z d1 E1 w) = xsh 0 (kx := kn) Z d2 E2 (xsh 0 (kx := kn) Z d3 E3 w'));
    rewrite (xsh_dd 0 (kx := kn) Z d1 c E1 (ext_depth_K (main (viR 0 X))) w w (depth_inp _) eq_refl);
    rewrite (xshc_xsh 0 (kx := kn) Z c d (ext_depth_K (main (viR 0 X))) (ext_depth_K en) E (ext_depth_L (main (viR 0 X))) w);
    apply (xsh_dd 0); [exact (eq_sym (depth_out _))|apply (xsh_dd 0); reflexivity]
  end.
Qed.

Lemma pn_kleisli (T : F @ zat (pair n (pair f tt) : vec 2) k (tt : vec 0)) :
  pn (pair n (pair f tt)) n' l tt en (skleisli (zat (pair n (pair f tt) : vec 2) k (tt : vec 0)) l
       (wkm_with (na := 2) (nb := 0) wks20 (B := zat (pair n (pair f tt) : vec 2) k (tt : vec 0)) h) here T)
  = skleisli (zat (pair n' (pair f tt) : vec 2) k (tt : vec 0)) l
      (wkm_with (na := 2) (nb := 0) wks20 (B := zat (pair n' (pair f tt) : vec 2) k (tt : vec 0))
         (fun k2 l2 e2 v => pn (pair n (pair f tt)) n' l2 tt en (h k2 l2 e2 v))) here
      (pn (pair n (pair f tt)) n' k tt en T).
Proof. exact (c_move _ _ _ _ cn B (pair n' l) g fm fm' pn_kl_hyp B (pair n' l) (shere2 0) T). Qed.

End KlN.

(** The farther sort's piece moves past this sort's Kleisli function. *)
Section KlF.
Context (n f f' k l : nat) (ef : ext f f f' f') (h : forall k2 l2, ext k l k2 l2 -> var k2 -> F @ zat (pair n (pair f tt) : vec 2) l2 (tt : vec 0)).

Let B := zf (pair n (pair f tt)) k tt.
Let g := apply (zsub sf (first B)) (wkext ef).
Let fm : ymorph SR 1 (fun K : two 0 1 => F @ zi SR 1 K) B l :=
  fun K L y v => wkm_with (na := 2) (nb := 0) wks20 (B := zat (pair n (pair f tt) : vec 2) k (tt : vec 0)) h
                   (zj0 (zmv K)) L (jto0 (jmv 0 y)) v.
Let fm' : ymorph SR 1 (fun K : two 0 1 => F @ zi SR 1 K) (setx B f') l :=
  fun K L y v => wkm_with (na := 2) (nb := 0) wks20 (B := zat (pair n (pair f' tt) : vec 2) k (tt : vec 0))
                   (fun k2 l2 e2 v => pf (pair n (pair f tt)) f' l2 tt ef (h k2 l2 e2 v)) (zj0 (zmv K)) L (jto0 (jmv 0 y)) v.

Lemma pf_kl_hyp K L (X : step2 SR 1 B (pair f' l) K L) v :
  kf (sety B l) f' g (sety K (second L)) (first L) (viR 1 X) (fm K (second L) (vjL 1 X) v)
  = fm' (setx K (first L)) (second L) (vjR 1 X) v.
Proof.
  refine (eq_trans (il_ext _ _ _ LF' (sety B l) f' g (shift_m Cf (@svar _ _ Cf kcf scf) (B := zsub sf (first (sety B l))) (ext_depth ef) (ext_depth_K ef))
                     (fun K' L' x v' => apply_wkext (zsub sf (first B)) ef x v') _ _ (viR 1 X) _) _).
  destruct K as [[[] [fK [nK []]]] kK], L as [Li Lj].
  unfold fm, fm'; cbv beta delta [wkm_with wk_with]; unfold wks20.
  assert (E' : Li = ext_depth ef + fK)
    by (pose proof (ext_depth_L (main (viR 1 X))); pose proof (ext_depth_K (main (viR 1 X))); pose proof (ext_depth_K ef); cbn in *; lia).
  etransitivity; [exact (xsh_along 1 (kx := kf) (sety B l) (sety (pair ⟪[] | fK | [nK]⟫ kK : two 0 1) Lj) (ext_depth ef) (ext_depth_K ef) (viR 1 X) E' _)|].
  match goal with |- _ = pf ?a ?b ?c ?d ?e (pn ?a2 ?b2 ?c2 ?d2 ?e2 (pf ?a3 ?b3 ?c3 ?d3 ?e3 ?w)) =>
    etransitivity; [|exact (f_equal (pf a b c d e) (eq_sym (pf_pn n nK f f' Lj tt e2 e3 w)))] end.
  repeat match goal with |- context [pf ?a ?b ?c ?d ?e ?w] => rewrite (pf_xsh a b c d e w) end.
  match goal with |- xshc 1 ?Z ?c ?d ?E (xsh 1 ?Z1 ?d1 ?E1 ?w) = xsh 1 ?Z2 ?d2 ?E2 (xsh 1 ?Z3 ?d3 ?E3 ?w') =>
    change (xshc 1 (kx := kf) Z c d E (xsh 1 (kx := kf) Z d1 E1 w) = xsh 1 (kx := kf) Z d2 E2 (xsh 1 (kx := kf) Z d3 E3 w'));
    rewrite (xsh_dd 1 (kx := kf) Z d1 c E1 (ext_depth_K (main (viR 1 X))) w w (depth_inp _) eq_refl);
    rewrite (xshc_xsh 1 (kx := kf) Z c d (ext_depth_K (main (viR 1 X))) (ext_depth_K ef) E (ext_depth_L (main (viR 1 X))) w);
    apply (xsh_dd 1); [exact (eq_sym (depth_out _))|apply (xsh_dd 1); reflexivity]
  end.
Qed.

Lemma pf_kleisli (T : F @ zat (pair n (pair f tt) : vec 2) k (tt : vec 0)) :
  pf (pair n (pair f tt)) f' l tt ef (skleisli (zat (pair n (pair f tt) : vec 2) k (tt : vec 0)) l
       (wkm_with (na := 2) (nb := 0) wks20 (B := zat (pair n (pair f tt) : vec 2) k (tt : vec 0)) h) here T)
  = skleisli (zat (pair n (pair f' tt) : vec 2) k (tt : vec 0)) l
      (wkm_with (na := 2) (nb := 0) wks20 (B := zat (pair n (pair f' tt) : vec 2) k (tt : vec 0))
         (fun k2 l2 e2 v => pf (pair n (pair f tt)) f' l2 tt ef (h k2 l2 e2 v))) here
      (pf (pair n (pair f tt)) f' k tt ef T).
Proof. exact (c_move _ _ _ _ cf B (pair f' l) g fm fm' pf_kl_hyp B (pair f' l) (shere2 1) T). Qed.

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

(** The weakening of a family with two other sorts, to the left. *)
Definition weak20 : weakening 2 0 F tv kp :=
  {| wks := wks20; wks_here := wks20_here; wks_app := wks20_app; wks_var := wks20_var; wks_kleisli := wks20_kleisli |}.

(** Along one binder of one of the two sorts, the weakening is that
    sort's substitution (the other's, along no binders, being nothing):
    how [names] writes it. *)
Lemma wks20_far1 (n f k : nat) (u : F @ zat (pair n (pair f tt) : vec 2) k (tt : vec 0)) :
  @wks _ _ _ _ _ weak20 (pair n (pair f tt)) (pair n (pair (S f) tt)) tt tt (pair ext_here (pair (ext_under ext_here) tt)) tt k u
  = pf (pair n (pair f tt)) (S f) k tt (ext_under ext_here) u.
Proof. exact (f_equal (pf (pair n (pair f tt)) (S f) k tt (ext_under ext_here)) (pn_here (pair n (pair f tt)) k tt u)). Qed.

Lemma wks20_near1 (n f k : nat) (u : F @ zat (pair n (pair f tt) : vec 2) k (tt : vec 0)) :
  @wks _ _ _ _ _ weak20 (pair n (pair f tt)) (pair (S n) (pair f tt)) tt tt (pair (ext_under ext_here) (pair ext_here tt)) tt k u
  = pn (pair n (pair f tt)) (S n) k tt (ext_under ext_here) u.
Proof. exact (pf_here (pair (S n) (pair f tt)) k tt _). Qed.

End W20.

#[export] Existing Instance weak20.

(** [Swap20] at the user's sorts, from their instances: the farther
    sort's law past the nearer on the family ([CommuteF], the nearer
    sort's function on the family being a family function), whose
    hypothesis, on the nearer sort's carrier, is the carrier's own law of
    the pair ([Commute]) if the carrier keeps the farther sort, and holds
    by computation if not.  The nearer sort's shift is a renaming, so the
    law's hypothesis on the carrier's variables holds by computation. *)
Ltac swap20_build0 :=
  lazymatch goal with |- @Swap20 ?F ?sn ?Cn ?kn ?kcn ?scn ?sf ?Cf ?kf ?kcf ?scf =>
    let n := fresh "n" in let n' := fresh "n'" in let f := fresh "f" in let f' := fresh "f'" in
    let k := fresh "k" in let Kr := fresh "Kr" in let c := fresh "c" in let d := fresh "d" in
    let E := fresh "E" in let φ := fresh "φ" in let u := fresh "u" in
    let K := fresh "K" in let L := fresh "L" in let X := fresh "X" in let A := fresh "A" in
    let fK := fresh "fK" in let kK := fresh "kK" in let nK := fresh "nK" in
    let ctv := constr:(@svar (lkept sn 1) (rkept sn 1 0) Cn kcn scn) in
    let kt := constr:(_ : FamKleisli 1 1 _ _ F) in
    let ky := lazymatch type of kt with FamKleisli _ _ ?m _ _ => m end in
    let kff := constr:(_ : FamKleisli 0 2 _ _ F) in
    let kfx := lazymatch type of kff with FamKleisli _ _ ?m _ _ => m end in
    let cF := constr:(_ : CommuteF (a := 0) (b := 1) (T := F) kt) in
    unfold Swap20; intros n n' f f' k Kr c d E φ u; destruct Kr; symmetry;
    refine (@commuteF_ok 0 1 _ _ F _ _ _ kt _ cF (pair ⟪[] | f | [k]⟫ n) (pair f' n')
              (apply (zsub (mdrop 1 kfx) (⟪[] | f | [k]⟫ : scopes 0 1)) (wkext φ))
              (shift_mc Cn ctv (B := zsub ky (zj0 (pair ⟪[] | f | [k]⟫ n : two 0 1))) c d E)
              (shift_mc Cn ctv (B := zsub ky (zj0 (setx (pair ⟪[] | f | [k]⟫ n : two 0 1) f'))) c d E)
              _ (pair ⟪[] | f | [k]⟫ n) (pair f' n') (shere2 0) u);
    intros K L X A;
    first
      [ let Hc := constr:(@commute_ok 0 0 0 _ _ Cn _ _ ctv _) in
        refine (c_move _ _ _ _ Hc (pair ⟪[] | f | []⟫ n : two 0 0) (pair f' n') (apply (zsub (mdrop 1 kfx) (⟪[] | f | [k]⟫ : scopes 0 1)) (wkext φ))
                  (fun K2 L2 y v => shift_mc Cn ctv (B := zsub ky (zj0 (pair ⟪[] | f | [k]⟫ n : two 0 1))) c d E (zj0 K2) L2 (jto0 y) v
                                    : Cn @ refocus (zj0 K2) L2)
                  (fun K2 L2 y v => shift_mc Cn ctv (B := zsub ky (zj0 (setx (pair ⟪[] | f | [k]⟫ n : two 0 1) f'))) c d E (zj0 K2) L2 (jto0 y) v
                                    : Cn @ refocus (zj0 K2) L2)
                  _ (pair (pair (zleft (first K)) (pair (focus (first K)) (second (zright (first K))))) (second K) : two 0 0) L
                  (pair (first X) (pair (first (second X)) (pair (first (second (second X))) (second (second (second (second X)))))))
                  A);
        intros; reflexivity
      | destruct K as [[[] [fK [kK []]]] nK]; reflexivity ]
  end.

Ltac swap20_build := abstract swap20_build0.

#[export] Hint Extern 1 (@Swap20 _ _ _ _ _ _ _ _ _ _ _) => swap20_build : typeclass_instances.
