(** * Prototype: the substitution of a sort of several, and its laws

    [apply Bo a] is the morphism of an adjustment [a] of the focused sort,
    its payloads terms at [Bo]'s other scopes ([F @ refocus Bo k]), along
    any descent: the library's [ggapply] with descents for witnesses
    ([main] for the sort's own binders), variable results built at the
    output scopes, and payload results weakened along the other sorts'
    binders crossed ([wk]).

    Weakening ([SortWeaken]) is a class: along one step, by the other
    sorts' parts of it, keeping the focused sort's variables, the
    identity along none, and a syntax map for the focused sort's
    substitution at the root ([wks_kleisli]: the law today's [SyntaxMap]
    is).  With no other sorts it is the identity ([weaken00]).

    The laws of substitution are proved here directly over descents.  A
    morphism of the focused sort that sends a variable along a descent to
    a result weakened along it ([wkm h], for [h] along the sort's own
    binders) is a natural one; [apply] is one ([gapply0_natural]), and
    for them a substitution along a descent of a weakened term is the
    weakening of one at the root ([kl_wk]).
    Build with
      rocq compile -R theories ShiftedNames -Q proto/sorts Proto proto/sorts/Focus.v
      rocq compile -R theories ShiftedNames -Q proto/sorts Proto proto/sorts/MSubst.v *)

From Stdlib Require Import PArith Arith List Lia Bool StrictProp.
From ShiftedNames.Core Require Import Trie Label Var Counts Based Skew ATrie Repr Point Deep Compose
  Lookup Adjustment Laws Scoped Indexed Normalise Conv Names.
From ShiftedNames.Core Require Syntax Subst PMap.
Import Syntax (ext, ext_here, ext_under, ext_depth, ext_var, ext_app, ext_left, ext_right, ext_mid,
  ext_depth_K, ext_depth_L, ext_depth_app, ext_depth_left, ext_depth_right).
Import Subst (up, down, aok, aok_scoped, absn, adj_aok, outer, option_cases, W_inner, W_down, W_HL, W_tHL, outer_down_wf,
  pay_var_wf, pay_payload_ok, top_HL, top_aok, top_var_wf, top_payload_ok, res_wf, napply_depth_aok,
  up_down, down_up, up_shift, down0, up0, napply_rcompose, napply_rlift, napply_nweaken).
From Proto Require Import Focus.

(** A zipper from its parts. *)
Definition zat {a b} (l : vec a) (k : nat) (r : vec b) : scopes a b := pair l (pair k r).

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

(** ** Weakening along the other sorts *)

Section Wk.

Context {na nb : nat} {F : arity (radd na (S nb))}.

(** Along one step, by its other sorts' parts. *)
Definition wks_ty : Type :=
  forall Kl Kl' Kr Kr', wit na Kl Kl Kl' Kl' -> wit nb Kr Kr Kr' Kr' ->
    forall k, F @ zat Kl k Kr -> F @ zat Kl' k Kr'.

(** Along a descent: step by step, in order. *)
Fixpoint wk_with (w : wks_ty) {B M K L} (x : descent na nb B M K L) k : F @ refocus B k -> F @ refocus K k :=
  match x in path _ _ _ K0 L0 return F @ refocus B k -> F @ refocus K0 k with
  | pnil => fun u => u
  | psnoc x s => fun u => w _ _ _ _ (first s) (second (second s)) k (wk_with w x k u)
  end.

(** A natural morphism: along the sort's own binders [h], its result
    weakened along the others. *)
Definition wkm_with (w : wks_ty) {B : scopes na nb} {n p} (h : forall k l, ext n p k l -> var k -> F @ refocus B l)
  : morph na nb F (refocus B n) p :=
  fun K L x v => wk_with w x L (h _ _ (main x) v).

End Wk.

Class SortWeaken (na nb : nat) (F : arity (radd na (S nb))) {kp : SortKleisli na nb F} {sy : SortSyntax na nb F} := {
  wks : forall Kl Kl' Kr Kr', wit na Kl Kl Kl' Kl' -> wit nb Kr Kr Kr' Kr' ->
    forall k, F @ zat Kl k Kr -> F @ zat Kl' k Kr';
  (** Along no binders, nothing. *)
  wks_here : forall Kl Kr k u, wks Kl Kl Kr Kr (whome na Kl Kl) (whome nb Kr Kr) k u = u;
  (** The focused sort's variables are kept. *)
  wks_var : forall Kl Kl' Kr Kr' wl wr k v,
    wks Kl Kl' Kr Kr' wl wr k (svar (zat Kl k Kr) v) = svar (zat Kl' k Kr') v;
  (** A syntax map for the focused sort's substitution at the root. *)
  wks_kleisli : forall Kl Kl' Kr Kr' wl wr k l (h : forall k2 l2, ext k l k2 l2 -> var k2 -> F @ zat Kl l2 Kr) T,
    wks Kl Kl' Kr Kr' wl wr l (skleisli (zat Kl k Kr) l (wkm_with wks (B := zat Kl k Kr) h) here T)
    = skleisli (zat Kl' k Kr') l
        (wkm_with wks (B := zat Kl' k Kr') (fun k2 l2 e v => wks Kl Kl' Kr Kr' wl wr l2 (h k2 l2 e v))) here
        (wks Kl Kl' Kr Kr' wl wr k T) }.

Arguments wks {na nb F kp sy SortWeaken} {Kl Kl' Kr Kr'} wl wr k u : rename.

(** With no other sorts, nothing to weaken. *)
Section W00.
Context (F : arity (radd 0 1)) {kp : SortKleisli 0 0 F} {sy : SortSyntax 0 0 F}.

Definition wks00 : forall Kl Kl' Kr Kr', wit 0 Kl Kl Kl' Kl' -> wit 0 Kr Kr Kr' Kr' ->
    forall k, F @ zat Kl k Kr -> F @ zat Kl' k Kr' := fun _ _ _ _ _ _ _ u => u.

Lemma wks00_var Kl Kl' Kr Kr' wl wr k v :
  wks00 Kl Kl' Kr Kr' wl wr k (svar (zat Kl k Kr) v) = svar (zat Kl' k Kr') v.
Proof. destruct Kl, Kl', Kr, Kr'; reflexivity. Qed.

Lemma wks00_kleisli Kl Kl' Kr Kr' wl wr k l (h : forall k2 l2, ext k l k2 l2 -> var k2 -> F @ zat Kl l2 Kr) T :
  wks00 Kl Kl' Kr Kr' wl wr l (skleisli (zat Kl k Kr) l (wkm_with wks00 (B := zat Kl k Kr) h) here T)
  = skleisli (zat Kl' k Kr') l
      (wkm_with wks00 (B := zat Kl' k Kr') (fun k2 l2 e v => wks00 Kl Kl' Kr Kr' wl wr l2 (h k2 l2 e v))) here
      (wks00 Kl Kl' Kr Kr' wl wr k T).
Proof. destruct Kl, Kl', Kr, Kr'; reflexivity. Qed.

#[export] Instance weaken00 : SortWeaken 0 0 F :=
  {| wks := wks00; wks_here _ _ _ _ := eq_refl; wks_var := wks00_var; wks_kleisli := wks00_kleisli |}.

End W00.

(** ** Descents, and weakening along them *)

Section MSubst.

Context {na nb : nat} {F : arity (radd na (S nb))} {kp : SortKleisli na nb F} {sy : SortSyntax na nb F}
  {wn : SortWeaken na nb F}.

Local Notation kl f x t := (skleisli _ _ f x t).
Local Notation tv := svar.
Local Notation LW := (@slaws _ _ _ kp sy).
Local Notation wk := (wk_with (F := F) (@wks _ _ _ _ _ wn)).
Local Notation wkm B h := (wkm_with (F := F) (@wks _ _ _ _ _ wn) (B := B) h).
Local Notation descent := (descent na nb).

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
Proof. induction x2; cbn; [reflexivity|]. unfold fapp in IHx2; rewrite IHx2, ext_app_assoc; reflexivity. Qed.

Lemma depth_fapp {B M K L K' L'} (x1 : descent B M K L) (x2 : descent K L K' L') :
  ext_depth (main (fapp x1 x2)) = ext_depth (main x2) + ext_depth (main x1).
Proof. rewrite main_fapp, ext_depth_app; reflexivity. Qed.

Lemma depth_fleft {B M K L} Mi (x : descent B M K L) : ext_depth (main (fleft Mi x)) = ext_depth (main x).
Proof.
  induction x as [|K L K' L' x IH s]; cbn [fleft main]; [reflexivity|].
  rewrite !ext_depth_app, IH; f_equal; apply ext_depth_left.
Qed.

Lemma depth_fright {B M K L} Mi (x : descent B M K L) : ext_depth (main (fright Mi x)) = ext_depth (main x).
Proof.
  induction x as [|K L K' L' x IH s]; cbn [fright main]; [reflexivity|].
  rewrite !ext_depth_app, IH; f_equal; apply ext_depth_right.
Qed.

Lemma wk_fapp {B M K L K' L'} (x1 : descent B M K L) (x2 : descent K L K' L') k u :
  wk (fapp x1 x2) k u = wk x2 k (wk x1 k u).
Proof. induction x2; cbn; [reflexivity|]. unfold fapp in IHx2; rewrite IHx2; reflexivity. Qed.

(** Weakening sees only the other sorts: through a middle base it is the
    same. *)
Lemma wk_fleft {B M K L} Mi (x : descent B M K L) k u : wk (fleft Mi x) k u = wk x k u.
Proof. induction x; cbn [fleft wk_with]; [reflexivity|rewrite IHx; reflexivity]. Qed.

Lemma wk_fright {B M K L} Mi (x : descent B M K L) k u : wk (fright Mi x) k u = wk x k u.
Proof. induction x; cbn [fright wk_with]; [reflexivity|rewrite IHx; reflexivity]. Qed.

Lemma wk_var {B M K L} (x : descent B M K L) k v : wk x k (tv (refocus B k) v) = tv (refocus K k) v.
Proof. induction x; cbn [wk_with]; [reflexivity|rewrite IHx; apply wks_var]. Qed.

(** A descent along the sort's own binders only. *)
Definition dof {B : scopes na nb} {n p k l} (e : ext n p k l) : descent (refocus B n) p (refocus B k) l :=
  psnoc pnil (pair (whome na (zleft B) (zleft B)) (pair e (whome nb (zright B) (zright B)))
              : step na nb (refocus B n) p (refocus B k) l).

Lemma wk_dof {B n p k0 l0} (e : ext n p k0 l0) k u : wk (dof (B := B) e) k u = u.
Proof. apply wks_here. Qed.

Lemma depth_dof {B n p k l} (e : ext n p k l) : ext_depth (main (dof (B := B) e)) = ext_depth e.
Proof. cbn [main dof]; rewrite ext_depth_app; cbn; lia. Qed.

(** A morphism along the sort's own binders, rebased. *)
Definition rebase1 {G : nat -> Type} {n p k0 l0} (e : ext n p k0 l0) (h : forall k l, ext n p k l -> var k -> G l)
  : forall k l, ext k0 l0 k l -> var k -> G l :=
  fun k l e2 v => h k l (ext_app e e2) v.

(** ** Natural morphisms *)

(** Weakening along a descent is a syntax map at the root. *)
Lemma wk_kleisli {B M K L} (y : descent B M K L) k l (h : forall k2 l2, ext k l k2 l2 -> var k2 -> F @ refocus B l2) T :
  kl (wkm K (fun k2 l2 e v => wk y l2 (h k2 l2 e v))) here (wk y k T)
  = wk y l (kl (wkm B h) here T).
Proof.
  revert h T; induction y as [|K1 L1 K L y IH s]; intros h T; [reflexivity|].
  cbn [wk_with].
  refine (eq_trans (eq_sym (wks_kleisli _ _ _ _ (first s) (second (second s)) k l
                              (fun k2 l2 e v => wk y l2 (h k2 l2 e v)) (wk y k T))) _).
  exact (f_equal (wks (first s) (second (second s)) l) (IH h T)).
Qed.

(** Along a descent, a natural morphism on a weakened term is the
    weakening of the rebased one at the root. *)
Lemma kl_wk {B n p K L} (h : forall k l, ext n p k l -> var k -> F @ refocus B l)
    (y : descent (refocus B n) p K L) (T : F @ refocus B (focus K)) :
  kl (wkm B h) y (wk y (focus K) T)
  = wk y L (kl (wkm B (rebase1 (main y) h)) here T).
Proof.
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
Local Notation term := (fun k => F @ refocus Bo k).
Local Notation P := {k & F @ refocus Bo k}.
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
  multi (@Subst.ggapply term (scopes na nb) nat) rt x Kx Mx s L0 HL Hx.

Definition gapply0 (x : nadj) (Kx Mx s L0 : nat) (HL : Is_true_s (Nat.eqb L0 (s + Mx)))
  (Hx : Is_true_s (aok Kx Mx x)) : morph na nb F (refocus Bo Kx) L0 :=
  multi (@Subst.ggapply0 term (scopes na nb) nat) x Kx Mx s L0 HL Hx.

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
Proof. exact (multi (@Subst.ggapply_abs term (scopes na nb) nat) pres_ext n). Qed.

Lemma gapply0_inner x Kx Mx s L0 HL Hx {K L} (d : descent (refocus Bo Kx) L0 K L) v H :
  v_label (var_raw v) = None -> v_index (var_raw v) < ext_depth (main d) ->
  gapply0 x Kx Mx s L0 HL Hx K L d v = tv (out K L) (mk_var (var_raw v) H).
Proof. exact (multi (@Subst.ggapply0_inner term (scopes na nb) nat) x Kx Mx s L0 HL Hx d v H). Qed.

Lemma gapply0_var x Kx Mx s L0 HL Hx {K L} (d : descent (refocus Bo Kx) L0 K L) v w H :
  outer (ext_depth (main d)) (var_raw v) -> napply x (down (ext_depth (main d)) (var_raw v)) = inl w ->
  gapply0 x Kx Mx s L0 HL Hx K L d v = tv (out K L) (mk_var (up (s + ext_depth (main d)) w) H).
Proof. exact (multi (@Subst.ggapply0_var term (scopes na nb) nat) pres_ext x Kx Mx s L0 HL Hx d v w H). Qed.

Lemma gapply0_pay x Kx Mx s L0 HL Hx {K L} (d : descent (refocus Bo Kx) L0 K L) v u ρ HL' Hρ :
  outer (ext_depth (main d)) (var_raw v) -> napply x (down (ext_depth (main d)) (var_raw v)) = inr (u, ρ) ->
  gapply0 x Kx Mx s L0 HL Hx K L d v
  = wk d L (kl (gapply0 ρ (projT1 u) Mx (s + ext_depth (main d)) L HL' Hρ) here (projT2 u)).
Proof. exact (multi (@Subst.ggapply0_pay term (scopes na nb) nat) pres_ext x Kx Mx s L0 HL Hx d v u ρ HL' Hρ). Qed.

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
  all: f_equal; etransitivity; [|symmetry; exact (wks_here _ _ _ _)].
  all: apply kl_gapply0_s_eq.
  all: exact (f_equal (fun z => s + z) (eq_sym Dd)).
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
  fapp (psnoc pnil (sfocus (K := refocus Bo N) (L := M))) x.

Lemma main_dlift {N M K L} (x : descent (refocus Bo (S N)) (S M) K L) :
  main (dlift x) = ext_app (ext_under ext_here) (main x).
Proof. unfold dlift; rewrite main_fapp; reflexivity. Qed.

Lemma wk_dlift {N M K L} (x : descent (refocus Bo (S N)) (S M) K L) k u :
  wk (dlift x) k u = wk x k u.
Proof. unfold dlift; rewrite wk_fapp; f_equal; apply wks_here. Qed.

Lemma apply_lift_rebase {N M K L} (a : adj term N M) (x : descent (refocus Bo (S N)) (S M) K L) v :
  apply a K L (dlift x) v = apply (lift a) K L x v.
Proof.
  exact (multi (@Subst.gtop_lift_rebase term (scopes na nb) nat) pres_ext (fun N M K L x => dlift x)
           (fun N M K L x => main_dlift x) (fun N M K L x u m => wk_dlift x _ _) a x v).
Qed.

Theorem kl_apply_lift {N M K L} (a : adj term N M) (x : descent (refocus Bo (S N)) (S M) K L) t :
  kl (apply a) (dlift x) t = kl (apply (lift a)) x t.
Proof.
  unfold dlift; rewrite <- (kp_rebase LW).
  apply (kp_ext LW); intros K' L' x' v; unfold rebase_m.
  exact (apply_lift_rebase a x' v).
Qed.

(** *** Composition *)

Ltac sqa := apply Is_true_s_intro.

(** [lia] over a depth and a scope that appears in its type: both
    generalised first. *)
Ltac glia x := lazymatch type of x with path _ _ _ _ ?L => generalize (ext_depth (main x)); generalize L; intros; lia end.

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
  refine (eq_trans (wks_here _ _ _ _) _); exact (kl_gapply0_s_eq ρ (projT1 u) P' _ _ l HL2 HL' Hρ D (projT2 u)).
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
  all: pose proof (napply_ncompose (adj_raw a) ρ w0 (Subst.aok_wf _ _ _ Hx1b)) as Hc; fold ρ'' in Hc.
  all: destruct (napply ρ w0) as [w'|[u3 ρ3]] eqn:E.
  (* a variable of the payload *)
  1,3: assert (E' : napply ρ (down (ext_depth (main el)) (var_raw w)) = inl w') by (rewrite Ew0; exact E);
    assert (H1 : Is_true_s (wf_var (fmid Mid x2) (up (d + ext_depth (main el)) w')))
      by (sqa; apply (pay_var_wf ρ Kx M d Mid (main el) w0 w' Hx1b);
          [apply Nat.eqb_eq, Is_true_s_elim, HL1|exact Hv'|exact E]);
    unfold f; rewrite (gapply0_var _ _ _ _ _ _ _ el w w' H1 Houtl E'), (s_var _ _ _ _ _ LW);
    unfold g, wkm_with, rebase1; match goal with |- context [ha _ _ _ ?e ?v] => set (e3 := e); set (v3 := v) end; assert (DA3 : ext_depth e3 = ext_depth (main x2) + d) by exact DA;
    assert (Hr : outer (ext_depth e3) (var_raw v3))
      by (change (outer (ext_depth e3) (up (d + ext_depth (main el)) w')); rewrite DA3, DL, Nat.add_comm; apply Subst.outer_up);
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
      by (change (outer (ext_depth (main er)) (up (ext_depth (main el)) w)); rewrite DL, DR; apply Subst.outer_up);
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

Local Notation tvb := (fun k (v : var k) => tv (refocus Bo k) v).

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
    refine (eq_trans (wks_here _ _ _ _) _).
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
  assert (Hwy : nwf y) by apply (Subst.aok_wf _ _ _ Hy0).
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
        by (change (outer (s + ext_depth (main er)) (up (s + ext_depth (main x)) w)); rewrite DR; apply Subst.outer_up);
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
  rewrite (gapply0_natural (radj_n (rcompose W ρ)) (projT1 u) M d L HL (Is_true_s_intro Hρ) x v), (gapply0_natural (radj_n (rcompose W' ρ)) (projT1 u) M d L HL (Is_true_s_intro Hρ') x v); f_equal.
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
    rewrite (s_var _ _ _ _ _ LW), lower_rapply.
    rewrite (gapply0_natural (radj_n W) K M d L HL (Is_true_s_intro Hρ) here w).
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
  - apply (rv_le_pay M W W' HW IH (S (rdepth ρ))); lia.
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
  unfold sub0; rewrite !(s_var _ _ _ _ _ LW), (apply_natural a here v), (apply_natural a' here v').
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
  assert (Hout : outer (ext_depth (main (here (B := refocus Bo N) (M := M)))) (var_raw v)) by (unfold outer; cbn; lia).
  assert (Hd : down (ext_depth (main (here (B := refocus Bo N) (M := M)))) (var_raw v) = var_raw v) by apply down0.
  destruct (napply (radj_n (adj_raw a)) (var_raw v)) as [w|[u x]] eqn:E; intros H; cbn [rpack].
  - assert (H' : Is_true_s (wf_var M (up (ext_depth (main (here (B := refocus Bo N) (M := M)))) w)))
      by (cbn; rewrite up0; exact (Is_true_s_intro H)).
    rewrite (apply_var a here v w H' Hout) by (rewrite Hd; exact E).
    f_equal; apply var_eq; apply up0.
  - assert (Hx : nwf x) by exact (nwf_payload _ _ u x (radj_wf (adj_raw a)) E).
    assert (Hρ : aok (projT1 u) M x = true) by (apply (top_payload_ok a (var_raw v) u x); [apply Is_true_s_elim, var_ok|exact E]).
    rewrite (apply_pay a here v u x (W_tHL ext_here) (Is_true_s_intro Hρ) Hout) by (rewrite Hd; exact E).
    cbn [wk_with projT1 projT2]; unfold sub0.
    apply kl_ext_root; intros K L e w.
    rewrite (apply_gapply0 _ top_HL (top_aok _)); cbn [adj_raw].
    assert (PE : forall y (Ey : x = y) Hy, gapply0 x (projT1 u) M 0 M top_HL (Is_true_s_intro Hρ) K L e w
                                          = gapply0 y (projT1 u) M 0 M top_HL Hy K L e w)
      by (intros y <- Hy; reflexivity).
    apply PE; symmetry; apply radj_n_to_adj, Hx.
Qed.

Theorem subst_tvar_eval {N M} (a : adj term N M) (v : var N) :
  sub0 N M a (tvb N v) = Indexed.eval (tvb M) (fun K ρ u => sub0 K M ρ u) a v.
Proof. unfold sub0; rewrite (s_var _ _ _ _ _ LW); exact (apply_here_eval a v). Qed.

(** Substitution as the node [names] works on. *)
Definition subst_law : SubstLaw term tvb sub0 :=
  {| sl_var := @subst_tvar_eval; sl_rel := @subst_rel; sl_res := @subst_res; sl_id := @subst_identity; sl_comp := @subst_compose |}.

End Base.

(** ** Under a binder of another sort: the payloads weakened

    A step along other sorts' binders only ([sother]), from the bases
    [Bo] to [Bo']: rebased under it, the substitution is that of the
    adjustment whose payloads are weakened along it ([wkb]). *)
Section Other.

Context (Bo Bo' : scopes na nb) (wl : wit na (zleft Bo) (zleft Bo) (zleft Bo') (zleft Bo'))
  (wr : wit nb (zright Bo) (zright Bo) (zright Bo') (zright Bo')).

Definition wkb k (u : F @ refocus Bo k) : F @ refocus Bo' k := wks wl wr k u.

Definition sother {n p} : step na nb (refocus Bo n) p (refocus Bo' n) p :=
  pair wl (pair ext_here wr).

Lemma depth_other {n p K L} (x : descent (refocus Bo' n) p K L) :
  ext_depth (main (fapp (psnoc pnil (sother (n := n) (p := p))) x)) = ext_depth (main x).
Proof. exact (eq_trans (depth_fapp (psnoc pnil (sother (n := n) (p := p))) x) (Nat.add_0_r _)). Qed.

Lemma main_other {n p K L} (x : descent (refocus Bo' n) p K L) :
  main (fapp (psnoc pnil (sother (n := n) (p := p))) x) = main x.
Proof. rewrite main_fapp; apply ext_app_here_l. Qed.

Lemma gapply0_other n : forall ρ, nnest ρ < n ->
  forall Kx Mx s L0 HL Hx Hx' K L (x : descent (refocus Bo' Kx) L0 K L) v,
  gapply0 Bo ρ Kx Mx s L0 HL Hx K L (fapp (psnoc pnil sother) x) v
  = gapply0 Bo' (PMap.nmap (PMap.pmapf wkb) ρ) Kx Mx s L0 HL Hx' K L x v.
Proof.
  induction n as [|n IH]; intros ρ Hn Kx Mx s L0 HL Hx Hx' K L x v; [lia|].
  pose proof (depth_other x) as Dd.
  set (d := fapp (psnoc pnil (sother (n := Kx) (p := L0))) x) in *.
  pose proof (Is_true_s_elim Hx) as Hx0.
  destruct (option_cases (v_label (var_raw v))) as [[y El]|El];
    [|destruct (lt_dec (v_index (var_raw v)) (ext_depth (main x))) as [Hi|Hi]].
  2: { pose proof (W_inner (main x) _ El Hi) as H.
       assert (Hi' : v_index (var_raw v) < ext_depth (main d)) by (rewrite Dd; exact Hi).
       rewrite (gapply0_inner Bo ρ Kx Mx s L0 HL Hx d v H El Hi'), (gapply0_inner Bo' _ Kx Mx s L0 HL Hx' x v H El Hi).
       reflexivity. }
  all: assert (Hr : outer (ext_depth (main x)) (var_raw v)) by (unfold outer; intros; first [lia|congruence]).
  all: assert (Hr' : outer (ext_depth (main d)) (var_raw v)) by (rewrite Dd; exact Hr).
  all: pose proof (outer_down_wf (main x) v Hr) as Hv'.
  all: pose proof (PMap.napply_nmap (PMap.pmapf wkb) ρ (down (ext_depth (main x)) (var_raw v))) as En.
  all: destruct (napply ρ (down (ext_depth (main x)) (var_raw v))) as [w|[u ρ']] eqn:E; cbn [PMap.resmap] in En.
  all: assert (E' := E); rewrite <- Dd in E'.
  1,3: assert (H : Is_true_s (wf_var L (up (s + ext_depth (main x)) w)))
         by (apply Is_true_s_intro, (pay_var_wf ρ Kx Mx s L0 (main x) (down (ext_depth (main x)) (var_raw v)) w Hx0);
             [apply Nat.eqb_eq, Is_true_s_elim, HL|exact Hv'|exact E]);
       assert (H' : Is_true_s (wf_var L (up (s + ext_depth (main d)) w))) by (rewrite Dd; exact H);
       rewrite (gapply0_var Bo ρ Kx Mx s L0 HL Hx d v w H' Hr' E'), (gapply0_var Bo' _ Kx Mx s L0 HL Hx' x v w H Hr En);
       f_equal; apply var_eq; exact (f_equal (fun q => up (s + q) w) Dd).
  all: assert (Hρ : Is_true_s (aok (projT1 u) Mx ρ')) by (apply Is_true_s_intro, (pay_payload_ok ρ Kx Mx _ u ρ' Hx0 Hv' E)).
  all: assert (Hρ'' : Is_true_s (aok (projT1 u) Mx (PMap.nmap (PMap.pmapf wkb) ρ')))
         by (apply Is_true_s_intro; rewrite PMap.aok_nmap; exact (Is_true_s_elim Hρ)).
  all: pose proof (W_HL Mx s (main x) HL) as HL1.
  all: assert (HL2 : Is_true_s (Nat.eqb L ((s + ext_depth (main d)) + Mx))) by (rewrite Dd; exact HL1).
  all: rewrite (gapply0_pay Bo ρ Kx Mx s L0 HL Hx d v u ρ' HL2 Hρ Hr' E').
  all: rewrite (gapply0_pay Bo' _ Kx Mx s L0 HL Hx' x v (PMap.pmapf wkb u) (PMap.nmap (PMap.pmapf wkb) ρ') HL1 Hρ'' Hr En).
  all: rewrite (kl_gapply0_s_eq Bo ρ' (projT1 u) Mx _ _ L HL2 HL1 Hρ (f_equal (fun q => s + q) Dd) (projT2 u)).
  all: unfold d; rewrite wk_fapp; f_equal.
  all: refine (eq_trans (f_equal (wks wl wr L)
                           (kp_ext LW _ (wkm Bo (fun k l e v => gapply0 Bo ρ' (projT1 u) Mx (s + ext_depth (main x)) L HL1 Hρ _ _ (dof e) v))
                              (gapply0_wkm Bo ρ' (projT1 u) Mx (s + ext_depth (main x)) L HL1 Hρ) here (projT2 u))) _).
  all: refine (eq_trans (wks_kleisli (zleft Bo) (zleft Bo') (zright Bo) (zright Bo')
                           wl wr (projT1 u) L
                           (fun k l e v => gapply0 Bo ρ' (projT1 u) Mx (s + ext_depth (main x)) L HL1 Hρ _ _ (dof e) v)
                           (projT2 u)) _).
  all: change (kl (wkm Bo' (fun k2 l2 e v => wks wl wr l2 (gapply0 Bo ρ' (projT1 u) Mx (s + ext_depth (main x)) L HL1 Hρ _ _ (dof e) v)))
                   here (wkb _ (projT2 u))
               = kl (gapply0 Bo' (PMap.nmap (PMap.pmapf wkb) ρ') (projT1 u) Mx (s + ext_depth (main x)) L HL1 Hρ'') here (wkb _ (projT2 u))).
  all: apply (kp_ext LW); intros K2 L2 x2 v2; symmetry.
  all: assert (Hlt : nnest ρ' < n) by (pose proof (napply_depth_aok _ _ _ _ _ _ Hx0 E); lia).
  all: refine (eq_trans (eq_sym (IH ρ' Hlt (projT1 u) Mx _ L HL1 Hρ Hρ'' K2 L2 x2 v2)) _).
  all: rewrite (gapply0_natural Bo ρ' (projT1 u) Mx _ L HL1 Hρ (fapp (psnoc pnil sother) x2) v2), wk_fapp.
  all: unfold wkm_with; f_equal; cbn [wk_with]; f_equal.
  all: apply (f_equal (fun e => gapply0 Bo ρ' (projT1 u) Mx _ L HL1 Hρ _ _ (dof (B := Bo) e) v2)), main_other.
Qed.

Theorem kl_apply_other {N M} (a : adj (fun k => F @ refocus Bo k) N M) K L (x : descent (refocus Bo' N) M K L) t :
  skleisli _ _ (apply Bo a) (fapp (psnoc pnil sother) x) t = skleisli _ _ (apply Bo' (PMap.pmap wkb a)) x t.
Proof.
  rewrite <- (kp_rebase LW); apply (kp_ext LW); intros K' L' x' v; unfold rebase_m.
  rewrite (apply_gapply0 Bo a top_HL (top_aok a)), (apply_gapply0 Bo' (PMap.pmap wkb a) top_HL (top_aok (PMap.pmap wkb a))).
  apply (gapply0_other (S (nnest (radj_n (adj_raw a))))); lia.
Qed.

End Other.

End MSubst.

(** ** Another family over the sorts: its substitution and law

    A family [T] over sorts around the focus, containing the sort's
    family over the sorts [s] keeps: substituted along the carrier's
    [apply], at the other sorts' bases [Bt] (restricted, for the
    carrier). *)
Section Fam.

Context {aT bT : nat} {s : mask} {F : arity (radd (lkept s aT) (S (rkept s aT bT)))}
  {kp : SortKleisli _ _ F} {sy : SortSyntax _ _ F} {wn : SortWeaken _ _ F}
  {T : arity (radd aT (S bT))} {kt : FamKleisli aT bT s F T} {fs : FamSyntax aT bT s F T}.

Local Notation LW := (@slaws _ _ _ kp sy).

Context (Bt : scopes aT bT).
Local Notation term := (fun k => F @ refocus (zsub s Bt) k).

Definition fsub0 : forall N M, adj term N M -> T @ refocus Bt N -> T @ refocus Bt M :=
  fun N M a t => fkleisli (refocus Bt N) M (apply (zsub s Bt) a) here t.

Lemma fam_rel N M (a a' : adj term N M) :
  (forall v : var N, drel (lawbase (fun k (v : var k) => svar (refocus (zsub s Bt) k) v) (sub0 (zsub s Bt)))
                          (rapply (adj_raw a) (var_raw v)) (rapply (adj_raw a') (var_raw v))) ->
  forall t, fsub0 N M a t = fsub0 N M a' t.
Proof.
  intros H t; unfold fsub0.
  exact (fk_ext fs (B := refocus Bt N) (M := M) (apply (zsub s Bt) a) (apply (zsub s Bt) a')
           (apply_rv (zsub s Bt) a a' (fun v => drel_rv (zsub s Bt) M _ _ (H v))) here t).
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
  exact (fk_ext fs (B := refocus Bt N) (M := P') _ _ (fun K L x v => apply_compose (zsub s Bt) a b x v) here t).
Qed.

Definition fam_law : FamLaw (subst_law (zsub s Bt)) (fun k => T @ refocus Bt k) fsub0 :=
  {| fl_rel := fam_rel; fl_id := fam_id; fl_comp := fam_comp |}.

End Fam.
