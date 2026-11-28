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
From ShiftedNames.Core Require Syntax Subst.
Import Syntax (ext, ext_here, ext_under, ext_depth, ext_var, ext_app, ext_left, ext_right, ext_mid,
  ext_depth_K, ext_depth_L, ext_depth_app, ext_depth_left, ext_depth_right).
Import Subst (up, down, aok, absn, adj_aok, outer, option_cases, W_inner, W_down, W_HL, W_tHL, outer_down_wf,
  pay_var_wf, pay_payload_ok, top_HL, top_aok, top_var_wf, top_payload_ok, res_wf, napply_depth_aok,
  up_down, down_up, up_shift, down0, up0, napply_rcompose, napply_rlift, napply_nweaken).
From Proto Require Import Focus.

(** A zipper from its parts. *)
Definition zat {a b} (l : vec a) (k : nat) (r : vec b) : scopes a b := pair l (pair k r).

(** ** Weakening along the other sorts *)

Section Wk.

Context {na nb : nat} {F : arity (radd na (S nb))}.

(** Along one step, by its other sorts' parts. *)
Definition wks_ty : Type :=
  forall Kl Ll Kl' Ll' Kr Lr Kr' Lr', wit na Kl Ll Kl' Ll' -> wit nb Kr Lr Kr' Lr' ->
    forall k, F @ zat Kl k Kr -> F @ zat Kl' k Kr'.

(** Along a descent: step by step, in order. *)
Fixpoint wk_with (w : wks_ty) {B M K L} (x : descent na nb B M K L) k : F @ refocus B k -> F @ refocus K k :=
  match x in path _ _ _ K0 L0 return F @ refocus B k -> F @ refocus K0 k with
  | pnil => fun u => u
  | psnoc x s => fun u => w _ _ _ _ _ _ _ _ (first s) (second (second s)) k (wk_with w x k u)
  end.

(** A natural morphism: along the sort's own binders [h], its result
    weakened along the others. *)
Definition wkm_with (w : wks_ty) {B M : scopes na nb} {n p} (h : forall k l, ext n p k l -> var k -> F @ refocus B l)
  : morph na nb F (refocus B n) (refocus M p) :=
  fun K L x v => wk_with w x (focus L) (h _ _ (main x) v).

End Wk.

Class SortWeaken (na nb : nat) (F : arity (radd na (S nb))) {kp : SortKleisli na nb F} {sy : SortSyntax na nb F} := {
  wks : forall Kl Ll Kl' Ll' Kr Lr Kr' Lr', wit na Kl Ll Kl' Ll' -> wit nb Kr Lr Kr' Lr' ->
    forall k, F @ zat Kl k Kr -> F @ zat Kl' k Kr';
  (** Along no binders, nothing. *)
  wks_here : forall Kl Ll Kr Lr k u, wks Kl Ll Kl Ll Kr Lr Kr Lr (whome na Kl Ll) (whome nb Kr Lr) k u = u;
  (** The focused sort's variables are kept. *)
  wks_var : forall Kl Ll Kl' Ll' Kr Lr Kr' Lr' wl wr k v,
    wks Kl Ll Kl' Ll' Kr Lr Kr' Lr' wl wr k (svar (zat Kl k Kr) v) = svar (zat Kl' k Kr') v;
  (** A syntax map for the focused sort's substitution at the root. *)
  wks_kleisli : forall Kl Ll Kl' Ll' Kr Lr Kr' Lr' wl wr k l (h : forall k2 l2, ext k l k2 l2 -> var k2 -> F @ zat Kl l2 Kr) T,
    wks Kl Ll Kl' Ll' Kr Lr Kr' Lr' wl wr l (skleisli (zat Kl k Kr) (zat Ll l Lr) (wkm_with wks (B := zat Kl k Kr) (M := zat Ll l Lr) h) here T)
    = skleisli (zat Kl' k Kr') (zat Ll' l Lr')
        (wkm_with wks (B := zat Kl' k Kr') (M := zat Ll' l Lr') (fun k2 l2 e v => wks Kl Ll Kl' Ll' Kr Lr Kr' Lr' wl wr l2 (h k2 l2 e v))) here
        (wks Kl Ll Kl' Ll' Kr Lr Kr' Lr' wl wr k T) }.

Arguments wks {na nb F kp sy SortWeaken} {Kl Ll Kl' Ll' Kr Lr Kr' Lr'} wl wr k u : rename.

(** With no other sorts, nothing to weaken. *)
Section W00.
Context (F : arity (radd 0 1)) {kp : SortKleisli 0 0 F} {sy : SortSyntax 0 0 F}.

Definition wks00 : forall Kl Ll Kl' Ll' Kr Lr Kr' Lr', wit 0 Kl Ll Kl' Ll' -> wit 0 Kr Lr Kr' Lr' ->
    forall k, F @ zat Kl k Kr -> F @ zat Kl' k Kr' := fun _ _ _ _ _ _ _ _ _ _ _ u => u.

Lemma wks00_var Kl Ll Kl' Ll' Kr Lr Kr' Lr' wl wr k v :
  wks00 Kl Ll Kl' Ll' Kr Lr Kr' Lr' wl wr k (svar (zat Kl k Kr) v) = svar (zat Kl' k Kr') v.
Proof. destruct Kl, Kl', Kr, Kr'; reflexivity. Qed.

Lemma wks00_kleisli Kl Ll Kl' Ll' Kr Lr Kr' Lr' wl wr k l (h : forall k2 l2, ext k l k2 l2 -> var k2 -> F @ zat Kl l2 Kr) T :
  wks00 Kl Ll Kl' Ll' Kr Lr Kr' Lr' wl wr l (skleisli (zat Kl k Kr) (zat Ll l Lr) (wkm_with wks00 (B := zat Kl k Kr) (M := zat Ll l Lr) h) here T)
  = skleisli (zat Kl' k Kr') (zat Ll' l Lr')
      (wkm_with wks00 (B := zat Kl' k Kr') (M := zat Ll' l Lr') (fun k2 l2 e v => wks00 Kl Ll Kl' Ll' Kr Lr Kr' Lr' wl wr l2 (h k2 l2 e v))) here
      (wks00 Kl Ll Kl' Ll' Kr Lr Kr' Lr' wl wr k T).
Proof. destruct Kl, Ll, Kl', Ll', Kr, Lr, Kr', Lr'; reflexivity. Qed.

#[export] Instance weaken00 : SortWeaken 0 0 F :=
  {| wks := wks00; wks_here _ _ _ _ _ _ := eq_refl; wks_var := wks00_var; wks_kleisli := wks00_kleisli |}.

End W00.

(** ** Descents, and weakening along them *)

Section MSubst.

Context {na nb : nat} {F : arity (radd na (S nb))} {kp : SortKleisli na nb F} {sy : SortSyntax na nb F}
  {wn : SortWeaken na nb F}.

Local Notation kl f x t := (skleisli _ _ f x t).
Local Notation tv := svar.
Local Notation LW := (@slaws _ _ _ kp sy).
Local Notation wk := (wk_with (F := F) (@wks _ _ _ _ _ wn)).
Local Notation wkm B M h := (wkm_with (F := F) (@wks _ _ _ _ _ wn) (B := B) (M := M) h).
Local Notation descent := (descent na nb).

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
Definition dof {B : scopes na nb} {n p k l} (e : ext n p k l) : descent (refocus B n) (refocus B p) (refocus B k) (refocus B l) :=
  psnoc pnil (pair (whome na (zleft B) (zleft B)) (pair e (whome nb (zright B) (zright B)))
              : step na nb (refocus B n) (refocus B p) (refocus B k) (refocus B l)).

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
  kl (wkm K L (fun k2 l2 e v => wk y l2 (h k2 l2 e v))) here (wk y k T)
  = wk y l (kl (wkm B M h) here T).
Proof.
  revert h T; induction y as [|K1 L1 K L y IH s]; intros h T; [reflexivity|].
  cbn [wk_with].
  refine (eq_trans (eq_sym (wks_kleisli _ _ _ _ _ _ _ _ (first s) (second (second s)) k l
                              (fun k2 l2 e v => wk y l2 (h k2 l2 e v)) (wk y k T))) _).
  exact (f_equal (wks (first s) (second (second s)) l) (IH h T)).
Qed.

(** Along a descent, a natural morphism on a weakened term is the
    weakening of the rebased one at the root. *)
Lemma kl_wk {B M n p K L} (h : forall k l, ext n p k l -> var k -> F @ refocus B l)
    (y : descent (refocus B n) (refocus M p) K L) (T : F @ refocus B (focus K)) :
  kl (wkm B M h) y (wk y (focus K) T)
  = wk y (focus L) (kl (wkm B M (rebase1 (main y) h)) here T).
Proof.
  transitivity (kl (rebase_m _ _ y (wkm B M h)) here (wk y (focus K) T)); [symmetry; exact (kp_rebase LW _ y here _)|].
  etransitivity; [|exact (wk_kleisli y (focus K) (focus L) (rebase1 (main y) h) T)].
  apply (kp_ext LW); intros K2 L2 x v; unfold rebase_m, wkm_with, rebase1.
  rewrite wk_fapp, main_fapp; reflexivity.
Qed.

(** One step under a binder of the sort. *)
Definition sfocus {K L : scopes na nb} : step na nb K L (refocus K (S (focus K))) (refocus L (S (focus L))) :=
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
Local Notation multi f := (f (fun K : scopes na nb => focus K) (fun L : scopes na nb => focus L)
  (fun Kx L0 K L => descent (refocus Bo Kx) (refocus Bo L0) K L) (fun Kx L0 K L x => main x)
  (fun K L => F @ (out K L)) (fun K L rv H => tv (out K L) (mk_var rv H))
  (fun Kx L0 K L x u m => wk x (focus L) (kl m here (projT2 u)))) (only parsing).

Definition gapply (rt : counts -> lbase) (x : nadj) (Kx Mx s L0 : nat) (HL : Is_true_s (Nat.eqb L0 (s + Mx)))
  (Hx : Is_true_s (aok Kx Mx (absn rt x))) : morph na nb F (refocus Bo Kx) (refocus Bo L0) :=
  multi (@Subst.ggapply term (scopes na nb)) rt x Kx Mx s L0 HL Hx.

Definition gapply0 (x : nadj) (Kx Mx s L0 : nat) (HL : Is_true_s (Nat.eqb L0 (s + Mx)))
  (Hx : Is_true_s (aok Kx Mx x)) : morph na nb F (refocus Bo Kx) (refocus Bo L0) :=
  multi (@Subst.ggapply0 term (scopes na nb)) x Kx Mx s L0 HL Hx.

(** The morphism of a scoped adjustment. *)
Definition apply {N M} (a : adj term N M) : morph na nb F (refocus Bo N) (refocus Bo M) :=
  gapply LAbs (radj_n (adj_raw a)) N M 0 M (Is_true_s_intro (Nat.eqb_refl M)) (adj_aok a).

Lemma apply_gapply0 {N M} (a : adj term N M) HL Hx : apply a = gapply0 (radj_n (adj_raw a)) N M 0 M HL Hx.
Proof. reflexivity. Qed.

Lemma pres_ext Kx L0 K L (x : descent (refocus Bo Kx) (refocus Bo L0) K L) (u : P)
    (m1 m2 : morph na nb F (refocus Bo (projT1 u)) (refocus Bo (focus L))) :
  (forall K' L' x' v', m1 K' L' x' v' = m2 K' L' x' v') ->
  wk x (focus L) (kl m1 here (projT2 u)) = wk x (focus L) (kl m2 here (projT2 u)).
Proof. intros H; f_equal; apply (kp_ext LW), H. Qed.

(** *** What [gapply0] computes *)

Lemma gapply_abs n : forall rt x Kx Mx s L0 HL Hx, nnest x < n ->
  forall K L (d : descent (refocus Bo Kx) (refocus Bo L0) K L) v,
  gapply rt x Kx Mx s L0 HL Hx K L d v = gapply0 (absn rt x) Kx Mx s L0 HL Hx K L d v.
Proof. exact (multi (@Subst.ggapply_abs term (scopes na nb)) pres_ext n). Qed.

Lemma gapply0_inner x Kx Mx s L0 HL Hx {K L} (d : descent (refocus Bo Kx) (refocus Bo L0) K L) v H :
  v_label (var_raw v) = None -> v_index (var_raw v) < ext_depth (main d) ->
  gapply0 x Kx Mx s L0 HL Hx K L d v = tv (out K L) (mk_var (var_raw v) H).
Proof. exact (multi (@Subst.ggapply0_inner term (scopes na nb)) x Kx Mx s L0 HL Hx d v H). Qed.

Lemma gapply0_var x Kx Mx s L0 HL Hx {K L} (d : descent (refocus Bo Kx) (refocus Bo L0) K L) v w H :
  outer (ext_depth (main d)) (var_raw v) -> napply x (down (ext_depth (main d)) (var_raw v)) = inl w ->
  gapply0 x Kx Mx s L0 HL Hx K L d v = tv (out K L) (mk_var (up (s + ext_depth (main d)) w) H).
Proof. exact (multi (@Subst.ggapply0_var term (scopes na nb)) pres_ext x Kx Mx s L0 HL Hx d v w H). Qed.

Lemma gapply0_pay x Kx Mx s L0 HL Hx {K L} (d : descent (refocus Bo Kx) (refocus Bo L0) K L) v u ρ HL' Hρ :
  outer (ext_depth (main d)) (var_raw v) -> napply x (down (ext_depth (main d)) (var_raw v)) = inr (u, ρ) ->
  gapply0 x Kx Mx s L0 HL Hx K L d v
  = wk d (focus L) (kl (gapply0 ρ (projT1 u) Mx (s + ext_depth (main d)) (focus L) HL' Hρ) here (projT2 u)).
Proof. exact (multi (@Subst.ggapply0_pay term (scopes na nb)) pres_ext x Kx Mx s L0 HL Hx d v u ρ HL' Hρ). Qed.

Lemma gapply0_s_eq x Kx Mx L0 s s' (E : s = s') HL HL' Hx :
  gapply0 x Kx Mx s L0 HL Hx = gapply0 x Kx Mx s' L0 HL' Hx.
Proof. subst; reflexivity. Qed.

Lemma gapply0_pe x y (E : x = y) Kx Mx s L0 HL Hx Hy : gapply0 x Kx Mx s L0 HL Hx = gapply0 y Kx Mx s L0 HL Hy.
Proof. subst; reflexivity. Qed.

Lemma kl_gapply0_s_eq x Kx Mx s s' L0 HL HL' Hx (E : s = s') (u : F @ refocus Bo Kx) :
  kl (gapply0 x Kx Mx s L0 HL Hx) here u = kl (gapply0 x Kx Mx s' L0 HL' Hx) here u.
Proof. subst; reflexivity. Qed.

Lemma apply_inner {N M K L} (a : adj term N M) (d : descent (refocus Bo N) (refocus Bo M) K L) v H :
  v_label (var_raw v) = None -> v_index (var_raw v) < ext_depth (main d) -> apply a K L d v = tv (out K L) (mk_var (var_raw v) H).
Proof. rewrite (apply_gapply0 a top_HL (top_aok a)); apply gapply0_inner. Qed.

Lemma apply_var {N M K L} (a : adj term N M) (d : descent (refocus Bo N) (refocus Bo M) K L) v w H :
  outer (ext_depth (main d)) (var_raw v) -> napply (radj_n (adj_raw a)) (down (ext_depth (main d)) (var_raw v)) = inl w ->
  apply a K L d v = tv (out K L) (mk_var (up (ext_depth (main d)) w) H).
Proof. rewrite (apply_gapply0 a top_HL (top_aok a)); apply gapply0_var. Qed.

Lemma apply_pay {N M K L} (a : adj term N M) (d : descent (refocus Bo N) (refocus Bo M) K L) v u ρ HL' Hρ :
  outer (ext_depth (main d)) (var_raw v) -> napply (radj_n (adj_raw a)) (down (ext_depth (main d)) (var_raw v)) = inr (u, ρ) ->
  apply a K L d v = wk d (focus L) (kl (gapply0 ρ (projT1 u) M (ext_depth (main d)) (focus L) HL' Hρ) here (projT2 u)).
Proof. rewrite (apply_gapply0 a top_HL (top_aok a)); apply gapply0_pay. Qed.

(** *** Natural

    A result along a descent is the result along its own binders,
    weakened. *)
Lemma gapply0_natural x Kx Mx s L0 HL Hx {K L} (d : descent (refocus Bo Kx) (refocus Bo L0) K L) v :
  gapply0 x Kx Mx s L0 HL Hx K L d v
  = wk d (focus L) (gapply0 x Kx Mx s L0 HL Hx _ _ (dof (B := Bo) (main d)) v).
Proof.
  pose proof (depth_dof (B := Bo) (main d)) as Dd.
  set (d' := dof (B := Bo) (main d)) in *.
  destruct (option_cases (v_label (var_raw v))) as [[y El]|El];
    [|destruct (lt_dec (v_index (var_raw v)) (ext_depth (main d))) as [Hi|Hi]].
  2: { pose proof (W_inner (main d) _ El Hi) as H.
       assert (Hi' : v_index (var_raw v) < ext_depth (main d')) by (rewrite Dd; exact Hi).
       rewrite (gapply0_inner _ _ _ _ _ _ _ d v H El Hi), (gapply0_inner x Kx Mx s L0 HL Hx d' v H El Hi').
       symmetry; exact (wk_var d (focus L) _). }
  all: assert (Hr : outer (ext_depth (main d)) (var_raw v)) by (unfold outer; intros; first [lia|congruence]).
  all: assert (Hr' : outer (ext_depth (main d')) (var_raw v)) by (rewrite Dd; exact Hr).
  all: pose proof (Is_true_s_elim Hx) as Hx0.
  all: pose proof (outer_down_wf (main d) v Hr) as Hv'.
  all: destruct (napply x (down (ext_depth (main d)) (var_raw v))) as [w|[u ρ]] eqn:E.
  all: assert (E' := E); rewrite <- Dd in E'.
  1,3: assert (H : Is_true_s (wf_var (focus L) (up (s + ext_depth (main d)) w)))
         by (apply Is_true_s_intro, (pay_var_wf x Kx Mx s L0 (main d) (down (ext_depth (main d)) (var_raw v)) w Hx0);
             [apply Nat.eqb_eq, Is_true_s_elim, HL|exact Hv'|exact E]);
       assert (H' : Is_true_s (wf_var (focus L) (up (s + ext_depth (main d')) w))) by (rewrite Dd; exact H);
       rewrite (gapply0_var _ _ _ _ _ _ _ d v w H Hr E), (gapply0_var x Kx Mx s L0 HL Hx d' v w H' Hr' E');
       rewrite (wk_var d (focus L)); f_equal; apply var_eq; exact (f_equal (fun z => up (s + z) w) (eq_sym Dd)).
  all: assert (Hρ : Is_true_s (aok (projT1 u) Mx ρ)) by (apply Is_true_s_intro, (pay_payload_ok x Kx Mx _ u ρ Hx0 Hv' E)).
  all: pose proof (W_HL Mx s (main d) HL) as HL1.
  all: assert (HL2 : Is_true_s (Nat.eqb (focus L) ((s + ext_depth (main d')) + Mx))) by (rewrite Dd; exact HL1).
  all: rewrite (gapply0_pay _ _ _ _ _ _ _ d v u ρ HL1 Hρ Hr E), (gapply0_pay x Kx Mx s L0 HL Hx d' v u ρ HL2 Hρ Hr' E').
  all: f_equal; etransitivity; [|symmetry; exact (wks_here _ _ _ _ _ _)].
  all: apply kl_gapply0_s_eq.
  all: exact (f_equal (fun z => s + z) (eq_sym Dd)).
Qed.

Lemma apply_natural {N M K L} (a : adj term N M) (d : descent (refocus Bo N) (refocus Bo M) K L) v :
  apply a K L d v = wk d (focus L) (apply a _ _ (dof (B := Bo) (main d)) v).
Proof. rewrite !(apply_gapply0 a top_HL (top_aok a)); apply gapply0_natural. Qed.

(** As a natural morphism. *)
Lemma gapply0_wkm x Kx Mx s L0 HL Hx K L (d : descent (refocus Bo Kx) (refocus Bo L0) K L) v :
  gapply0 x Kx Mx s L0 HL Hx K L d v
  = wkm Bo Bo (fun k l e v => gapply0 x Kx Mx s L0 HL Hx _ _ (dof e) v) K L d v.
Proof. apply gapply0_natural. Qed.


(** *** Identity *)

Lemma apply_identity {N K L} (x : descent (refocus Bo N) (refocus Bo N) K L) v :
  apply identity K L x v = unit_m na nb F tv (B := refocus Bo N) (M := refocus Bo N) K L x v.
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
  all: assert (H : Is_true_s (wf_var (focus L) (up (0 + ext_depth e) (down (ext_depth e) (var_raw v)))))
         by (cbn [Nat.add]; rewrite (up_down _ _ Hr); apply (var_ok (ext_var e v))).
  all: rewrite (gapply0_var _ _ _ _ _ _ _ x v _ H Hr Hn).
  all: f_equal; apply var_eq; cbn; apply up_down, Hr.
Qed.

Theorem subst_identity {N} (t : F @ refocus Bo N) : kl (apply (N := N) identity) here t = t.
Proof.
  rewrite (kp_ext LW (apply identity) (unit_m na nb F tv (B := refocus Bo N) (M := refocus Bo N)) (fun K L x v => apply_identity x v)).
  apply (kp_unit LW).
Qed.

(** *** Under a binder of the sort: the lifted adjustment *)

(** A descent rebased under one binder of the sort at the root. *)
Definition dlift {N M K L} (x : descent (refocus Bo (S N)) (refocus Bo (S M)) K L) : descent (refocus Bo N) (refocus Bo M) K L :=
  fapp (psnoc pnil (sfocus (K := refocus Bo N) (L := refocus Bo M))) x.

Lemma main_dlift {N M K L} (x : descent (refocus Bo (S N)) (refocus Bo (S M)) K L) :
  main (dlift x) = ext_app (ext_under ext_here) (main x).
Proof. unfold dlift; rewrite main_fapp; reflexivity. Qed.

Lemma wk_dlift {N M K L} (x : descent (refocus Bo (S N)) (refocus Bo (S M)) K L) k u :
  wk (dlift x) k u = wk x k u.
Proof. unfold dlift; rewrite wk_fapp; f_equal; apply wks_here. Qed.

Lemma apply_lift_rebase {N M K L} (a : adj term N M) (x : descent (refocus Bo (S N)) (refocus Bo (S M)) K L) v :
  apply a K L (dlift x) v = apply (lift a) K L x v.
Proof.
  exact (multi (@Subst.gtop_lift_rebase term (scopes na nb)) pres_ext (fun N M K L x => dlift x)
           (fun N M K L x => main_dlift x) (fun N M K L x u m => wk_dlift x _ _) a x v).
Qed.

Theorem kl_apply_lift {N M K L} (a : adj term N M) (x : descent (refocus Bo (S N)) (refocus Bo (S M)) K L) t :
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
Ltac glia x := lazymatch type of x with path _ _ _ _ ?L => generalize (ext_depth (main x)); generalize (focus L); intros; lia end.

(** [a] along the sort's own binders. *)
Definition ha {M P'} (a : adj term M P') : forall k l, ext M P' k l -> var k -> F @ refocus Bo l :=
  fun k l e v => apply a _ _ (dof (B := Bo) e) v.

Lemma apply_wkm {M P'} (a : adj term M P') K L (x : descent (refocus Bo M) (refocus Bo P') K L) v :
  apply a K L x v = wkm Bo Bo (ha a) K L x v.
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
  refine (eq_trans (wks_here _ _ _ _ _ _) _); exact (kl_gapply0_s_eq ρ (projT1 u) P' _ _ l HL2 HL' Hρ D (projT2 u)).
Qed.

(** Substituting with [a] after applying an adjustment [ρ] to a payload
    term is applying [a ∘ ρ]: [a] at the root, rebased by [e']. *)
Lemma gapply0_compose n :
  forall ρ, nnest ρ < n ->
  forall Kx M P' Mid L (a : adj term M P') (e' : ext M P' Mid L) HL1 Hx1 HL2 Hx2 (u : F @ refocus Bo Kx),
  kl (wkm Bo Bo (rebase1 e' (ha a))) here (kl (gapply0 ρ Kx M (ext_depth e') Mid HL1 Hx1) here u)
  = kl (gapply0 (Compose.compose (radj_n (adj_raw a)) ρ) Kx P' (ext_depth e') L HL2 Hx2) here u.
Proof.
  induction n as [|n IH]; intros ρ Hdep Kx M P' Mid L a e' HL1 Hx1 HL2 Hx2 u; [lia|].
  set (d := ext_depth e') in *.
  set (ρ'' := Compose.compose (radj_n (adj_raw a)) ρ) in *.
  set (g := wkm Bo Bo (rebase1 e' (ha a))).
  set (f := gapply0 ρ Kx M d Mid HL1 Hx1).
  refine (eq_trans (eq_sym (kp_assoc LW (B := refocus Bo Kx) (M := refocus Bo L) Mid g f here u)) _).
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
       rewrite (wk_var er (focus L2)).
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
      assert (H2 : Is_true_s (wf_var (focus L2) (up (ext_depth e3) z)))
        by (sqa; apply (top_var_wf a e3 w' z Hw' E2));
      rewrite (ha_var a e3 v3 z H2 Hr E2'), (wk_var er (focus L2));
      assert (H3 : Is_true_s (wf_var (focus L2) (up (d + ext_depth (main x2)) z))) by (rewrite DA3, Nat.add_comm in H2; exact H2);
      rewrite (gapply0_var _ _ _ _ _ _ _ x2 w z H3 Hout Hc);
      f_equal; apply var_eq; exact (f_equal (fun q => up q z) (eq_trans DA3 (Nat.add_comm _ _)))
    | assert (E2' : napply (radj_n (adj_raw a)) (down (ext_depth e3) (var_raw v3)) = inr (u2, ρ2))
        by (rewrite Hdn; exact E2);
      assert (Hρ2 : aok (projT1 u2) P' ρ2 = true) by (apply (top_payload_ok a w' u2 ρ2 Hw' E2));
      rewrite (ha_pay a e3 v3 u2 ρ2 (W_tHL e3) (Is_true_s_intro Hρ2) Hr E2');
      rewrite (wk_fright Mid x2);
      assert (HL3 : Is_true_s (Nat.eqb (focus L2) ((d + ext_depth (main x2)) + P')))
        by (sqa; apply Nat.eqb_eq; assert (XL : focus L2 = ext_depth (main x2) + L) by exact (ext_depth_L (main x2)); apply Is_true_s_elim, Nat.eqb_eq in HL2; revert XL HL2; glia x2);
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
  all: assert (HL3 : Is_true_s (Nat.eqb (focus L2) ((d + ext_depth (main x2)) + P')))
         by (sqa; apply Nat.eqb_eq; assert (XL : focus L2 = ext_depth (main x2) + L) by exact (ext_depth_L (main x2)); apply Is_true_s_elim, Nat.eqb_eq in HL2; revert XL HL2; glia x2).
  all: rewrite (gapply0_pay _ _ _ _ _ _ _ x2 w u3 _ HL3 (Is_true_s_intro Hρ3') Hout Hc).
  all: rewrite (wk_fright Mid x2); f_equal.
  all: assert (HL4 : Is_true_s (Nat.eqb (focus L2) (ext_depth (ext_app e' (main er)) + P')))
         by (sqa; apply Is_true_s_elim, Nat.eqb_eq in HL3; apply Nat.eqb_eq; lia).
  all: assert (Eq4 : ext_depth (ext_app e' (main er)) = d + ext_depth (main x2)) by lia.
  all: assert (Hn3 : nnest ρ3 < n) by lia.
  all: refine (eq_trans _ (kl_gapply0_s_eq (Compose.compose (radj_n (adj_raw a)) ρ3) (projT1 u3) P' _ _ (focus L2) HL4 HL3 (Is_true_s_intro Hρ3') Eq4 (projT2 u3))).
  all: refine (eq_trans _ (IH ρ3 Hn3 (projT1 u3) M P' (fmid Mid x2) (focus L2) a (ext_app e' (main er)) HLb (Is_true_s_intro Hρ3) HL4 (Is_true_s_intro Hρ3') (projT2 u3))).
  all: apply (kp_ext LW); intros K4 L4 x4 v4; unfold wkm_with, rebase1; rewrite ext_app_assoc; reflexivity.
Qed.

Lemma apply_compose {N M P'} (a : adj term M P') (b : adj term N M) {K L} (x : descent (refocus Bo N) (refocus Bo P') K L) v :
  comp_m na nb F skleisli (B := refocus Bo N) (M := refocus Bo P') M (apply a) (apply b) K L x v = apply (compose a b) K L x v.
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
      assert (H2 : Is_true_s (wf_var (focus L) (up (ext_depth (main er)) z)))
        by (apply Is_true_s_intro, (top_var_wf a (main er) w z Hw E2));
      rewrite (apply_var (K := Ka) a er wv z H2 Hr2 E2');
      assert (H3 : Is_true_s (wf_var (focus L) (up d z))) by (rewrite DR in H2; exact H2);
      rewrite (apply_var (compose a b) x v z H3 Hr) by (cbn [adj_raw compose]; fold d; exact Hc);
      f_equal; apply var_eq; exact (f_equal (fun q => up q z) DR)
    | assert (E2' : napply (radj_n (adj_raw a)) (down (ext_depth (main er)) (var_raw wv)) = inr (u2, ρ2)) by (rewrite Hdn; exact E2);
      pose proof (top_payload_ok a w u2 ρ2 Hw E2) as Hρ2;
      rewrite (apply_pay (K := Ka) a er wv u2 ρ2 (W_tHL (main er)) (Is_true_s_intro Hρ2) Hr2 E2');
      rewrite (apply_pay (compose a b) x v u2 ρ2 (W_tHL (main x)) (Is_true_s_intro Hρ2) Hr)
        by (cbn [adj_raw compose]; fold d; exact Hc);
      rewrite (wk_fright M x); f_equal; exact (kl_gapply0_s_eq ρ2 (projT1 u2) P' _ _ (focus L) _ _ (Is_true_s_intro Hρ2) DR (projT2 u2)) ].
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
  all: rewrite (kp_ext LW (apply a) (wkm Bo Bo (ha a)) (apply_wkm a) er).
  all: rewrite (kl_wk (ha a) er), (wk_fright M x); f_equal.
  all: assert (HL1 : Is_true_s (Nat.eqb (fmid M x) (ext_depth (main er) + M)))
         by (apply Is_true_s_intro, Nat.eqb_eq; rewrite DR, <- DL; exact (ext_depth_L (main el))).
  all: rewrite (kl_gapply0_s_eq ρ _ M (ext_depth (main el)) (ext_depth (main er)) (fmid M x) (W_tHL (main el)) HL1 _ ltac:(lia)).
  all: assert (HL2 : Is_true_s (Nat.eqb (focus L) (ext_depth (main er) + P')))
         by (apply Is_true_s_intro, Nat.eqb_eq; rewrite DR; exact (ext_depth_L (main x))).
  all: rewrite (kl_gapply0_s_eq _ _ P' d (ext_depth (main er)) (focus L) (W_tHL (main x)) HL2 _ ltac:(lia)).
  all: apply (gapply0_compose (S (nnest ρ))); lia.
Qed.

Theorem subst_compose {N M P'} (a : adj term M P') (b : adj term N M) (t : F @ refocus Bo N) :
  kl (apply a) here (kl (apply b) here t) = kl (apply (compose a b)) here t.
Proof.
  refine (eq_trans (eq_sym (kp_assoc LW (B := refocus Bo N) (M := refocus Bo P') M (apply a) (apply b) here t)) _).
  apply (kp_ext LW); intros; apply apply_compose.
Qed.

End Base.

End MSubst.
