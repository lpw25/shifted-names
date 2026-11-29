(** * Prototype: System F's terms, weakened along type binders

    Substituting terms for term variables, a payload under type binders
    has its types shifted ([wks_tm]: the user's [kl_tmty] with a shift
    of the type sort).  Its laws: no binders, no shift; term variables
    stay; and a shift of types is a syntax map for term substitution at
    the root, by induction on the term along related descents.
    Build with
      rocq compile -R theories ShiftedNames -Q proto/sorts Proto proto/sorts/Focus.v
      rocq compile -R theories ShiftedNames -Q proto/sorts Proto proto/sorts/MSubst.v
      rocq compile -R theories ShiftedNames -Q proto/sorts Proto proto/sorts/SysF.v *)

From Stdlib Require Import Arith Lia StrictProp.
From ShiftedNames.Core Require Import Strict Label Var Scoped Indexed.
From ShiftedNames.Core Require Syntax.
Import Syntax (ext, ext_here, ext_under, ext_depth, ext_app, ext_depth_K, ext_depth_L).
From Proto Require Import Focus MSubst.

Local Notation tytv := (fun (K : scopes 0 0) (v : var (focus K)) => tyvar v).

(** Shifting the types of a term by [d] at the root. *)
Definition tsh {n n' k} (d : nat) (E : n' = d + n) (u : tm n k) : tm n' k :=
  kl_tmty (B := ⟪[] | n | [k]⟫) (M := n') (shift_m ty tytv (B := ⟪[] | n | []⟫) d E) here u.

Definition wks_tm : forall Kl Kl' Kr Kr', wit 1 Kl Kl Kl' Kl' -> wit 0 Kr Kr Kr' Kr' ->
    forall k, tm @ zat Kl k Kr -> tm @ zat Kl' k Kr' :=
  fun Kl Kl' Kr Kr' wl wr k u => tsh (ext_depth (first wl)) (ext_depth_K (first wl)) u.

Lemma tsh_0 {n k} (E : n = 0 + n) (u : tm n k) : tsh 0 E u = u.
Proof.
  unfold tsh.
  refine (eq_trans (fk_ext tmty_laws (B := ⟪[] | n | [k]⟫) (M := n) _ (unit_m 0 0 ty tytv (B := ⟪[] | n | []⟫))
                      (fun K L x v => shift_m_0 (a := 0) (b := 0) _ _ (B := ⟪[] | n | []⟫) E K L x v) here u) _).
  exact (fk_unit tmty_laws (B := ⟪[] | n | [k]⟫) here u).
Qed.

Lemma wks_tm_here Kl Kr k u : wks_tm Kl Kl Kr Kr (whome 1 Kl Kl) (whome 0 Kr Kr) k u = u.
Proof. apply tsh_0. Qed.

Lemma wks_tm_var (Kl Kl' : vec 1) (Kr Kr' : vec 0) wl wr k (v : var k) :
  wks_tm Kl Kl' Kr Kr' wl wr k (tmvar v : tm @ zat Kl k Kr) = (tmvar v : tm @ zat Kl' k Kr').
Proof. reflexivity. Qed.

(** ** Related descents

    Under the same binders: [x] for terms at the type scope [n], [x'] at
    [n'], [y] for the shift of types in the result, [y'] for the shift of
    types in the term. *)
Section Rel.

Context (n n' k l : nat).

Inductive rel : forall nK nK' kK L,
    descent 1 0 ⟪[n] | k | []⟫ l ⟪[nK] | kK | []⟫ L -> descent 1 0 ⟪[n'] | k | []⟫ l ⟪[nK'] | kK | []⟫ L ->
    descent 0 1 ⟪[] | n | [l]⟫ n' ⟪[] | nK | [L]⟫ nK' -> descent 0 1 ⟪[] | n | [k]⟫ n' ⟪[] | nK | [kK]⟫ nK' -> Prop :=
| rel_here : rel n n' k l here here here here
| rel_ty nK nK' kK L x x' y y' : rel nK nK' kK L x x' y y' ->
    rel (S nK) (S nK') kK L (under 0 x) (under 0 x') (under 0 y) (under 0 y')
| rel_tm nK nK' kK L x x' y y' : rel nK nK' kK L x x' y y' ->
    rel nK nK' (S kK) (S L) (under 1 x) (under 1 x') (under 1 y) (under 1 y').

End Rel.

Section Facts.

Context {n n' k l : nat}.

Lemma rel_main {nK nK' kK L x x' y y'} : rel n n' k l nK nK' kK L x x' y y' -> main x' = main x.
Proof. induction 1; cbn; [reflexivity|exact IHrel|rewrite IHrel; reflexivity]. Qed.

Lemma rel_restrict {nK nK' kK L x x' y y'} : rel n n' k l nK nK' kK L x x' y y' ->
  @eq (descent 0 0 ⟪[] | n | []⟫ n' ⟪[] | nK | []⟫ nK') (restrict_map tid (tskip tid) y) (restrict_map tid (tskip tid) y').
Proof. unfold restrict_map; induction 1; cbn [pmap under]; [reflexivity|rewrite IHrel; reflexivity|rewrite IHrel; reflexivity]. Qed.

End Facts.

(** Two shifts of types are one. *)
Lemma tsh_tsh {n1 n2 n3 k} d1 d2 (E1 : n3 = d1 + n2) (E2 : n2 = d2 + n1) (E3 : n3 = (d1 + d2) + n1) (u : tm n1 k) :
  tsh d1 E1 (tsh d2 E2 u) = tsh (d1 + d2) E3 u.
Proof.
  unfold tsh.
  refine (eq_trans (eq_sym (fk_assoc tmty_laws (B := ⟪[] | n1 | [k]⟫) (M := n3) n2 _ _ here u)) _).
  apply (fk_ext tmty_laws); intros K L z v; unfold comp_m.
  unfold shift_m; cbn [kl_ty]; f_equal; apply var_eq; cbn [var_raw].
  match goal with |- shc d1 ?a (shc d2 ?b ?w) = shc _ ?c ?w =>
    replace a with c by exact (eq_sym (depth_fright n2 z)); replace b with c by exact (eq_sym (depth_fleft n2 z)) end.
  apply shc_shc.
Qed.

(** Along [x], a payload's types are shifted by the type binders crossed. *)
Lemma rel_wk {n n' k l nK nK' kK L x x' y y'} (H : rel n n' k l nK nK' kK L x x' y y') :
  (forall k' (u : tm n k'), wk_with wks_tm x k' u = tsh (ext_depth (main y)) (ext_depth_K (main y)) u)
  /\ (forall k' (u : tm n' k'), wk_with wks_tm x' k' u = tsh (ext_depth (main y)) (ext_depth_L (main y)) u).
Proof.
  induction H as [|nK nK' kK L x x' y y' H [IH IH']|nK nK' kK L x x' y y' H [IH IH']].
  - split; intros; symmetry; apply tsh_0.
  - split; intros k' u; cbn [wk_with]; unfold wks_tm at 1;
      [refine (eq_trans (f_equal (tsh _ _) (IH k' u)) _)|refine (eq_trans (f_equal (tsh _ _) (IH' k' u)) _)];
      apply (tsh_tsh 1).
  - split; intros k' u; cbn [wk_with]; unfold wks_tm at 1;
      [refine (eq_trans (f_equal (tsh _ _) (IH k' u)) _)|refine (eq_trans (f_equal (tsh _ _) (IH' k' u)) _)];
      apply tsh_0.
Qed.

Lemma main_restrict {a b aT bT} (tl : thin a aT) (tr : thin b bT) {B M K L} (y : descent aT bT B M K L) :
  main (restrict_map tl tr y) = main y.
Proof. unfold restrict_map; induction y; cbn [pmap main]; [reflexivity|rewrite IHy; reflexivity]. Qed.

Lemma fk_rebase_tmty {B : scopes 0 1} {M} (f : morph_in (aT := 0) (bT := 1) ty_in_tm B M ty) {K1 L1} (x1 : descent 0 1 B M K1 L1) {K L} (x : descent 0 1 K1 L1 K L) t :
  kl_tmty (rebase_m 0 0 (restrict ty_in_tm x1) f) x t = kl_tmty f (fapp x1 x) t.
Proof. exact (sall_elim _ (f_rebase _ _ _ _ _ _ _ _ tmty_laws B M f K1 L1 x1) K t L x). Qed.

(** Along [y], a shift by [d] of the types of a term shifted by [y]'s
    type binders [c]: the other order. *)
Lemma tsh_y {n n' l nK nK' L} d (E : n' = d + n) (y : descent 0 1 ⟪[] | n | [l]⟫ n' ⟪[] | nK | [L]⟫ nK') (u : tm n L) :
  kl_tmty (B := ⟪[] | n | [l]⟫) (M := n') (shift_m ty tytv (B := ⟪[] | n | []⟫) d E) y (tsh (ext_depth (main y)) (ext_depth_K (main y)) u)
  = tsh (ext_depth (main y)) (ext_depth_L (main y)) (tsh d E u).
Proof.
  set (c := ext_depth (main y)).
  refine (eq_trans (eq_sym (fk_rebase_tmty _ y here _)) _).
  unfold tsh; refine (eq_trans (eq_sym (fk_assoc tmty_laws (B := ⟪[] | n | [L]⟫) (M := nK') nK _ _ here u)) _).
  refine (eq_trans _ (fk_assoc tmty_laws (B := ⟪[] | n | [L]⟫) (M := nK') n' _ _ here u)).
  apply (fk_ext tmty_laws); intros K2 L2 z v; unfold comp_m, rebase_m.
  unfold shift_m; cbn [kl_ty]; f_equal; apply var_eq; cbn [var_raw].
  match goal with |- shc d ?a (shc c ?b ?w) = shc c ?a' (shc d ?b' ?w) =>
    replace a with (c + ext_depth (main z))
      by (symmetry; refine (eq_trans (depth_fapp _ _) _);
          refine (eq_trans (f_equal2 Nat.add (depth_fright nK z) (f_equal (@ext_depth _ _ _ _) (main_restrict tid (tskip tid) y))) _);
          apply Nat.add_comm);
    replace b with (ext_depth (main z)) by exact (eq_sym (depth_fleft nK z));
    replace a' with (ext_depth (main z)) by exact (eq_sym (depth_fright n' z));
    replace b' with (ext_depth (main z)) by exact (eq_sym (depth_fleft n' z)) end.
  apply shc_comm.
Qed.

Lemma rel_restrict' {n n' k l nK nK' kK L x x' y y'} (H : rel n n' k l nK nK' kK L x x' y y') :
  @eq (descent 0 0 ⟪[] | n | []⟫ n' ⟪[] | nK | []⟫ nK') y‹+ -› y'‹+ -›.
Proof. exact (rel_restrict H). Qed.

(** ** A shift of types is a syntax map for term substitution *)
Section W3.

Context (n n' k l d : nat) (E : n' = d + n) (h : forall k2 l2, ext k l k2 l2 -> var k2 -> tm n l2).
Local Notation f := (shift_m ty tytv (B := ⟪[] | n | []⟫) (M := n') d E).

Lemma w3_gen : forall nK kK (T : tm nK kK) nK' L x x' y y', rel n n' k l nK nK' kK L x x' y y' ->
  kl_tmty (B := ⟪[] | n | [l]⟫) (M := n') f y
    (kl_tm (B := ⟪[n] | k | []⟫) (M := l) (wkm_with (na := 1) (nb := 0) (F := tm) wks_tm (B := ⟪[n] | k | []⟫) h) x T)
  = kl_tm (B := ⟪[n'] | k | []⟫) (M := l) (wkm_with (na := 1) (nb := 0) (F := tm) wks_tm (B := ⟪[n'] | k | []⟫) (fun k2 l2 e v => tsh d E (h k2 l2 e v))) x'
      (kl_tmty (B := ⟪[] | n | [k]⟫) (M := n') f y' T).
Proof.
  intros nK kK T; induction T as [nK kK v|nK kK A u IH|nK kK t IHt u IHu|nK kK u IH|nK kK t IH A];
    intros nK' L x x' y y' H; cbn [kl_tm kl_tmty].
  - unfold wkm_with.
    match goal with |- _ = wk_with _ _ _ (tsh d E (h ?a ?b ?e ?w)) =>
      replace e with (main x) by exact (eq_sym (rel_main H)) end.
    destruct (rel_wk H) as [W W'].
    refine (eq_trans (f_equal _ (W _ _)) _); refine (eq_trans _ (eq_sym (W' _ _))).
    apply tsh_y.
  - rewrite (rel_restrict' H); f_equal; apply IH; constructor; exact H.
  - f_equal; [apply IHt|apply IHu]; exact H.
  - f_equal; apply IH; constructor; exact H.
  - rewrite (rel_restrict' H); f_equal; apply IH; exact H.
Qed.

End W3.

Lemma wks_tm_kleisli (Kl Kl' : vec 1) (Kr Kr' : vec 0) wl wr k l (h : forall k2 l2, ext k l k2 l2 -> var k2 -> tm @ zat Kl l2 Kr) T :
  wks_tm Kl Kl' Kr Kr' wl wr l (kl_tm (B := zat Kl k Kr) (M := l) (wkm_with (na := 1) (nb := 0) wks_tm (B := zat Kl k Kr) h) here T)
  = kl_tm (B := zat Kl' k Kr') (M := l)
      (wkm_with (na := 1) (nb := 0) wks_tm (B := zat Kl' k Kr') (fun k2 l2 e v => wks_tm Kl Kl' Kr Kr' wl wr l2 (h k2 l2 e v))) here
      (wks_tm Kl Kl' Kr Kr' wl wr k T).
Proof.
  destruct Kl as [n []], Kl' as [n' []], Kr, Kr', wl as [e []], wr.
  exact (w3_gen n n' k l (ext_depth e) (ext_depth_K e) h n k T n' l here here here here (rel_here n n' k l)).
Qed.

Definition tm_weak : weakening 1 0 tm (fun K v => tmvar v) (@kl_tm) :=
  {| wks := wks_tm; wks_here := wks_tm_here; wks_var := wks_tm_var; wks_kleisli := wks_tm_kleisli |}.

(** Term substitution: its weakening is part of its class. *)
#[export] Instance tm_sy : SortSyntax 1 0 tm := {| svar K v := tmvar v; slaws := tm_laws; sweak := tm_weak |}.

(** ** Checks *)

(** The substitution law [names] uses, for terms at [G] type variables. *)
Definition tm_law (G : nat) := subst_law (na := 1) (nb := 0) (F := tm) ⟪[G] | 0 | []⟫.

Definition subst_tm {G N M} (ad : adj (fun K => tm G K) N M) (t : tm G N) : tm G M :=
  kl_tm (apply (na := 1) (nb := 0) (F := tm) ⟪[G] | 0 | []⟫ ad) here t.

From Stdlib Require Import String.
Open Scope string_scope.

(** A named variable under a type binder: the payload's free type
    variable is shifted past it, by computation. *)
Example named_under_tlam :
  subst_tm ⟦ "x" := (lam (tyvar bvar0) (tmvar bvar0) : tm 1 0) ⟧ (tlam (tmvar (fvar "x" 0)) : tm 1 0)
  = tlam (lam (tyvar (@mk_var 2 (mk_rvar None 1) stt)) (tmvar bvar0)).
Proof. reflexivity. Qed.
