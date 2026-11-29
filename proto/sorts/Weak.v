(** * Prototype: a substitution's weakening, from the other sort's

    A family [F] over two sorts, substituted in the second (terms, say),
    with the first (types) to its left, kept by the family's other
    Kleisli function ([kx], over the carrier [C] of the first sort; the
    mask keeps it alone).  Payloads under the first sort's binders are
    shifted by [kx] ([wks_tm]); the weakening's facts come from [kx]'s
    laws and the commuting law, along related descents, that the user
    proves by [commute_proof] ([commuting]).  [weak_left1] is the result,
    the [sweak] of the substitution's class.
    Build with
      rocq compile -R theories ShiftedNames -Q proto/sorts Proto proto/sorts/Focus.v
      rocq compile -R theories ShiftedNames -Q proto/sorts Proto proto/sorts/MSubst.v
      rocq compile -R theories ShiftedNames -Q proto/sorts Proto proto/sorts/Weak.v *)

From Stdlib Require Import Arith Lia StrictProp.
From ShiftedNames.Core Require Import Strict Label Var Scoped Indexed.
From ShiftedNames.Core Require Syntax.
Import Syntax (ext, ext_here, ext_under, ext_depth, ext_app, ext_depth_K, ext_depth_L).
From Proto Require Import Focus MSubst.

Section Left1.

Context {F : arity (radd 1 1)} {C : arity (radd 0 1)} {kc : SortKleisli 0 0 C} {sc : SortSyntax 0 0 C}
  {kx : FamKleisli 0 1 (cons true (cons false nil)) C F} {fx : FamSyntax 0 1 (cons true (cons false nil)) C F}
  {kp : SortKleisli 1 0 F} (tv : forall K, var (focus K) -> F @ K).

Local Notation sx := (cons true (cons false nil)).
Local Notation ctv := (@svar 0 0 C kc sc).
Local Notation LC := (@slaws 0 0 C kc sc).

(** Shifting the types of a term by [d] at the root. *)
Definition tsh {n n' k} (d : nat) (E : n' = d + n) (u : F n k) : F n' k :=
  fkleisli (⟪[] | n | [k]⟫) n' (shift_m C ctv (B := ⟪[] | n | []⟫) d E) here u.

Definition wks_tm : forall Kl Kl' Kr Kr', wit 1 Kl Kl Kl' Kl' -> wit 0 Kr Kr Kr' Kr' ->
    forall k, F @ zat Kl k Kr -> F @ zat Kl' k Kr' :=
  fun Kl Kl' Kr Kr' wl wr k u => tsh (ext_depth (first wl)) (ext_depth_K (first wl)) u.

Lemma tsh_0 {n k} (E : n = 0 + n) (u : F n k) : tsh 0 E u = u.
Proof.
  unfold tsh.
  refine (eq_trans (fk_ext fx (B := ⟪[] | n | [k]⟫) (M := n) _ (unit_m 0 0 C ctv (B := ⟪[] | n | []⟫))
                      (fun K L x v => shift_m_0 (a := 0) (b := 0) _ _ (B := ⟪[] | n | []⟫) E K L x v) here u) _).
  exact (fk_unit fx (B := ⟪[] | n | [k]⟫) here u).
Qed.

Lemma wks_tm_here Kl Kr k u : wks_tm Kl Kl Kr Kr (whome 1 Kl Kl) (whome 0 Kr Kr) k u = u.
Proof. apply tsh_0. Qed.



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
Lemma tsh_tsh {n1 n2 n3 k} d1 d2 (E1 : n3 = d1 + n2) (E2 : n2 = d2 + n1) (E3 : n3 = (d1 + d2) + n1) (u : F n1 k) :
  tsh d1 E1 (tsh d2 E2 u) = tsh (d1 + d2) E3 u.
Proof.
  unfold tsh.
  refine (eq_trans (eq_sym (fk_assoc fx (B := ⟪[] | n1 | [k]⟫) (M := n3) n2 _ _ here u)) _).
  apply (fk_ext fx); intros K L z v; unfold comp_m.
  unfold shift_m; rewrite !(s_var _ _ _ _ _ LC); cbv beta; f_equal; apply var_eq; cbn [var_raw].
  match goal with |- shc d1 ?a (shc d2 ?b ?w) = shc _ ?c ?w =>
    replace a with c by exact (eq_sym (depth_fright n2 z)); replace b with c by exact (eq_sym (depth_fleft n2 z)) end.
  apply shc_shc.
Qed.

(** Along [x], a payload's types are shifted by the type binders crossed. *)
Lemma rel_wk {n n' k l nK nK' kK L x x' y y'} (H : rel n n' k l nK nK' kK L x x' y y') :
  (forall k' (u : F n k'), wk_with wks_tm x k' u = tsh (ext_depth (main y)) (ext_depth_K (main y)) u)
  /\ (forall k' (u : F n' k'), wk_with wks_tm x' k' u = tsh (ext_depth (main y)) (ext_depth_L (main y)) u).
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

Lemma fk_rebase_tmty {B : scopes 0 1} {M} (f : morph_in (aT := 0) (bT := 1) sx B M C) {K1 L1} (x1 : descent 0 1 B M K1 L1) {K L} (x : descent 0 1 K1 L1 K L) t :
  fkleisli _ _ (rebase_m 0 0 (restrict sx x1) f) x t = fkleisli _ _ f (fapp x1 x) t.
Proof. exact (sall_elim _ (f_rebase _ _ _ _ _ _ _ _ fx B M f K1 L1 x1) K t L x). Qed.

(** Along [y], a shift by [d] of the types of a term shifted by [y]'s
    type binders [c]: the other order. *)
Lemma tsh_y {n n' l nK nK' L} d (E : n' = d + n) (y : descent 0 1 ⟪[] | n | [l]⟫ n' ⟪[] | nK | [L]⟫ nK') (u : F n L) :
  fkleisli (⟪[] | n | [l]⟫) n' (shift_m C ctv (B := ⟪[] | n | []⟫) d E) y (tsh (ext_depth (main y)) (ext_depth_K (main y)) u)
  = tsh (ext_depth (main y)) (ext_depth_L (main y)) (tsh d E u).
Proof.
  set (c := ext_depth (main y)).
  refine (eq_trans (eq_sym (fk_rebase_tmty _ y here _)) _).
  unfold tsh; refine (eq_trans (eq_sym (fk_assoc fx (B := ⟪[] | n | [L]⟫) (M := nK') nK _ _ here u)) _).
  refine (eq_trans _ (fk_assoc fx (B := ⟪[] | n | [L]⟫) (M := nK') n' _ _ here u)).
  apply (fk_ext fx); intros K2 L2 z v; unfold comp_m, rebase_m.
  unfold shift_m; rewrite !(s_var _ _ _ _ _ LC); cbv beta; f_equal; apply var_eq; cbn [var_raw].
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



(** ** The commuting class: one per pair of sorts

    The other sort's substitution [g] (along [y] in the result, [y'] in
    the term) moves past this sort's ([f] along [x], [f'] along [x'])
    whenever it does so at each variable; and [g] keeps this sort's
    variables.  Proved once for the pair by [commute_proof]; the
    weakening takes the case of a shift ([weak_left1]), and [names] the
    case of a substitution. *)
Class Commute : Prop := {
  c_var : forall n n' k (g : morph 0 0 C ⟪[] | n | []⟫ n') nK nK' kK
      (y : descent 0 1 ⟪[] | n | [k]⟫ n' ⟪[] | nK | [kK]⟫ nK') (v : var kK),
    fkleisli (⟪[] | n | [k]⟫) n' g y (tv ⟪[nK] | kK | []⟫ v) = tv ⟪[nK'] | kK | []⟫ v;
  c_move : forall n n' k l (g : morph 0 0 C ⟪[] | n | []⟫ n') (f : morph 1 0 F ⟪[n] | k | []⟫ l) (f' : morph 1 0 F ⟪[n'] | k | []⟫ l),
    (forall nK nK' kK L x x' y y', rel n n' k l nK nK' kK L x x' y y' -> forall v,
       fkleisli (⟪[] | n | [l]⟫) n' g y (f _ _ x v) = f' _ _ x' v) ->
    forall nK kK (T : F nK kK) nK' L x x' y y', rel n n' k l nK nK' kK L x x' y y' ->
    fkleisli (⟪[] | n | [l]⟫) n' g y (skleisli (⟪[n] | k | []⟫) l f x T)
    = skleisli (⟪[n'] | k | []⟫) l f' x' (fkleisli (⟪[] | n | [k]⟫) n' g y' T) }.

Lemma commute_var {n n' k l} d (E : n' = d + n) (h : forall k2 l2, ext k l k2 l2 -> var k2 -> F n l2)
    {nK nK' kK L x x' y y'} (H : rel n n' k l nK nK' kK L x x' y y') v :
  fkleisli (⟪[] | n | [l]⟫) n' (shift_m C ctv (B := ⟪[] | n | []⟫) d E) y
    (wkm_with (na := 1) (nb := 0) (F := F) wks_tm (B := ⟪[n] | k | []⟫) h _ _ x v)
  = wkm_with (na := 1) (nb := 0) (F := F) wks_tm (B := ⟪[n'] | k | []⟫) (fun k2 l2 e v => tsh d E (h k2 l2 e v)) _ _ x' v.
Proof.
  unfold wkm_with.
  match goal with |- _ = wk_with _ _ _ (tsh d E (h ?a ?b ?e ?w)) =>
    replace e with (main x) by exact (eq_sym (rel_main H)) end.
  destruct (rel_wk H) as [W W'].
  refine (eq_trans (f_equal _ (W _ _)) _); refine (eq_trans _ (eq_sym (W' _ _))).
  apply tsh_y.
Qed.

Context {cm : Commute}.

Lemma wks_tm_var (Kl Kl' : vec 1) (Kr Kr' : vec 0) (wl : wit 1 Kl Kl Kl' Kl') (wr : wit 0 Kr Kr Kr' Kr') k (v : var k) :
  wks_tm Kl Kl' Kr Kr' wl wr k (tv (zat Kl k Kr) v) = tv (zat Kl' k Kr') v.
Proof. destruct Kl as [n []], Kl' as [n' []], Kr, Kr'; exact (c_var _ _ _ _ _ _ _ here v). Qed.

Lemma wks_tm_kleisli (Kl Kl' : vec 1) (Kr Kr' : vec 0) wl wr k l (h : forall k2 l2, ext k l k2 l2 -> var k2 -> F @ zat Kl l2 Kr) T :
  wks_tm Kl Kl' Kr Kr' wl wr l (skleisli (zat Kl k Kr) l (wkm_with (na := 1) (nb := 0) wks_tm (B := zat Kl k Kr) h) here T)
  = skleisli (zat Kl' k Kr') l
      (wkm_with (na := 1) (nb := 0) wks_tm (B := zat Kl' k Kr') (fun k2 l2 e v => wks_tm Kl Kl' Kr Kr' wl wr l2 (h k2 l2 e v))) here
      (wks_tm Kl Kl' Kr Kr' wl wr k T).
Proof.
  destruct Kl as [n []], Kl' as [n' []], Kr, Kr', wl as [e []], wr.
  exact (c_move n n' k l _ _ _ (fun _ _ _ _ _ _ _ _ H v => commute_var (ext_depth e) (ext_depth_K e) h H v)
           n k T n' l here here here here (rel_here n n' k l)).
Qed.


Definition weak_left1 : weakening 1 0 F tv kp :=
  {| wks := wks_tm; wks_here := wks_tm_here; wks_var := wks_tm_var; wks_kleisli := wks_tm_kleisli |}.

End Left1.

(** The commuting law, by induction on the term: at a variable,
    [commute_var]; under a binder, the induction hypothesis along the
    related descents one binder down; at the other sort's carrier, the
    restricted descents are the same. *)
Ltac commute_close H :=
  first [ reflexivity
        | solve [match goal with IH : _ |- _ => apply IH; first [exact H | constructor; exact H] end] ].

Ltac commute_proof :=
  split;
  [ intros; reflexivity
  | let Hf := fresh "Hf" in let H := fresh "H" in
    intros ? ? ? ? ? ? ? Hf ? ? T; induction T; intros ? ? ? ? ? ? H;
    cbn -[under here restrict svar];
    first [ exact (Hf _ _ _ _ _ _ _ _ H _)
          | rewrite ?(rel_restrict' H); f_equal; commute_close H ] ].
