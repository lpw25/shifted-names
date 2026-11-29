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
Import Syntax (ext, ext_here, ext_under, ext_depth, ext_app, ext_depth_K, ext_depth_L, ext_depth_app).
From Proto Require Import Focus MSubst Commute.

Section Left1.

(** The other sort's carrier [C] is the one of the family's other
    Kleisli function ([kx], found first). *)
Context {F : arity (radd 1 1)} {C : arity (radd 0 1)} {kx : FamKleisli 0 1 (cons true (cons false nil)) C F}
  {kc : SortKleisli 0 0 C} {sc : SortSyntax 0 0 C} {fx : FamSyntax 0 1 (cons true (cons false nil)) C F}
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

(** ** The commuting class: one per pair of sorts

    The pair's law ([Commute.v]): the first sort's substitution moves past
    the second's whenever it does so at each variable.  The weakening takes
    the case of a shift; [names] will take the case of a substitution. *)
Class Commute : Prop :=
  commute_ok : commute (register 2 0 1 (uncurry 2 F) (@fkleisli 0 1 sx C F kx) (@skleisli 1 0 F kp) tv).

Lemma depth_inp {N M K L} (e : ext N M K L) : ext_depth (ext_inp e) = ext_depth e.
Proof. induction e; cbn; [reflexivity|rewrite IHe; reflexivity]. Qed.

Lemma depth_out {N M K L} (e : ext N M K L) : ext_depth (ext_out e) = ext_depth e.
Proof. induction e; cbn; [reflexivity|rewrite IHe; reflexivity]. Qed.

Lemma tsh_d {n n' k} d d' (E : n' = d + n) (E' : n' = d' + n) (u : F n k) : d = d' -> tsh d E u = tsh d' E' u.
Proof. intros ->; reflexivity. Qed.

(** The views see the same binders of each sort. *)
Lemma main_vj {B : scopes2 0 0 0} {M K L} (X : descent2 B M K L) : main (vjR X) = main (vjL X).
Proof. unfold vjL, vjR; induction X; cbn [pmap main]; [reflexivity|rewrite IHX; reflexivity]. Qed.

Lemma main_vi {B : scopes2 0 0 0} {M K L} (X : descent2 B M K L) : main (viR X) = main (viL X).
Proof. unfold viL, viR; induction X; cbn [pmap main]; [reflexivity|rewrite IHX; reflexivity]. Qed.

(** Along [j]'s view, a payload's types are shifted by the first sort's
    binders crossed. *)
Lemma wk_vjL {B : scopes2 0 0 0} {M K L} (X : descent2 B M K L) k' (u : F (zx B) k') (E : zx K = ext_depth (main (viR X)) + zx B) :
  wk_with wks_tm (vjL X) k' u = tsh (ext_depth (main (viR X))) E u.
Proof.
  revert k' u E; induction X as [|K0 L0 K1 L1 X IH s]; intros k' u E; [symmetry; apply tsh_0|].
  cbn [wk_with vjL pmap]; unfold wks_tm at 1.
  refine (eq_trans (f_equal (tsh _ _) (IH k' u (ext_depth_K (main (viR X))))) _).
  assert (Dd : ext_depth (first (first (svj_in s))) + ext_depth (main (viR X)) = ext_depth (main (viR (psnoc X s)))).
  { unfold svj_in; cbn [first wrev_app main viR pmap]; rewrite depth_inp, ext_depth_app; reflexivity. }
  refine (eq_trans (tsh_tsh _ _ _ _ (eq_trans E (f_equal (fun q => q + zx B) (eq_sym Dd))) u) _).
  apply tsh_d; exact Dd.
Qed.

Lemma wk_vjR {B : scopes2 0 0 0} {M K L} (X : descent2 B M K L) k' (u : F (first M) k') (E : first L = ext_depth (main (viR X)) + first M) :
  wk_with wks_tm (vjR X) k' u = tsh (ext_depth (main (viR X))) E u.
Proof.
  revert k' u E; induction X as [|K0 L0 K1 L1 X IH s]; intros k' u E; [symmetry; apply tsh_0|].
  cbn [wk_with vjR pmap]; unfold wks_tm at 1.
  refine (eq_trans (f_equal (tsh _ _) (IH k' u (ext_depth_L (main (viR X))))) _).
  assert (Dd : ext_depth (first (first (svj_out s))) + ext_depth (main (viR X)) = ext_depth (main (viR (psnoc X s)))).
  { unfold svj_out; cbn [first wrev_app main viR pmap]; rewrite depth_out, ext_depth_app; reflexivity. }
  refine (eq_trans (tsh_tsh _ _ _ _ (eq_trans E (f_equal (fun q => q + first M) (eq_sym Dd))) u) _).
  apply tsh_d; exact Dd.
Qed.

(** The case of a shift, at each variable: the payload's shifts commute. *)
Lemma commute_var {n k : nat} {M K L} d (E : first M = d + n)
    (h : forall k2 l2, ext k (second M) k2 l2 -> var k2 -> F n l2)
    (X : descent2 (pair tt (pair n (pair tt (pair k tt))) : scopes2 0 0 0) M K L) v :
  fkleisli ⟪[] | n | [second M]⟫ (first M) (shift_m C ctv (B := ⟪[] | n | []⟫) d E) (viR X)
    (wkm_with (na := 1) (nb := 0) (F := F) wks_tm (B := ⟪[n] | k | []⟫) h (zj K) (second L) (vjL X) v)
  = wkm_with (na := 1) (nb := 0) (F := F) wks_tm (B := ⟪[first M] | k | []⟫) (fun k2 l2 e v => tsh d E (h k2 l2 e v))
      (zj (setx K (first L))) (second L) (vjR X) v.
Proof.
  destruct K as [[] [nK [[] [kK []]]]].
  cbv beta delta [wkm_with].
  match goal with |- _ = wk_with _ _ _ (tsh d E (h ?a ?b ?e ?w)) =>
    replace e with (main (vjL X)) by exact (eq_sym (main_vj X)) end.
  refine (eq_trans (f_equal _ (wk_vjL X _ _ (ext_depth_K (main (viR X))))) _).
  refine (eq_trans _ (eq_sym (wk_vjR X _ _ (ext_depth_L (main (viR X)))))).
  exact (tsh_y d E (viR X) _).
Qed.

Context {cm : Commute}.

Lemma wks_tm_var (Kl Kl' : vec 1) (Kr Kr' : vec 0) (wl : wit 1 Kl Kl Kl' Kl') (wr : wit 0 Kr Kr Kr' Kr') k (v : var k) :
  wks_tm Kl Kl' Kr Kr' wl wr k (tv (zat Kl k Kr) v) = tv (zat Kl' k Kr') v.
Proof.
  destruct Kl as [n []], Kl' as [n' []], Kr, Kr', wl as [e []].
  exact (@c_var _ _ _ _ _ commute_ok (pair tt (pair n (pair tt (pair k tt)))) n' _ k _ _ pnil v).
Qed.

Lemma wks_tm_kleisli (Kl Kl' : vec 1) (Kr Kr' : vec 0) wl wr k l (h : forall k2 l2, ext k l k2 l2 -> var k2 -> F @ zat Kl l2 Kr) T :
  wks_tm Kl Kl' Kr Kr' wl wr l (skleisli (zat Kl k Kr) l (wkm_with (na := 1) (nb := 0) wks_tm (B := zat Kl k Kr) h) here T)
  = skleisli (zat Kl' k Kr') l
      (wkm_with (na := 1) (nb := 0) wks_tm (B := zat Kl' k Kr') (fun k2 l2 e v => wks_tm Kl Kl' Kr Kr' wl wr l2 (h k2 l2 e v))) here
      (wks_tm Kl Kl' Kr Kr' wl wr k T).
Proof.
  destruct Kl as [n []], Kl' as [n' []], Kr, Kr', wl as [e []], wr.
  exact (@c_move _ _ _ _ _ commute_ok (pair tt (pair n (pair tt (pair k tt)))) (pair n' l) _ _ _
           (fun K L X v => @commute_var n k (pair n' l) K L (ext_depth e) (ext_depth_K e) h X v) _ _ pnil T).
Qed.

Definition weak_left1 : weakening 1 0 F tv kp :=
  {| wks := wks_tm; wks_here := wks_tm_here; wks_var := wks_tm_var; wks_kleisli := wks_tm_kleisli |}.

End Left1.

(** A pair's commuting instance, by [Commute.v]'s tactic. *)
Ltac commute_instance := unfold Commute; commute_proof.
