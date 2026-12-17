(** * The form [names] leaves on the examples' equations

    The examples' showcase equations ([Lambda.v], [SystemF.v],
    [Regions.v], [CBPV.v]) are closed there by [reflexivity] after
    [names], which also accepts a form [names] should have rewritten.
    Here each is checked with [same_form]: [names] leaves both sides
    printed the same.  [cbn_lhs] in place of the examples' [cbn] where
    [cbn] would unfold the right side where [names] does not read it
    back. *)
From ShiftedNames.Core Require Import Label Var Adjustment Scoped Indexed Syntax Names GPMap
  Single SingleLaws SingleSubst SingleNamesLaws NamesTac.
From ShiftedNames.Examples Require Lambda SystemF Regions CBPV.
From ShiftedNames.Tests Require Import SameForm.

(** ** [Lambda.v] *)

Module L.
Import Lambda.

Example subst_tlam {N M} (a : sub N M) (b : tm (S N)) :
  subst a (tlam b) = tlam (subst (lift a) b).
Proof. cbn; names; same_form. Qed.

Example subst_two_binders {N M} (a : sub N M) (b c : tm (S (S N))) :
  subst a (tlam (tlam (tapp b c)))
  = tlam (tlam (tapp (subst (lift (lift a)) b) (subst (lift (lift a)) c))).
Proof. cbn; names; same_form. Qed.

Theorem open_close {N} x (t : tm N) : subst ⟦ · \ x ⟧ (subst ⟦ x \ · ⟧ t) = t.
Proof. names; same_form. Qed.

Theorem close_open {N} x (t : tm (S N)) : subst ⟦ x \ · ⟧ (subst ⟦ · \ x ⟧ t) = t.
Proof. names; same_form. Qed.

Theorem open_subst_lift {N M} x (a : sub N M) (t : tm (S N)) :
  subst ⟦ · \ x ⟧ (subst (lift a) t) = subst ⟦ · | Γ \ x | Γ[a] ⟧ t.
Proof. names; same_form. Qed.

Theorem inst_subst_lift {N M} (u : tm M) (a : sub N M) (t : tm (S N)) :
  subst ⟦ · := u ⟧ (subst (lift a) t) = subst ⟦ · := u | a ⟧ t.
Proof. names; same_form. Qed.

Example names_terms {N} x (t : tm (S N)) (u : tm N) :
  subst ⟦ · \ x ⟧ (subst ⟦ x \ · ⟧ (tapp (tlam t) u)) = tapp (tlam t) u.
Proof. names; same_form. Qed.

Example subst_var {N} x : subst ⟦ · \ x ⟧ (tvar bvar0 : tm (S N)) = tvar x.
Proof. names; same_form. Qed.

Example subst_var_term x y (M : tm 0) : subst ⟦ x := (tvar (fvar y 0)) ⟧ M = subst ⟦ x as a; y as a \ y as a ⟧ M.
Proof. names; same_form. Qed.

Example subst_var_term_atom x y (M : tm 0) (s : sub 0 0) :
  subst (⟦ x := (tvar (fvar y 0)) ⟧ ⨾ s) M = subst s (subst (⟦ x as a; y as a \ y as a ⟧ : sub 0 0) M).
Proof. names; same_form. Qed.

Example var_through_atom x y (s : sub 0 0) :
  subst (⟦ x := (tvar (fvar y 0)) ⟧ ⨾ s) (tvar (fvar x 0) : tm 0) = subst s (tvar (fvar y 0)).
Proof. names; same_form. Qed.

Example nested_var_var x y z (M : tm 0) :
  subst ⟦ x := (subst ⟦ y := (tvar (fvar z 0)) ⟧ (tvar (fvar y 0))) ⟧ M = subst ⟦ x as a; z as a \ z as a ⟧ M.
Proof. names; same_form. Qed.

Example nested_var_term x y (u M : tm 0) (s : sub 0 0) :
  subst ⟦ x := (subst (⟦ y := u ⟧ ⨾ s) (tvar (fvar y 0))) ⟧ M = subst ⟦ x := (subst s u) ⟧ M.
Proof. names; same_form. Qed.

Example mat_atom x y (N L M : tm 0) (s : sub 0 0) :
  subst s (subst ⟦ y := L ⟧ (subst ⟦ x := N ⟧ M)) = subst ⟦ x := (subst (⟦ y := L ⟧ ⨾ s) N); y := (subst s L) | s ⟧ M.
Proof. names; same_form. Qed.

Example nested_var x y z (u M : tm 0) :
  subst ⟦ x := (subst ⟦ y := (tvar (fvar z 0)) ⟧ u) ⟧ M = subst ⟦ x := (subst (⟦ y as a; z as a \ z as a ⟧ : sub 0 0) u) ⟧ M.
Proof. names; same_form. Qed.

Example nested_open_close x y (u N M : tm 0) :
  subst ⟦ x := (subst (⟦ y := N ⟧ ⨾ ⟦ y \ · ⟧ ⨾ ⟦ · \ y ⟧) u) ⟧ M = subst ⟦ x := (subst ⟦ y := N ⟧ u) ⟧ M.
Proof. names; same_form. Qed.

Example nested_after x y (u N L M : tm 0) :
  subst (⟦ x := (subst ⟦ y := N ⟧ u) ⟧ ⨾ ⟦ y := L ⟧) M = subst ⟦ x := (subst (⟦ y := N ⟧ ⨾ ⟦ y := L ⟧) u); y := L ⟧ M.
Proof. names; same_form. Qed.

Theorem inst_subst {N M} (u : tm N) (a : sub N M) (t : tm (S N)) :
  subst a (subst ⟦ · := u ⟧ t) = subst ⟦ · := (subst a u) ⟧ (subst (lift a) t).
Proof. names; same_form. Qed.

Theorem inst_inst {N} (u : tm (S N)) (v : tm N) (t : tm (S (S N))) :
  subst ⟦ · := v ⟧ (subst ⟦ · := u ⟧ t) = subst ⟦ · := (subst ⟦ · := v ⟧ u) ⟧ (subst (lift ⟦ · := v ⟧) t).
Proof. names; same_form. Qed.

Theorem open_inst {N} x (u : tm N) (t : tm (S N)) :
  subst ⟦ x := u ⟧ (subst ⟦ · \ x ⟧ t) = subst ⟦ · := u ⟧ t.
Proof. names; same_form. Qed.

Theorem barendregt x y (L N M : tm 0) : label_lt x y ->
  subst ⟦ y := L ⟧ (subst ⟦ x := N ⟧ M) = subst ⟦ x := (subst ⟦ y := L ⟧ N) ⟧ (subst ⟦ y := (subst ⟦ \ x as _ ⟧ L) ⟧ M).
Proof. intros; names; same_form. Qed.

Example trm_names (t u : trm) x :
  subst ⟦ x := u ⟧ (tapp t (tvar (fvar x 0)) : trm) = tapp (subst ⟦ x := u ⟧ t) u.
Proof. cbn; names; same_form. Qed.

End L.

(** ** [SystemF.v] *)

Module F.
Import SystemF.

Example tsub_tlam {N M K} (a : tsub N M) (b : tm (S N) K) :
  tsubst a (tlam b) = tlam (tsubst (lift a) b).
Proof. cbn_lhs; names; same_form. Qed.

Example tsub_lam {N M K} (a : tsub N M) (A : ty N) (b : tm N (S K)) :
  tsubst a (lam A b) = lam (subst a A) (tsubst a b).
Proof. cbn; names; same_form. Qed.

Example tsub_id {N K} (t : tm N K) : tsubst ⟦⟧ t = t.
Proof. names; same_form. Qed.

Example tsub_fuse {N M P K} (a : tsub M P) (b : tsub N M) (t : tm N K) :
  tsubst a (tsubst b t) = tsubst (b ⨾ a) t.
Proof. names; same_form. Qed.

Theorem topen_close {N K} x (t : tm N K) : tsubst ⟦ · \ x ⟧ (tsubst ⟦ x \ · ⟧ t) = t.
Proof. names; same_form. Qed.

Theorem tinst_subst_lift {N M K} (A : ty M) (a : tsub N M) (t : tm (S N) K) :
  tsubst ⟦ · := A ⟧ (tsubst (lift a) t) = tsubst ⟦ · := A | a ⟧ t.
Proof. names; same_form. Qed.

Example tbeta {N K} (b : tm (S N) K) (A : ty N) x :
  tsubst ⟦ · \ x ⟧ (tsubst ⟦ x \ · ⟧ (tapp (tlam b) A)) = tapp (tlam b) A.
Proof. names; same_form. Qed.

Example tsub_tapp {N M K} (a : tsub N M) (t : tm N K) (A : ty N) :
  tsubst a (tapp t A) = tapp (tsubst a t) (subst a A).
Proof. cbn; names; same_form. Qed.

Example tsub_tmvar {N M K} (a : tsub N M) (v : var K) :
  tsubst a (tmvar v) = tmvar v.
Proof. names; same_form. Qed.

Example tsub_lam_tmvar {N M K} (a : tsub N M) (A : ty N) :
  tsubst a (lam A (tapp (tmvar (K := S K) bvar0) A)) = lam (subst a A) (tapp (tmvar bvar0) (subst a A)).
Proof. cbn; names; same_form. Qed.

Example tsub_mat x y (A B : ty 0) (s : tsub 0 0) (t : tm 0 0) :
  tsubst s (tsubst ⟦ y := B ⟧ (tsubst ⟦ x := A ⟧ t)) = tsubst ⟦ x := (subst (⟦ y := B ⟧ ⨾ s) A); y := (subst s B) | s ⟧ t.
Proof. names; same_form. Qed.

Example sub_lam {N K K'} (a : sub N K K') (A : ty N) (b : tm N (S K)) :
  subst a (lam A b) = lam A (subst (lift a) b).
Proof. cbn; names; same_form. Qed.

Example sub_fuse {N K K' K''} (a : sub N K' K'') (b : sub N K K') (t : tm N K) :
  subst a (subst b t) = subst (b ⨾ a) t.
Proof. names; same_form. Qed.

Example sub_var {N K K'} x (u : tm N K') (a : sub N K K') :
  subst ⟦ x := u | a ⟧ (tmvar (fvar x 0)) = u.
Proof. cbn; names; same_form. Qed.

Example sub_tlam_compose {N K K' K''} (a1 : sub N K K') (a2 : sub N K' K'') (b : tm (S N) K) :
  subst a2 (subst a1 (tlam b)) = subst (a1 ⨾ a2) (tlam b).
Proof. cbn; names; same_form. Qed.

Example sub_tlam_lam {N K K'} (a : sub N K K') (A : ty (S N)) (b : tm (S N) (S K)) :
  subst ⟦⟧ (subst a (tlam (lam A b))) = subst a (tlam (lam A b)).
Proof. cbn; names; same_form. Qed.

Example tsub_tlam_lam {N M K} (a : tsub N M) (A : ty (S N)) (b : tm (S N) (S K)) :
  tsubst a (tlam (lam A b)) = tlam (lam (subst (lift a) A) (tsubst (lift a) b)).
Proof. cbn; names; same_form. Qed.

Example tsub_tapp_tyall {N M K} (a : tsub N M) (t : tm N K) (B : ty (S (S N))) :
  tsubst a (tapp t (tyall (tyall B))) = tapp (tsubst a t) (tyall (tyall (subst (lift (lift a)) B))).
Proof. cbn; names; same_form. Qed.

Example tsub_lam_tapp {N M K} (a : tsub N M) (A B : ty N) (b : tm N (S K)) :
  tsubst a (lam A (tapp b B)) = lam (subst a A) (tapp (tsubst a b) (subst a B)).
Proof. cbn; names; same_form. Qed.

Example sub_tlam_inst x (u : tm 0 0) (b : tm 1 0) :
  subst ⟦ x := u ⟧ (tlam b) = tlam (subst ⟦ x := (tsubst ⟦ \ · as _ ⟧ u) ⟧ b).
Proof. cbn; names; same_form. Qed.

Example sub_tlam {N K K'} (a : sub N K K') (b : tm (S N) K) :
  subst a (tlam b) = tlam (subst (pmap_tsubst ⟦ \ · as _ ⟧ a) b).
Proof. cbn_lhs; names; same_form. Qed.

Example comm_sub {N M K K'} (b : tsub N M) (a : sub N K K') (t : tm N K) :
  tsubst b (subst a t) = subst (pmap_tsubst b a) (tsubst b t).
Proof. names; same_form. Qed.

Example comm_sub_lam {N M K K'} (b : tsub N M) (a : sub N K K') (A : ty N) (t : tm N (S K)) :
  tsubst b (subst a (lam A t)) = lam (subst b A) (subst (lift (pmap_tsubst b a)) (tsubst b t)).
Proof. cbn_lhs; names; same_form. Qed.

End F.

(** ** [Regions.v] *)

Module R.
Import Regions.

Example rsub_tyrall {R R' N} (r : rsub R R') (A : ty (S R) N) :
  rsubst_ty r (tyrall A) = tyrall (rsubst_ty (lift r) A).
Proof. cbn; names; same_form. Qed.

Example tsub_tyrall {R N M} (a : tsub R N M) (A : ty (S R) N) :
  subst a (tyrall A) = tyrall (subst (pmap_rsubst_ty ⟦ \ · as _ ⟧ a) A).
Proof. cbn_lhs; names; same_form. Qed.

Example tsub_rlam {R N M K} (a : tsub R N M) (b : tm (S R) N K) :
  tsubst a (rlam b) = rlam (tsubst (pmap_rsubst_ty ⟦ \ · as _ ⟧ a) b).
Proof. cbn_lhs; names; same_form. Qed.

Example sub_rlam {R N K K'} (a : sub R N K K') (b : tm (S R) N K) :
  subst a (rlam b) = rlam (subst (pmap_rsubst_tm ⟦ \ · as _ ⟧ a) b).
Proof. cbn_lhs; names; same_form. Qed.

Example sub_tlam {R N K K'} (a : sub R N K K') (b : tm R (S N) K) :
  subst a (tlam b) = tlam (subst (pmap_tsubst ⟦ \ · as _ ⟧ a) b).
Proof. cbn_lhs; names; same_form. Qed.

Example sub_rlam_tlam {R N K K'} (a : sub R N K K') (b : tm (S R) (S N) K) :
  subst a (rlam (tlam b)) = rlam (tlam (subst (pmap_tsubst ⟦ \ · as _ ⟧ (pmap_rsubst_tm ⟦ \ · as _ ⟧ a)) b)).
Proof. cbn_lhs; names; same_form. Qed.

Example sub_rlam_compose {R N K K' K''} (a1 : sub R N K K') (a2 : sub R N K' K'') (b : tm (S R) (S N) K) :
  subst a2 (subst a1 (rlam (tlam b))) = subst (a1 ⨾ a2) (rlam (tlam b)).
Proof. cbn; names; same_form. Qed.

Example sub_fuse {R N K K' K''} (a1 : sub R N K K') (a2 : sub R N K' K'') (t : tm R N K) :
  subst a2 (subst a1 t) = subst (a1 ⨾ a2) t.
Proof. names; same_form. Qed.

Example rsub_fuse {R R' R'' N K} (r1 : rsub R R') (r2 : rsub R' R'') (t : tm R N K) :
  rsubst_tm r2 (rsubst_tm r1 t) = rsubst_tm (r1 ⨾ r2) t.
Proof. names; same_form. Qed.

End R.

(** ** [CBPV.v] *)

Module C.
Import CBPV.

Example sub_clam {N M} (a : vsub N M) (c : comp (S N)) :
  subst_on a (clam c) = clam (subst_on (lift a) c).
Proof. cbn; names; same_form. Qed.

Example sub_cbind {N M} (a : vsub N M) (c : comp N) (k : comp (S N)) :
  subst_on a (cbind c k) = cbind (subst_on a c) (subst_on (lift a) k).
Proof. cbn; names; same_form. Qed.

Example sub_csplit {N M} (a : vsub N M) (v : val N) (c : comp (S (S N))) :
  subst_on a (csplit v c) = csplit (subst a v) (subst_on (lift (lift a)) c).
Proof. cbn; names; same_form. Qed.

Example sub_vthunk {N M} (a : vsub N M) (c : comp N) :
  subst a (vthunk c) = vthunk (subst_on a c).
Proof. cbn; names; same_form. Qed.

Example sub_vthunk_clam {N M} (a : vsub N M) (c : comp (S N)) :
  subst a (vthunk (clam c)) = vthunk (clam (subst_on (lift a) c)).
Proof. cbn; names; same_form. Qed.

Example sub_vthunk_cret {N M} (a : vsub N M) (w : val (S N)) :
  subst a (vthunk (clam (cret (vthunk (cret w))))) = vthunk (clam (cret (vthunk (cret (subst (lift a) w))))).
Proof. cbn; names; same_form. Qed.

Example csub_fuse {N M P} (a : vsub M P) (b : vsub N M) (c : comp N) :
  subst_on a (subst_on b c) = subst_on (b ⨾ a) c.
Proof. names; same_form. Qed.

Theorem copen_close {N} x (c : comp N) : subst_on ⟦ · \ x ⟧ (subst_on ⟦ x \ · ⟧ c) = c.
Proof. names; same_form. Qed.

Theorem cinst_subst_lift {N M} (v : val M) (a : vsub N M) (c : comp (S N)) :
  subst_on ⟦ · := v ⟧ (subst_on (lift a) c) = subst_on ⟦ · := v | a ⟧ c.
Proof. names; same_form. Qed.

Example csub_mat x y (v w : val 0) (s : vsub 0 0) (c : comp 0) :
  subst_on s (subst_on ⟦ y := w ⟧ (subst_on ⟦ x := v ⟧ c)) = subst_on ⟦ x := (subst (⟦ y := w ⟧ ⨾ s) v); y := (subst s w) | s ⟧ c.
Proof. names; same_form. Qed.

Example sub_cret_var x (v : val 0) :
  subst_on ⟦ x := v ⟧ (cret (vvar (fvar x 0))) = cret v.
Proof. cbn; names; same_form. Qed.

End C.
