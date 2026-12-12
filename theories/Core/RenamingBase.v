(** * Renamings: the definitions [names] uses

    [renaming N M] is [adj noterm N M], the adjustments over the family
    with no terms ([noterm]); [rn_var r v] is where [r] sends [v];
    [to_adj r] makes [r] an adjustment of any family (its [pmap] by the
    empty elimination [noterm_elim]); [rename r t] is [subst (to_adj r) t].
    [Renaming] re-exports this file and has the rest: the forms of
    renamings, renamings between contexts and kits.

    They come before [Names] and [SingleNames], which use them directly:
    [names] shows a renaming mapped by any [h] as [to_adj r]
    ([pmap_noterm]), reads [tv M (rn_var r v)] as [rename r (tv N v)]
    ([tv_rn_var]), and shows a substitution by a renaming on a variable as
    the variable it gives ([subst_ren_tv], [subst_compose_tv]). *)
From Stdlib Require Import List StrictProp.
From ShiftedNames.Core Require Import Label Var Adjustment Laws Scoped Indexed GPMap NamesLaws Context.

(** The family with no terms. *)
Definition noterm (K : nat) : Set := Empty_set.

Abbreviation renaming N M := (adj noterm N M).

(** ** Where a variable goes *)

Definition rn_var {N M} (r : renaming N M) (v : var N) : var M :=
  match apply_var r v with Rename w => w | Bind u _ => match u with end end.

Lemma apply_var_rn {N M} (r : renaming N M) (v : var N) : apply_var r v = Rename (rn_var r v).
Proof. unfold rn_var; destruct (apply_var r v) as [w|K u ρ]; [reflexivity|destruct u]. Qed.

Lemma apply_rn_var {N M} (r : renaming N M) (v : var N) : apply r v = inl (var_raw (rn_var r v)).
Proof. rewrite <- to_target_apply_var, apply_var_rn; reflexivity. Qed.

(** ** As adjustments of any family *)

Definition noterm_elim {T : nat -> Type} (K : nat) (u : noterm K) : T K := match u with end.

Abbreviation to_adj r := (pmap (@noterm_elim _) r).

Theorem apply_var_to_adj {T : nat -> Type} {N M} (r : renaming N M) (v : var N) :
  apply_var (pmap (@noterm_elim T) r) v = Rename (rn_var r v).
Proof.
  apply apply_var_rename.
  assert (Ep : adj_raw (pmap (@noterm_elim T) r) = rmap (pmapf (@noterm_elim T)) (adj_raw r))
    by reflexivity.
  rewrite Ep, rapply_rmap.
  pose proof (apply_rn_var r v) as A; unfold apply in A; rewrite A; reflexivity.
Qed.

(** Any map of a renaming's payloads, of which it has none: the
    renaming.  [names] shows a renaming mapped (as a substitution going
    under another sort's binder maps it) so. *)
Lemma pmap_noterm {U : nat -> Type} (h : forall K, noterm K -> U K) {N M} (r : renaming N M) :
  to_adj r = pmap h r.
Proof. apply pmap_ext; intros k []. Qed.

(** ** Applying a renaming *)

Abbreviation rename r := (subst (to_adj r)).

Abbreviation rename_on r := (subst_on (to_adj r)).

Section Vars.

Context {T : nat -> Type} {tv : forall K, var K -> T K} {Sb : Subst T tv}.

(** A variable goes where the renaming sends it. *)
Lemma rename_var {N M} (r : renaming N M) (v : var N) : rename r (tv N v) = tv M (rn_var r v).
Proof.
  rewrite (sl_var _ _ _ (@subst_law T tv Sb)); unfold Indexed.eval; rewrite apply_var_to_adj; reflexivity.
Qed.

(** A variable a renaming sends somewhere is the variable renamed:
    [names] reads [tv M (rn_var r v)] as [rename r (tv N v)]
    ([SingleNames.var_laws]). *)
Lemma tv_rn_var {N M} (r : renaming N M) (v : var N) : tv M (rn_var r v) = rename r (tv N v).
Proof. symmetry; apply rename_var. Qed.

(** What [names] shows a substitution on a variable by: a weakening,
    as [names] leaves it and as written; an adjustment that is
    [to_adj r] ([names] proves the equation); and a composite, one step
    after the other. *)
Lemma subst_wk_tv {N} x (v : var N) :
  subst (@cform_id T (S O) N N N O (@ONamF T (S O) N N N O O N O None x (fun _ => @OEnd T (S O) N N N O (@IEmpty T (S O) N N))))
    (tv N v) = tv N (vshift_free x v).
Proof. exact (eq_sym (tv_shift_free x v)). Qed.

Lemma subst_wk_tv_written {N} x (v : var N) : subst ⟦ \ x as _ ⟧ (tv N v) = tv N (vshift_free x v).
Proof. exact (eq_sym (tv_shift_free x v)). Qed.

Lemma subst_wkb_tv {N} (v : var N) :
  subst (@cform_id T (S O) N N (S N) O (@ONamB T (S O) N N (S N) O O N O None (fun _ => @OEnd T (S O) N N (S N) O (@IEmpty T (S O) (S N) N))))
    (tv N v) = tv (S N) (vshift_bound v).
Proof. exact (eq_sym (tv_shift_bound v)). Qed.

Lemma subst_wkb_tv_written {N} (v : var N) : subst ⟦ \ · as _ ⟧ (tv N v) = tv (S N) (vshift_bound v).
Proof. exact (eq_sym (tv_shift_bound v)). Qed.

Lemma subst_ren_tv {N M} (a : adj T N M) (r : renaming N M) (v : var N) :
  to_adj r = a -> subst a (tv N v) = tv M (rn_var r v).
Proof. intros <-; apply rename_var. Qed.

Lemma subst_compose_tv {N M P} (a : adj T M P) (b : adj T N M) (v : var N) (w : var M) (w' : var P) :
  subst b (tv N v) = tv M w -> subst a (tv M w) = tv P w' -> subst (compose a b) (tv N v) = tv P w'.
Proof. intros Eb Ea; rewrite <- (sl_comp _ _ _ (@subst_law T tv Sb)), Eb; exact Ea. Qed.

End Vars.
