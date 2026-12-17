(** * Renamings: the definitions [names] uses

    [renaming N M] is [adj noterm N M], the adjustments over the family
    with no terms ([noterm]); [rn_var r v] is where [r] sends [v], so
    [rn_var ⟦ \ x as _ ⟧ v] is [v] past a new [x] (its index up by one if
    it is an [x]) and [rn_var ⟦ \ · as _ ⟧ v] past a new bound variable;
    [to_adj r] makes [r] an adjustment of any family (its [pmap] by the
    empty elimination [noterm_elim]); [rename r t] is [subst (to_adj r) t].
    [Renaming] re-exports this file and has the rest: the forms of
    renamings, renamings between contexts and kits.

    They come before [Context], whose statements are about variables
    weakened so, and before [Names] and [SingleNames], which use them directly:
    [names] shows a renaming mapped by any [h] as [to_adj r]
    ([pmap_noterm]), reads [tv M (rn_var r v)] as [rename r (tv N v)]
    ([tv_rn_var]), and shows a substitution by a renaming on a variable as
    the variable it gives ([subst_ren_tv], [subst_compose_tv]). *)
From Stdlib Require Import List StrictProp.
From ShiftedNames.Core Require Import Label Var Adjustment Laws Scoped Indexed GPMap NamesLaws.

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

(** ** Where a weakening sends a variable

    Past a new [x], the index of an [x] goes up by one; past a new bound
    variable, that of every bound one. *)

Section Weaken.

#[local] Transparent identity out_free out_bound cform cform_id.

Lemma rn_var_weaken_raw {N} x (v : var N) :
  var_raw (rn_var ⟦ \ x as _ ⟧ v) = shift_rvar (mk_rvar (Some x) 0) (var_raw v).
Proof.
  pose proof (apply_rn_var (⟦ \ x as _ ⟧ : renaming N N) v) as E; unfold apply in E.
  change (adj_raw (⟦ \ x as _ ⟧ : renaming N N)) with (rpush_outer (Some x) (@ridentity (sigT noterm))) in E.
  rewrite rapply_push_outer, rapply_identity in E; injection E as E; exact (eq_sym E).
Qed.

Lemma rn_var_weaken_bound_raw {N} (v : var N) :
  var_raw (rn_var ⟦ \ · as _ ⟧ v) = shift_rvar (mk_rvar None 0) (var_raw v).
Proof.
  pose proof (apply_rn_var (⟦ \ · as _ ⟧ : renaming N (S N)) v) as E; unfold apply in E.
  change (adj_raw (⟦ \ · as _ ⟧ : renaming N (S N))) with (rpush_outer None (@ridentity (sigT noterm))) in E.
  rewrite rapply_push_outer, rapply_identity in E; injection E as E; exact (eq_sym E).
Qed.

End Weaken.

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

(** ** A variable looked up through renamings

    [names] reads [rn_var r w] as the look-up of [w] through [r], as it
    reads [apply_var r w]: [sends a w v] says that [a] sends [w] to [v],
    which [rn_var r w] is for [r] ([sends_rn]) and for [to_adj r]
    ([sends_to_adj]); a nested one, [rn_var r₂ (rn_var r₁ w)], is [w]
    looked up through the composite ([sends_compose]).  Where [w] is a
    variable written out, the look-up is evaluated ([sends_var]), or
    left as a look-up through the rest of the composite's normal form
    ([sends_look]); an entry of a short form that is such a variable is
    the entry looking [w] up ([sctx_ren_look_f] and the like), which
    [names] reads. *)
Definition sends {T : nat -> Type} {N M} (a : adj T N M) (v : var N) (w : var M) : Prop :=
  apply a v = inl (var_raw w).

Lemma sends_rn {N M} (r : renaming N M) (v : var N) : sends r v (rn_var r v).
Proof. exact (apply_rn_var r v). Qed.

Lemma sends_to_adj {T : nat -> Type} {N M} (r : renaming N M) (v : var N) : sends (pmap (@noterm_elim T) r) v (rn_var r v).
Proof. exact (apply_var_rename_inv _ _ _ (apply_var_to_adj r v)). Qed.

Lemma sends_compose {T : nat -> Type} {N M P} (b : adj T M P) (a : adj T N M) (v : var N) (w : var M) (u : var P) :
  sends a v w -> sends b w u -> sends (compose b a) v u.
Proof. unfold sends, apply; intros Ha Hb; cbn [compose adj_raw]; rewrite rapply_compose, Ha; exact Hb. Qed.

Lemma sends_var {T : nat -> Type} {N M} (a : adj T N M) (v : var N) (u w : var M) :
  sends a v u -> rapply (adj_raw a) (var_raw v) = inl (var_raw w) -> u = w.
Proof. unfold sends, apply; intros Hu Hw; rewrite Hu in Hw; injection Hw as Hw; apply var_eq, Hw. Qed.

Lemma sends_look {N M K} (a : renaming N M) (v : var N) (u : var M) (r : renaming K M) (w : var K) :
  sends a v u -> rapply (adj_raw a) (var_raw v) = rapply (adj_raw r) (var_raw w) -> u = rn_var r w.
Proof.
  intros Hu Hw; apply (sends_var a v u (rn_var r w) Hu); rewrite Hw; apply sends_rn.
Qed.

(** A composite renaming on a variable, as the steps nested, the first
    innermost: how [names] writes a look-up through a composite. *)
Lemma rn_var_compose {N M P} (a : renaming M P) (b : renaming N M) (v : var N) :
  rn_var (compose a b) v = rn_var a (rn_var b v).
Proof. symmetry; exact (sends_var _ _ _ _ (sends_compose a b v _ _ (sends_rn b v) (sends_rn a _)) (sends_rn _ v)). Qed.

Section Entries.

Context {T : nat -> Type}.

Lemma sctx_ren_look_f {Nb Mb N M K} (s : sctx Nb Mb N M) (x : label) (b : adj T K Mb) (w : var K) (v : var Mb) X :
  sends b w v -> sctx_den (SRenF s x v) X = sctx_den (SLookF s x w b) X.
Proof.
  unfold sends, apply; intros H; cbn [sctx_den]; f_equal; apply adj_eq; cbn [in_free in_look_free adj_raw].
  unfold rapply_target; rewrite H; reflexivity.
Qed.

Lemma sctx_ren_look_b {Nb Mb N M K} (s : sctx (S Nb) Mb N M) (b : adj T K Mb) (w : var K) (v : var Mb) X :
  sends b w v -> sctx_den (SRenB s v) X = sctx_den (SLookB s w b) X.
Proof.
  unfold sends, apply; intros H; cbn [sctx_den]; f_equal; apply adj_eq; cbn [in_bound in_look_bound adj_raw].
  unfold rapply_target; rewrite H; reflexivity.
Qed.

Lemma sctx_look_look_f {Nb Mb N M K L} (s : sctx Nb Mb N M) (x : label) (a : adj T L Mb) (b : adj T K L) (w : var K)
    (v : var L) X :
  sends b w v -> sctx_den (SLookF s x v a) X = sctx_den (SLookF s x w (compose a b)) X.
Proof.
  unfold sends, apply; intros H; cbn [sctx_den]; f_equal; apply adj_eq; cbn [in_look_free compose adj_raw].
  unfold rapply_target; rewrite rapply_compose, H; reflexivity.
Qed.

Lemma sctx_look_look_b {Nb Mb N M K L} (s : sctx (S Nb) Mb N M) (a : adj T L Mb) (b : adj T K L) (w : var K)
    (v : var L) X :
  sends b w v -> sctx_den (SLookB s v a) X = sctx_den (SLookB s w (compose a b)) X.
Proof.
  unfold sends, apply; intros H; cbn [sctx_den]; f_equal; apply adj_eq; cbn [in_look_bound compose adj_raw].
  unfold rapply_target; rewrite rapply_compose, H; reflexivity.
Qed.

End Entries.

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
    as [names] leaves it and as written, as [rn_var] of the weakening as
    [names] leaves it (the same form as written, its entries' class
    methods unfolded: [⟦ \ x as _ ⟧] too when printed); an adjustment
    that is [to_adj r] ([names] proves the equation); and a composite,
    one step after the other. *)
Lemma subst_wk_tv {N} x (v : var N) :
  subst (@cform_id T (S O) N N N O (@ONamF T (S O) N N N O O N O None x (fun _ => @OEnd T (S O) N N N O (@IEmpty T (S O) N N))))
    (tv N v)
  = tv N (rn_var (@cform_id noterm (S O) N N N O (@ONamF noterm (S O) N N N O O N O None x
                    (fun _ => @OEnd noterm (S O) N N N O (@IEmpty noterm (S O) N N)))) v).
Proof. exact (rename_var (⟦ \ x as _ ⟧ : renaming N N) v). Qed.

Lemma subst_wk_tv_written {N} x (v : var N) :
  subst ⟦ \ x as _ ⟧ (tv N v)
  = tv N (rn_var (@cform_id noterm (S O) N N N O (@ONamF noterm (S O) N N N O O N O None x
                    (fun _ => @OEnd noterm (S O) N N N O (@IEmpty noterm (S O) N N)))) v).
Proof. exact (rename_var (⟦ \ x as _ ⟧ : renaming N N) v). Qed.

Lemma subst_wkb_tv {N} (v : var N) :
  subst (@cform_id T (S O) N N (S N) O (@ONamB T (S O) N N (S N) O O N O None (fun _ => @OEnd T (S O) N N (S N) O (@IEmpty T (S O) (S N) N))))
    (tv N v)
  = tv (S N) (rn_var (@cform_id noterm (S O) N N (S N) O (@ONamB noterm (S O) N N (S N) O O N O None
                        (fun _ => @OEnd noterm (S O) N N (S N) O (@IEmpty noterm (S O) (S N) N)))) v).
Proof. exact (rename_var (⟦ \ · as _ ⟧ : renaming N (S N)) v). Qed.

Lemma subst_wkb_tv_written {N} (v : var N) :
  subst ⟦ \ · as _ ⟧ (tv N v)
  = tv (S N) (rn_var (@cform_id noterm (S O) N N (S N) O (@ONamB noterm (S O) N N (S N) O O N O None
                        (fun _ => @OEnd noterm (S O) N N (S N) O (@IEmpty noterm (S O) (S N) N)))) v).
Proof. exact (rename_var (⟦ \ · as _ ⟧ : renaming N (S N)) v). Qed.

Lemma subst_ren_tv {N M} (a : adj T N M) (r : renaming N M) (v : var N) :
  to_adj r = a -> subst a (tv N v) = tv M (rn_var r v).
Proof. intros <-; apply rename_var. Qed.

Lemma subst_compose_tv {N M P} (a : adj T M P) (b : adj T N M) (v : var N) (w : var M) (w' : var P) :
  subst b (tv N v) = tv M w -> subst a (tv M w) = tv P w' -> subst (compose a b) (tv N v) = tv P w'.
Proof. intros Eb Ea; rewrite <- (sl_comp _ _ _ (@subst_law T tv Sb)), Eb; exact Ea. Qed.

End Vars.
