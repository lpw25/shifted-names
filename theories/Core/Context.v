(** * Unordered contexts

    A context assigns values (types, say) to named variables: [ctx V] is a
    [vmap] with [option V] entries ([VMap.v]), built with [∅] and
    [Γ & x ~ A] and looked up by shifted name, [Γ ∋ v ~ A].  It binds
    labelled variables only.  Contexts that agree at every variable are
    equal, so entries for different labels commute ([ctx_cons_comm]).

    The one primitive property is [All Γ Q], [Q] at every entry.  A
    relation between contexts is an instance: [σ ∷ Γ ⇒[ P ] Δ] says that
    every variable of [Γ] goes, under the adjustment [σ], to something
    [P] accepts against [Δ] at its value: a variable of [Δ] with the same
    value ([ren]), or a term of the user's judgement.  The lemmas below
    hold for any [P]: the identity, going under a binder, weakening, a
    singleton substitution, and transport along injective renamings. *)

From Stdlib Require Import List String Bool StrictProp Arith Lia PArith.
From ShiftedNames.Core Require Import Label Var Adjustment Laws Scoped Indexed VMap NamesLaws.
Import ListNotations.

Notation ctx V := (vmap (option V)).

Section Contexts.

Context {V : Type}.

Implicit Types (Γ Δ : ctx V) (A B : V).

Definition ctx_empty : ctx V := vempty.

Definition ctx_cons Γ (x : label) A : ctx V := vcons Γ x (Some A).

(** [Γ ∋ v ~ A]: the variable [v], named [x⁽ⁱ⁾], has the value [A]. *)
Definition has {N} Γ (v : var N) A : Prop := vat Γ v = Some A.

Theorem ctx_cons_comm Γ x A y B : x <> y -> ctx_cons (ctx_cons Γ x A) y B = ctx_cons (ctx_cons Γ y B) x A.
Proof. apply vcons_comm. Qed.

Lemma has_empty {N} (v : var N) A : ~ has ctx_empty v A.
Proof. unfold has, vat, ctx_empty; destruct (var_raw v) as [[x|] i]; [rewrite vget_empty|]; discriminate. Qed.

Lemma has_here {N} Γ x A : has (N:=N) (ctx_cons Γ x A) (fvar x 0) A.
Proof. unfold has, vat, ctx_cons; cbn [var_raw fvar]; rewrite vget_vcons, String.eqb_refl; reflexivity. Qed.

Lemma has_shift {N} Γ x A (v : var N) B : has Γ v B -> has (ctx_cons Γ x A) (vshift_free x v) B.
Proof.
  destruct v as [[[y|] i] Hv]; unfold has, vat, ctx_cons; cbn [var_raw]; [|discriminate].
  unfold vshift_free, shift_rvar; cbn [var_raw v_label v_index label_eqb].
  intros H; destruct (String.eqb_spec x y) as [->|Hne]; cbn [andb Nat.leb].
  - rewrite vget_vcons, String.eqb_refl; exact H.
  - rewrite vget_vcons, (proj2 (String.eqb_neq _ _) Hne); exact H.
Qed.

Lemma has_cons_cases {N} Γ x A (v : var N) B :
  has (ctx_cons Γ x A) v B ->
  (var_raw v = mk_rvar (Some x) 0 /\ B = A) \/ (exists v', v = vshift_free x v' /\ has Γ v' B).
Proof.
  destruct v as [[[y|] i] Hv]; unfold has, vat, ctx_cons; cbn [var_raw]; [|discriminate].
  rewrite vget_vcons; destruct (String.eqb_spec x y) as [<-|Hne].
  - destruct i as [|i]; intros H.
    + left; split; [reflexivity|congruence].
    + right; exists (mk_var (mk_rvar (Some x) i) stt); split; [|exact H].
      apply var_eq; unfold vshift_free, shift_rvar; cbn; rewrite String.eqb_refl; reflexivity.
  - intros H; right; exists (mk_var (mk_rvar (Some y) i) Hv); split; [|exact H].
    apply var_eq; unfold vshift_free, shift_rvar; cbn; rewrite (proj2 (String.eqb_neq _ _) Hne); reflexivity.
Qed.

(** ** [All]: a property at every entry *)

Definition All Γ (Q : var 0 -> V -> Prop) : Prop := forall v A, has Γ v A -> Q v A.

Lemma All_empty (Q : var 0 -> V -> Prop) : All ctx_empty Q.
Proof. intros v A H; contradiction (has_empty v A H). Qed.

Theorem All_cons Γ x A (Q : var 0 -> V -> Prop) :
  All (ctx_cons Γ x A) Q <-> Q (fvar x 0) A /\ All Γ (fun v B => Q (vshift_free x v) B).
Proof.
  split.
  - intros H; split; [apply H, has_here|intros v B Hv; apply H, has_shift, Hv].
  - intros [H0 H] v B Hv; destruct (has_cons_cases Γ x A v B Hv) as [[Ev ->]|[v' [-> Hv']]].
    + replace v with (fvar (M:=0) x 0) by (apply var_eq; exact (eq_sym Ev)); exact H0.
    + apply H, Hv'.
Qed.

Lemma All_impl Γ (Q R : var 0 -> V -> Prop) : All Γ Q -> (forall v A, Q v A -> R v A) -> All Γ R.
Proof. intros H1 H2 v A H; apply H2, H1, H. Qed.

Lemma All_and Γ (Q R : var 0 -> V -> Prop) : All Γ Q -> All Γ R -> All Γ (fun v A => Q v A /\ R v A).
Proof. intros H1 H2 v A H; split; [apply H1|apply H2]; exact H. Qed.

(** [Γ ⊆ Δ]: every entry of [Γ] is one of [Δ]. *)
Definition incl Γ Δ : Prop := All Γ (fun v A => has Δ v A).

Lemma incl_refl Γ : incl Γ Γ.
Proof. intros v A H; exact H. Qed.

Lemma incl_trans Γ Δ Θ : incl Γ Δ -> incl Δ Θ -> incl Γ Θ.
Proof. intros H1 H2 v A H; apply H2, H1, H. Qed.

Lemma All_incl Γ Δ Q : incl Γ Δ -> All Δ Q -> All Γ Q.
Proof. intros H1 H2 v A H; apply H2, H1, H. Qed.

End Contexts.

Declare Scope ctx_scope.
Delimit Scope ctx_scope with ctx.
Bind Scope ctx_scope with vmap.
Notation "∅" := ctx_empty : ctx_scope.
Notation "Γ & x ~ a" := (ctx_cons Γ x a) (at level 50, left associativity) : ctx_scope.
Notation "Γ ∋ v ~ a" := (has Γ v a) (at level 60, v at next level).
Notation "Γ ⊆ Δ" := (incl Γ Δ) (at level 70) : ctx_scope.

(** ** Maps of the values

    [cmap g Γ] has [g A] wherever [Γ] has [A]: the keys stay.  System F's
    term contexts, whose values are types, are mapped this way by a type
    substitution. *)

Section Maps.

Context {V W : Type}.

Definition cmap (g : V -> W) (Γ : ctx V) : ctx W := vmapf (option_map g) Γ.

#[global] Arguments cmap : simpl never.

Lemma vat_cmap {N} g Γ (v : var N) : vat (cmap g Γ) v = option_map g (vat Γ v).
Proof. unfold vat; destruct (var_raw v) as [[x|] i]; [apply vget_vmapf|]; reflexivity. Qed.

Lemma has_cmap {N} g Γ (v : var N) A : has Γ v A -> has (cmap g Γ) v (g A).
Proof. unfold has; rewrite vat_cmap; intros ->; reflexivity. Qed.

Lemma has_cmap_inv {N} g Γ (v : var N) B : has (cmap g Γ) v B -> exists A, has Γ v A /\ B = g A.
Proof.
  unfold has; rewrite vat_cmap; destruct (vat Γ v) as [A|]; [|discriminate].
  intros E; injection E; intros <-; exists A; split; reflexivity.
Qed.

Lemma All_cmap g Γ (Q : var 0 -> W -> Prop) : All (cmap g Γ) Q <-> All Γ (fun v A => Q v (g A)).
Proof.
  split.
  - intros H v A Hv; apply H, has_cmap, Hv.
  - intros H v B Hv; apply has_cmap_inv in Hv as [A [Hv ->]]; apply H, Hv.
Qed.

Lemma cmap_empty g : cmap g ∅ = ∅%ctx.
Proof. apply vmap_ext; intros x i; unfold cmap, ctx_empty; rewrite vget_vmapf, !vget_empty; reflexivity. Qed.

Lemma cmap_cons g Γ x A : cmap g (Γ & x ~ A) = (cmap g Γ & x ~ g A)%ctx.
Proof.
  apply vmap_ext; intros y i; unfold cmap, ctx_cons; rewrite vget_vmapf, !vget_vcons by reflexivity.
  destruct (String.eqb x y), i; try reflexivity; symmetry; apply vget_vmapf; reflexivity.
Qed.

(** Maps that agree on the values present give the same context. *)
Lemma cmap_ext_in (g h : V -> W) Γ : All Γ (fun _ A => g A = h A) -> cmap g Γ = cmap h Γ.
Proof.
  intros H; apply vmap_ext; intros x i; unfold cmap; rewrite !vget_vmapf by reflexivity.
  destruct (vget Γ x i) as [A|] eqn:E; [cbn; f_equal; apply (H (fvar x i)), E|reflexivity].
Qed.

Lemma cmap_ext (g h : V -> W) Γ : (forall A, g A = h A) -> cmap g Γ = cmap h Γ.
Proof. intros H; apply cmap_ext_in; intros v A _; apply H. Qed.

End Maps.

Lemma cmap_id {V} (Γ : ctx V) : cmap (fun A => A) Γ = Γ.
Proof.
  apply vmap_ext; intros x i; unfold cmap; rewrite vget_vmapf by reflexivity.
  destruct (vget Γ x i); reflexivity.
Qed.

Lemma cmap_cmap {U V W} (g : U -> V) (h : V -> W) (Γ : ctx U) :
  cmap h (cmap g Γ) = cmap (fun A => h (g A)) Γ.
Proof.
  apply vmap_ext; intros x i; unfold cmap; rewrite !vget_vmapf by reflexivity.
  destruct (vget Γ x i); reflexivity.
Qed.

(** ** What some adjustments do to variables *)

Section Adjust.

Context {T : nat -> Type} {V : Type}.

Implicit Types (Γ Δ : ctx V) (A B : V) (σ : adj T 0 0).

#[local] Transparent identity out_free in_free cform cform_id.

(** *** What some adjustments do *)

Lemma apply_var_identity {N} (v : var N) : apply_var (@identity T N) v = Rename v.
Proof. apply apply_var_rename; cbn [adj_raw identity]; apply rapply_identity. Qed.

(** [out_free y σ] is [σ] then the weakening past [y]. *)
Lemma out_free_compose {N M} y (σ : adj T N M) : out_free y σ = compose ⟦ \ y as _ ⟧ σ.
Proof.
  apply adj_eq; change (adj_raw (⟦ \ y as _ ⟧ : adj T M M)) with (rpush_outer (Some y) (@ridentity (sigT T))).
  cbn [adj_raw out_free compose]; apply rpush_outer_as_compose.
Qed.

Lemma apply_var_weaken {N} x (v : var N) : apply_var (⟦ \ x as _ ⟧ : adj T N N) v = Rename (vshift_free x v).
Proof.
  apply apply_var_rename; change (adj_raw (⟦ \ x as _ ⟧ : adj T N N)) with (rpush_outer (Some x) (@ridentity (sigT T))).
  rewrite rapply_push_outer, rapply_identity; reflexivity.
Qed.

Lemma apply_var_in_free_here {N M} x (t : target T M) (σ : adj T N M) :
  apply_var (in_free x t σ) (fvar x 0) = t.
Proof.
  apply apply_var_of; unfold apply; cbn [adj_raw in_free]; rewrite rapply_push_inner.
  cbn [var_raw fvar]; rewrite rvar_eqb_refl; reflexivity.
Qed.

Lemma apply_var_in_free_shift {N M} x (t : target T M) (σ : adj T N M) (v : var N) :
  apply_var (in_free x t σ) (vshift_free x v) = apply_var σ v.
Proof.
  apply apply_var_of; unfold apply; cbn [adj_raw in_free]; rewrite rapply_push_inner.
  cbn [var_raw vshift_free].
  destruct (rvar_eqb_spec (shift_rvar (mk_rvar (Some x) 0) (var_raw v)) (mk_rvar (Some x) 0)) as [E|E].
  - exfalso; destruct v as [[[z|] i] ?]; unfold shift_rvar in E; cbn in E;
      [destruct (String.eqb x z) eqn:Exz; cbn in E; [injection E; lia|]|discriminate].
    injection E as -> ->; rewrite String.eqb_refl in Exz; discriminate.
  - rewrite unshift_shift_rvar, to_target_apply_var; reflexivity.
Qed.

Lemma apply_var_compose_weaken x σ (v : var 0) :
  apply_var (compose σ ⟦ \ x as _ ⟧) v = apply_var σ (vshift_free x v).
Proof.
  apply apply_var_of; unfold apply; change (⟦ \ x as _ ⟧ : adj T 0 0) with (out_free x (@identity T 0)).
  cbn [adj_raw compose out_free identity]; rewrite rapply_compose, rapply_push_outer, rapply_identity.
  change (shift_rvar (mk_rvar (Some x) 0) (var_raw v)) with (var_raw (vshift_free x v)).
  fold (apply σ (vshift_free x v)); rewrite to_target_apply_var; reflexivity.
Qed.

(** *** Transport along a renaming: [σ ▹ Γ]

    Each entry moves to its variable's image under [σ], or leaves when
    [σ] substitutes it by a term.  The laws need [σ] injective on the
    entries. *)

Definition ctrans σ Γ : ctx V := vrename (ren_at σ) Γ.

Definition cinj σ Γ : Prop :=
  forall v1 v2 A1 A2 (w : var 0), has Γ v1 A1 -> has Γ v2 A2 ->
    apply_var σ v1 = Rename w -> apply_var σ v2 = Rename w -> v1 = v2.

Lemma var0_named (v : var 0) : exists x i, v = fvar x i.
Proof.
  destruct v as [[[x|] i] H]; [exists x, i; apply var_eq; reflexivity|].
  exfalso; pose proof (Is_true_s_elim H) as E; cbn in E; destruct i; discriminate E.
Qed.

Lemma has_fvar Γ x i A : has Γ (fvar (M:=0) x i) A <-> vget Γ x i = Some A.
Proof. reflexivity. Qed.

Lemma cinj_vinj σ Γ : cinj σ Γ -> vinj (ren_at σ) Γ.
Proof.
  intros H x1 i1 x2 i2 [y j] H1 H2 E1 E2; apply ren_at_some in E1, E2.
  destruct (vget Γ x1 i1) as [A1|] eqn:G1; [|contradiction].
  destruct (vget Γ x2 i2) as [A2|] eqn:G2; [|contradiction].
  pose proof (H (fvar x1 i1) (fvar x2 i2) A1 A2 (fvar y j) G1 G2 E1 E2) as E.
  injection (f_equal var_raw E); auto.
Qed.

Theorem has_ctrans σ Γ (w : var 0) A : cinj σ Γ ->
  has (ctrans σ Γ) w A <-> exists v, has Γ v A /\ apply_var σ v = Rename w.
Proof.
  intros Hi; destruct (var0_named w) as [y [j ->]]; rewrite has_fvar; unfold ctrans; split.
  - intros G; rewrite (vget_vrename _ _ (cinj_vinj σ Γ Hi)) in G.
    destruct (find _ _) as [[[x i] a]|] eqn:Ef; [|discriminate].
    apply find_some in Ef as [Hin Hf]; apply In_vsupport in Hin as [Ea _].
    destruct (ren_at σ x i) as [[y' j']|] eqn:Er; [|discriminate].
    apply andb_true_iff in Hf as [Hy Hj]; apply String.eqb_eq in Hy; apply Nat.eqb_eq in Hj; subst y' j'.
    exists (fvar x i); split; [rewrite has_fvar, Ea; exact G|apply ren_at_some, Er].
  - intros [v [Hv Ev]]; destruct (var0_named v) as [x [i ->]]; rewrite has_fvar in Hv.
    rewrite (vget_vrename_hit _ _ (cinj_vinj σ Γ Hi) x i y j); [exact Hv|rewrite Hv; discriminate|].
    apply ren_at_some, Ev.
Qed.

End Adjust.

(** ** Relations along adjustments

    The syntax's variables [tv] and substitution [subst] come with their
    laws, from its [Subst] instance, found from [T].  [σ ∷ Γ ⇒[ P ] Δ] says that [P]
    accepts each variable of [Γ] substituted by [σ], against [Δ] at its
    value. *)

Definition crel {T : nat -> Type} {tv : forall K, var K -> T K} {Sb : Subst T tv} {V : Type} (P : ctx V -> T 0 -> V -> Prop) (σ : adj T 0 0) (Γ Δ : ctx V) : Prop :=
  All Γ (fun v A => P Δ (subst σ (tv 0 v)) A).

(** The renaming judgement: a variable of [Δ] with the value. *)
Definition ren {T : nat -> Type} {tv : forall K, var K -> T K} {Sb : Subst T tv} {V : Type} (Δ : ctx V) (t : T 0) (A : V) : Prop :=
  exists w, t = tv 0 w /\ has Δ w A.

(** [P] is stable under weakening by an entry. *)
Definition wk_stable {T : nat -> Type} {tv : forall K, var K -> T K} {Sb : Subst T tv} {V : Type} (P : ctx V -> T 0 -> V -> Prop) : Prop :=
  forall Δ t A y B, P Δ t A -> P (ctx_cons Δ y B) (subst ⟦ \ y as _ ⟧ t) A.

Section Relations.

Context {T : nat -> Type} {tv : forall K, var K -> T K} {Sb : Subst T tv} {V : Type}.

Local Notation L := (@subst_law T tv Sb).

Implicit Types (Γ Δ : ctx V) (A B : V) (σ : adj T 0 0) (P : ctx V -> T 0 -> V -> Prop).

(** A variable substituted is read off where the adjustment sends it. *)
Lemma sub_tv_same {N M} (a a' : adj T N M) v v' :
  apply_var a v = apply_var a' v' -> subst a (tv N v) = subst a' (tv N v').
Proof. intros E; rewrite !(sl_var _ _ _ L); unfold Indexed.eval; rewrite E; reflexivity. Qed.

Lemma sub_tv_rename {N M} (a : adj T N M) v w : apply_var a v = Rename w -> subst a (tv N v) = tv M w.
Proof. intros E; rewrite (sl_var _ _ _ L); unfold Indexed.eval; rewrite E; reflexivity. Qed.

Lemma sub_tv_bind {N M K} (a : adj T N M) v (u : T K) ρ : apply_var a v = Bind u ρ -> subst a (tv N v) = subst ρ u.
Proof. intros E; rewrite (sl_var _ _ _ L); unfold Indexed.eval; rewrite E; reflexivity. Qed.

Lemma ren_wk : wk_stable (Sb := Sb) (V := V) ren.
Proof.
  intros Δ t A y B [w [-> Hw]]; exists (vshift_free y w); split; [|apply has_shift, Hw].
  apply sub_tv_rename, apply_var_weaken.
Qed.

Lemma crel_impl P Q σ Γ Δ :
  crel (Sb := Sb) P σ Γ Δ -> (forall t A, P Δ t A -> Q Δ t A) -> crel (Sb := Sb) Q σ Γ Δ.
Proof. intros H1 H2; apply (All_impl _ _ _ H1); intros v A; apply H2. Qed.

#[local] Transparent identity out_free in_free cform cform_id.

Theorem crel_id P Γ : (forall v A, has Γ v A -> P Γ (tv 0 v) A) -> crel (Sb := Sb) P identity Γ Γ.
Proof. intros H v A Hv; rewrite (sl_id _ _ _ L); apply H, Hv. Qed.

Corollary ren_id Γ : crel (Sb := Sb) ren identity Γ Γ.
Proof. apply crel_id; intros v A H; exists v; split; [reflexivity|exact H]. Qed.

(** Weakening the target by a new innermost [y]. *)
Theorem crel_weaken P σ Γ Δ y B :
  wk_stable (Sb := Sb) P -> crel (Sb := Sb) P σ Γ Δ -> crel (Sb := Sb) P ⟦ | Γ \ y as _ | Γ[σ] ⟧ Γ (ctx_cons Δ y B).
Proof.
  intros Hw H v A Hv; change ⟦ | Γ \ y as _ | Γ[σ] ⟧ with (out_free y σ).
  rewrite out_free_compose, <- (sl_comp _ _ _ L); apply Hw, H, Hv.
Qed.

(** Going under a binder, [x] in the source and [y] in the target. *)
Theorem crel_under P σ Γ Δ x y A :
  P (ctx_cons Δ y A) (tv 0 (fvar y 0)) A -> wk_stable (Sb := Sb) P ->
  crel (Sb := Sb) P σ Γ Δ -> crel (Sb := Sb) P ⟦ x | Γ \ y | Γ[σ] ⟧ (ctx_cons Γ x A) (ctx_cons Δ y A).
Proof.
  intros H0 Hw H; change ⟦ x | Γ \ y | Γ[σ] ⟧ with (in_free x (Rename (fvar y 0)) (out_free y σ)).
  apply All_cons; split.
  - rewrite (sub_tv_rename _ _ (fvar y 0)) by apply apply_var_in_free_here; exact H0.
  - intros v B Hv; rewrite (sub_tv_same _ (out_free y σ) _ v) by apply apply_var_in_free_shift.
    rewrite out_free_compose, <- (sl_comp _ _ _ L); apply Hw, H, Hv.
Qed.

Corollary ren_under σ Γ Δ x y A :
  crel (Sb := Sb) ren σ Γ Δ -> crel (Sb := Sb) ren ⟦ x | Γ \ y | Γ[σ] ⟧ (ctx_cons Γ x A) (ctx_cons Δ y A).
Proof. apply crel_under; [exists (fvar y 0); split; [reflexivity|apply has_here]|apply ren_wk]. Qed.

Corollary ren_weaken σ Γ Δ y B :
  crel (Sb := Sb) ren σ Γ Δ -> crel (Sb := Sb) ren ⟦ | Γ \ y as _ | Γ[σ] ⟧ Γ (ctx_cons Δ y B).
Proof. apply crel_weaken, ren_wk. Qed.

(** A singleton substitution. *)
Theorem crel_single P Γ x A (u : T 0) :
  P Γ u A -> (forall v B, has Γ v B -> P Γ (tv 0 v) B) -> crel (Sb := Sb) P ⟦ x := u ⟧ (ctx_cons Γ x A) Γ.
Proof.
  intros H0 H; change (⟦ x := u ⟧ : adj T 0 0) with (in_free x (Bind u identity) (@identity T 0)).
  apply All_cons; split.
  - rewrite (sub_tv_bind _ _ u identity) by apply apply_var_in_free_here; rewrite (sl_id _ _ _ L); exact H0.
  - intros v B Hv; rewrite (sub_tv_rename _ _ v); [apply H, Hv|].
    rewrite apply_var_in_free_shift; apply apply_var_identity.
Qed.

(** *** Along a map of the values

    A relation carried across a map [g] of the contexts' values (System
    F's [Γ {{ ρ }}] under a type binder), with a map [f] of the terms
    ([t {{ ρ }}]) taking [P]'s judgements to [Q]'s, and an adjustment
    [σ'] whose variables are [σ]'s under [f] (the payloads mapped):
    the last premise is an equation [names] shows. *)
Theorem crel_cmap {W} P (Q : ctx W -> T 0 -> W -> Prop) (g : V -> W) (f : T 0 -> T 0) σ σ' Γ Δ :
  (forall t A, P Δ t A -> Q (cmap g Δ) (f t) (g A)) ->
  (forall v : var 0, f (subst σ (tv 0 v)) = subst σ' (tv 0 v)) ->
  crel (Sb := Sb) P σ Γ Δ -> crel (Sb := Sb) Q σ' (cmap g Γ) (cmap g Δ).
Proof.
  intros Hf Hv H; unfold crel; apply All_cmap; intros v A Hin.
  rewrite <- Hv; apply Hf, H, Hin.
Qed.

(** *** Splitting over entries, for [names] *)

Theorem crel_cons_intro P σ Γ Δ x A :
  P Δ (subst σ (tv 0 (fvar x 0))) A -> crel (Sb := Sb) P (compose σ ⟦ \ x as _ ⟧) Γ Δ ->
  crel (Sb := Sb) P σ (ctx_cons Γ x A) Δ.
Proof.
  intros H0 H; apply All_cons; split; [exact H0|].
  intros v B Hv; rewrite (sub_tv_same _ (compose σ ⟦ \ x as _ ⟧) _ v) by (symmetry; apply apply_var_compose_weaken).
  apply H, Hv.
Qed.

Theorem crel_empty P σ Δ : crel (Sb := Sb) P σ ctx_empty Δ.
Proof. apply All_empty. Qed.

(** *** Transport and the renaming relation say the same, for a [σ] that
    renames every entry injectively (and a syntax whose variables are
    distinct terms). *)
Theorem incl_ctrans σ Γ Δ :
  (forall w w' : var 0, tv 0 w = tv 0 w' -> w = w') ->
  cinj σ Γ -> All Γ (fun v _ => exists w, apply_var σ v = Rename w) ->
  incl (ctrans σ Γ) Δ <-> crel (Sb := Sb) ren σ Γ Δ.
Proof.
  intros Htv Hi Hr; split.
  - intros H v A Hv; destruct (Hr v A Hv) as [w E]; exists w; split; [apply sub_tv_rename, E|].
    apply H, has_ctrans; [exact Hi|exists v; split; assumption].
  - intros H w A Hw; apply has_ctrans in Hw as [v [Hv Ev]]; [|exact Hi].
    destruct (H v A Hv) as [w' [E Hw']]; rewrite (sub_tv_rename _ _ _ Ev) in E.
    apply Htv in E as ->; exact Hw'.
Qed.

End Relations.

Notation "σ ∷ Γ ⇒[ P ] Δ" := (crel P σ Γ Δ)
  (at level 70, Γ at next level, P at level 200, Δ at next level, format "σ  ∷  Γ  ⇒[ P ]  Δ").
Notation "σ ▹ Γ" := (ctrans σ Γ) (at level 45, right associativity) : ctx_scope.

(** ** Substituting the values

    A context whose values are terms of a sort with a [Subst] instance
    (System F's term contexts, of types) is substituted value by value:
    [Γ {{ ρ }}], keys unchanged. *)

Definition ctx_subst {T : nat -> Type} {tv : forall K, var K -> T K} {Sb : Subst T tv} {N M}
  (ρ : adj T N M) (Γ : ctx (T N)) : ctx (T M) := cmap (subst ρ) Γ.

#[global] Arguments ctx_subst : simpl never.

Notation "Γ {{ ρ }}" := (ctx_subst ρ Γ)
  (at level 1, left associativity, format "Γ  {{ ρ }}") : ctx_scope.

Section CtxSubst.

Context {T : nat -> Type} {tv : forall K, var K -> T K} {Sb : Subst T tv}.

Local Notation L := (@subst_law T tv Sb).

Lemma has_ctx_subst {N M K} (ρ : adj T N M) Γ (v : var K) A : has Γ v A -> has (Γ {{ ρ }}) v (subst ρ A).
Proof. apply has_cmap. Qed.

Lemma ctx_subst_empty {N M} (ρ : adj T N M) : (∅ {{ ρ }} = ∅)%ctx.
Proof. apply cmap_empty. Qed.

Lemma ctx_subst_cons {N M} (ρ : adj T N M) Γ x A : ((Γ & x ~ A) {{ ρ }} = Γ {{ ρ }} & x ~ subst ρ A)%ctx.
Proof. apply cmap_cons. Qed.

Lemma ctx_subst_id {N} (Γ : ctx (T N)) : (Γ {{ identity }} = Γ)%ctx.
Proof. unfold ctx_subst; rewrite <- (cmap_id Γ) at 2; apply cmap_ext, (sl_id _ _ _ L). Qed.

Lemma ctx_subst_comp {N M P} (ρ : adj T M P) (τ : adj T N M) Γ : (Γ {{ τ }} {{ ρ }} = Γ {{ compose ρ τ }})%ctx.
Proof. unfold ctx_subst; rewrite cmap_cmap; apply cmap_ext, (sl_comp _ _ _ L). Qed.

(** Two substitutions that agree on every value present: the equation
    on values is what [names] shows. *)
Lemma ctx_subst_ext {N M} (ρ : adj T N M) (g : T N -> T M) (Γ : ctx (T N)) :
  (forall A, subst ρ A = g A) -> (Γ {{ ρ }} = cmap g Γ)%ctx.
Proof. apply cmap_ext. Qed.

End CtxSubst.
