(** * Unordered contexts

    A context assigns values (types, say) to named variables: [ctx V] is a
    [vmap] with [option V] entries ([VMap.v]), built with [∅],
    [Γ & x ~ A] and the empty binding [Γ & x], a variable with no value,
    and looked up by shifted name, [Γ ∋ v ~ A].  It binds
    labelled variables only.  Contexts that agree at every variable are
    equal, so entries for different labels commute ([ctx_cons_comm]).

    The one primitive property is [All Γ Q], [Q] at every entry.  A
    relation between contexts is an instance: [σ ∷ Γ ⇒[ P ] Δ] says that
    every variable of [Γ] goes, under the adjustment [σ], to something
    [P] accepts against [Δ] at its value: a variable of [Δ] with the same
    value ([is_var]), or a term of the user's judgement.  The lemmas below
    hold for any [P]: the identity, going under a binder, weakening, a
    singleton substitution, and an empty binding in the source. *)

From Stdlib Require Import List String Bool StrictProp Arith Lia PArith.
From ShiftedNames.Core Require Import Label Var Adjustment Laws Scoped Indexed VMap NamesLaws.
Import ListNotations.

Abbreviation ctx V := (vmap (option V)).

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

(** [Γ & x]: an empty binding for [x], a variable with no value.  It
    shifts the variables on [x] as an entry does, and has none at
    [x⁰]. *)
Definition ctx_skip Γ (x : label) : ctx V := vcons Γ x None.

Lemma has_skip_here {N} Γ x A : ~ has (N:=N) (ctx_skip Γ x) (fvar x 0) A.
Proof. unfold has, vat, ctx_skip; cbn [var_raw fvar]; rewrite vget_vcons, String.eqb_refl; discriminate. Qed.

Lemma has_skip_shift {N} Γ x (v : var N) B : has Γ v B -> has (ctx_skip Γ x) (vshift_free x v) B.
Proof.
  destruct v as [[[y|] i] Hv]; unfold has, vat, ctx_skip; cbn [var_raw]; [|discriminate].
  unfold vshift_free, shift_rvar; cbn [var_raw v_label v_index label_eqb].
  intros H; destruct (String.eqb_spec x y) as [->|Hne]; cbn [andb Nat.leb].
  - rewrite vget_vcons, String.eqb_refl; exact H.
  - rewrite vget_vcons, (proj2 (String.eqb_neq _ _) Hne); exact H.
Qed.

Lemma has_skip_cases {N} Γ x (v : var N) B :
  has (ctx_skip Γ x) v B -> exists v', v = vshift_free x v' /\ has Γ v' B.
Proof.
  destruct v as [[[y|] i] Hv]; unfold has, vat, ctx_skip; cbn [var_raw]; [|discriminate].
  rewrite vget_vcons; destruct (String.eqb_spec x y) as [<-|Hne].
  - destruct i as [|i]; intros H; [discriminate|].
    exists (mk_var (mk_rvar (Some x) i) stt); split; [|exact H].
    apply var_eq; unfold vshift_free, shift_rvar; cbn; rewrite String.eqb_refl; reflexivity.
  - intros H; exists (mk_var (mk_rvar (Some y) i) Hv); split; [|exact H].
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

Theorem All_skip Γ x (Q : var 0 -> V -> Prop) :
  All (ctx_skip Γ x) Q <-> All Γ (fun v B => Q (vshift_free x v) B).
Proof.
  split.
  - intros H v B Hv; apply H, has_skip_shift, Hv.
  - intros H v B Hv; destruct (has_skip_cases Γ x v B Hv) as [v' [-> Hv']]; apply H, Hv'.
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
Notation "Γ & x ~ a" := (ctx_cons Γ x a) (at level 50, x at next level, left associativity) : ctx_scope.
Notation "Γ & x" := (ctx_skip Γ x) (at level 50, left associativity) : ctx_scope.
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

Lemma cmap_skip g Γ x : cmap g (Γ & x) = (cmap g Γ & x)%ctx.
Proof.
  apply vmap_ext; intros y i; unfold cmap, ctx_skip; rewrite vget_vmapf, !vget_vcons by reflexivity.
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

Lemma apply_var_weaken_bound {N} (v : var N) : apply_var (⟦ \ · as _ ⟧ : adj T N (S N)) v = Rename (vshift_bound v).
Proof.
  apply apply_var_rename; change (adj_raw (⟦ \ · as _ ⟧ : adj T N (S N))) with (rpush_outer None (@ridentity (sigT T))).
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

(** Contracting [x] into [w] undoes the weakening past [x]. *)
Lemma apply_var_contract_shift {N} x (w : var N) (v : var N) : apply_var (⟦ x as w ⟧ : adj T N N) (vshift_free x v) = Rename v.
Proof.
  replace (⟦ x as w ⟧ : adj T N N) with (in_free x (Rename w) (@identity T N)) by (apply adj_eq; reflexivity).
  rewrite apply_var_in_free_shift; apply apply_var_identity.
Qed.

Lemma apply_var_compose_weaken x σ (v : var 0) :
  apply_var (compose σ ⟦ \ x as _ ⟧) v = apply_var σ (vshift_free x v).
Proof.
  apply apply_var_of; unfold apply; change (⟦ \ x as _ ⟧ : adj T 0 0) with (out_free x (@identity T 0)).
  cbn [adj_raw compose out_free identity]; rewrite rapply_compose, rapply_push_outer, rapply_identity.
  change (shift_rvar (mk_rvar (Some x) 0) (var_raw v)) with (var_raw (vshift_free x v)).
  fold (apply σ (vshift_free x v)); rewrite to_target_apply_var; reflexivity.
Qed.

(** A composition at a variable the first renames. *)
Lemma apply_var_compose_rename {N M K} (a : adj T M K) (b : adj T N M) (v : var N) (w : var M) :
  apply_var b v = Rename w -> apply_var (compose a b) v = apply_var a w.
Proof.
  intros E; apply apply_var_of; unfold apply; cbn [adj_raw compose]; rewrite rapply_compose.
  fold (apply b v); rewrite <- (to_target_apply_var b v), E; cbn [to_target rtarget_result].
  fold (apply a w); rewrite to_target_apply_var; reflexivity.
Qed.

(** Contracting [x] after weakening past it is the identity. *)
Lemma compose_contract_weaken x (w : var 0) : compose (⟦ x as w ⟧ : adj T 0 0) ⟦ \ x as _ ⟧ = identity.
Proof.
  apply extensionality; intros v; rewrite <- !to_target_apply_var.
  rewrite apply_var_compose_weaken, apply_var_contract_shift, apply_var_identity; reflexivity.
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
Definition is_var {T : nat -> Type} {tv : forall K, var K -> T K} {Sb : Subst T tv} {V : Type} (Δ : ctx V) (t : T 0) (A : V) : Prop :=
  exists w, t = tv 0 w /\ has Δ w A.

(** [P] is stable under weakening by an entry. *)
Definition wk_stable {T : nat -> Type} {tv : forall K, var K -> T K} {Sb : Subst T tv} {V : Type} (P : ctx V -> T 0 -> V -> Prop) : Prop :=
  forall Δ t A y B, P Δ t A -> P (ctx_cons Δ y B) (subst ⟦ \ y as _ ⟧ t) A.

Section Relations.

Context {T : nat -> Type} {tv : forall K, var K -> T K} {Sb : Subst T tv} {V : Type}.

Local Abbreviation L := (@subst_law T tv Sb).

Implicit Types (Γ Δ : ctx V) (A B : V) (σ : adj T 0 0) (P : ctx V -> T 0 -> V -> Prop).

(** A variable substituted is read off where the adjustment sends it. *)
Lemma sub_tv_same {N M} (a a' : adj T N M) v v' :
  apply_var a v = apply_var a' v' -> subst a (tv N v) = subst a' (tv N v').
Proof. intros E; rewrite !(sl_var _ _ _ L); unfold Indexed.eval; rewrite E; reflexivity. Qed.

Lemma sub_tv_rename {N M} (a : adj T N M) v w : apply_var a v = Rename w -> subst a (tv N v) = tv M w.
Proof. intros E; rewrite (sl_var _ _ _ L); unfold Indexed.eval; rewrite E; reflexivity. Qed.

Lemma sub_tv_bind {N M K} (a : adj T N M) v (u : T K) ρ : apply_var a v = Bind u ρ -> subst a (tv N v) = subst ρ u.
Proof. intros E; rewrite (sl_var _ _ _ L); unfold Indexed.eval; rewrite E; reflexivity. Qed.

(** A variable shifted past a label, or past [·], is the variable
    weakened; [names] reads one so ([SingleNames.var_laws]). *)
Lemma tv_shift_free {N} x (v : var N) : tv N (vshift_free x v) = subst ⟦ \ x as _ ⟧ (tv N v).
Proof. symmetry; apply sub_tv_rename, apply_var_weaken. Qed.

Lemma tv_shift_bound {N} (v : var N) : tv (S N) (vshift_bound v) = subst ⟦ \ · as _ ⟧ (tv N v).
Proof. symmetry; apply sub_tv_rename, apply_var_weaken_bound. Qed.

Lemma is_var_wk : wk_stable (Sb := Sb) (V := V) is_var.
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

Corollary is_var_id Γ : crel (Sb := Sb) is_var identity Γ Γ.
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

Corollary is_var_under σ Γ Δ x y A :
  crel (Sb := Sb) is_var σ Γ Δ -> crel (Sb := Sb) is_var ⟦ x | Γ \ y | Γ[σ] ⟧ (ctx_cons Γ x A) (ctx_cons Δ y A).
Proof. apply crel_under; [exists (fvar y 0); split; [reflexivity|apply has_here]|apply is_var_wk]. Qed.

Corollary is_var_weaken σ Γ Δ y B :
  crel (Sb := Sb) is_var σ Γ Δ -> crel (Sb := Sb) is_var ⟦ | Γ \ y as _ | Γ[σ] ⟧ Γ (ctx_cons Δ y B).
Proof. apply crel_weaken, is_var_wk. Qed.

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
    F's [ctx_subst ρ Γ] under a type binder), with a map [f] of the terms
    ([subst_on ρ t]) taking [P]'s judgements to [Q]'s, and an adjustment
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

(** An empty binding in the source holds nothing: [σ] relates it
    exactly when [σ] past it relates the rest. *)
Theorem crel_skip_iff P σ Γ Δ x :
  crel (Sb := Sb) P σ (ctx_skip Γ x) Δ <-> crel (Sb := Sb) P (compose σ ⟦ \ x as _ ⟧) Γ Δ.
Proof.
  unfold crel; rewrite All_skip; split; intros H v B Hv;
    [rewrite (sub_tv_same _ σ v (vshift_free x v)) by apply apply_var_compose_weaken
    |rewrite (sub_tv_same _ (compose σ ⟦ \ x as _ ⟧) _ v) by (symmetry; apply apply_var_compose_weaken)];
    apply H, Hv.
Qed.

Theorem crel_skip_intro P σ Γ Δ x :
  crel (Sb := Sb) P (compose σ ⟦ \ x as _ ⟧) Γ Δ -> crel (Sb := Sb) P σ (ctx_skip Γ x) Δ.
Proof. apply crel_skip_iff. Qed.

Theorem crel_empty P σ Δ : crel (Sb := Sb) P σ ctx_empty Δ.
Proof. apply All_empty. Qed.

(** The goal for an entry, marked so that [names] knows it after its
    pass; [crel_cons_intro] with the mark. *)
Definition entry (Q : Prop) : Prop := Q.

Theorem crel_cons_entry P σ Γ Δ x A :
  entry (P Δ (subst σ (tv 0 (fvar x 0))) A) -> crel (Sb := Sb) P (compose σ ⟦ \ x as _ ⟧) Γ Δ ->
  crel (Sb := Sb) P σ (ctx_cons Γ x A) Δ.
Proof. apply crel_cons_intro. Qed.

Lemma crel_eq P σ σ' Γ Δ : σ = σ' -> crel (Sb := Sb) P σ' Γ Δ -> crel (Sb := Sb) P σ Γ Δ.
Proof. intros ->; exact (fun H => H). Qed.

(** An entry from a relation at its variable. *)
Lemma crel_at P σ Γ Δ v A t : crel (Sb := Sb) P σ Γ Δ -> has Γ v A -> t = subst σ (tv 0 v) -> P Δ t A.
Proof. intros H Hv ->; apply H, Hv. Qed.

End Relations.

(** ** Variables to variables

    [vrel σ Γ Δ]: [σ] renames each entry of [Γ] to an entry of [Δ] with
    the same value.  It asks nothing of the family, which has no terms
    for a renaming ([Renaming.v]'s [r ∷ Γ ⇒ Δ] is it at a renaming's
    adjustment).  An entry's goal is [vhas Δ (apply_var σ v) A], which
    [names] makes ([apply_var] to [Rename w]) and then looks up
    ([vhas_rename]). *)

Section VRel.

Context {T : nat -> Type} {V : Type}.

Implicit Types (Γ Δ : ctx V) (A B : V) (σ : adj T 0 0).

Definition vhas Δ (t : target T 0) A : Prop :=
  match t with Rename w => has Δ w A | Bind _ _ => False end.

Definition vrel σ Γ Δ : Prop := All Γ (fun v A => vhas Δ (apply_var σ v) A).

#[local] Transparent identity out_free in_free cform cform_id.

Lemma vhas_rename Δ w A : has Δ w A -> vhas Δ (Rename w) A.
Proof. exact (fun H => H). Qed.

Lemma vrel_eq σ σ' Γ Δ : σ = σ' -> vrel σ' Γ Δ -> vrel σ Γ Δ.
Proof. intros ->; exact (fun H => H). Qed.

Lemma vrel_empty σ Δ : vrel σ ctx_empty Δ.
Proof. apply All_empty. Qed.

(** An entry, and the rest past it. *)
Theorem vrel_cons_entry σ Γ Δ x A :
  entry (vhas Δ (apply_var σ (fvar x 0)) A) -> vrel (compose σ ⟦ \ x as _ ⟧) Γ Δ -> vrel σ (ctx_cons Γ x A) Δ.
Proof. intros H0 H; apply All_cons; split; [exact H0|intros v B Hv; rewrite <- apply_var_compose_weaken; apply H, Hv]. Qed.

Theorem vrel_skip_intro σ Γ Δ x : vrel (compose σ ⟦ \ x as _ ⟧) Γ Δ -> vrel σ (ctx_skip Γ x) Δ.
Proof. intros H; apply All_skip; intros v B Hv; rewrite <- apply_var_compose_weaken; apply H, Hv. Qed.

Lemma vrel_id Γ : vrel identity Γ Γ.
Proof. intros v A Hv; rewrite apply_var_identity; exact Hv. Qed.

(** Weakened past an entry or an empty binding the target adds. *)
Lemma vrel_wk_gen σ Γ Δ Δ' y : (forall (w : var 0) A, has Δ w A -> has Δ' (vshift_free y w) A) ->
  vrel σ Γ Δ -> vrel (compose ⟦ \ y as _ ⟧ σ) Γ Δ'.
Proof.
  intros Hs H v A Hv; specialize (H v A Hv); unfold vhas in *.
  destruct (apply_var σ v) as [w|] eqn:E; [|contradiction].
  rewrite (apply_var_compose_rename _ _ _ _ E), apply_var_weaken; apply Hs, H.
Qed.

Lemma vrel_wk σ Γ Δ y B : vrel σ Γ Δ -> vrel (compose ⟦ \ y as _ ⟧ σ) Γ (ctx_cons Δ y B).
Proof. apply vrel_wk_gen; intros; apply has_shift; assumption. Qed.

Lemma vrel_wk_skip σ Γ Δ y : vrel σ Γ Δ -> vrel (compose ⟦ \ y as _ ⟧ σ) Γ (ctx_skip Δ y).
Proof. apply vrel_wk_gen; intros; apply has_skip_shift; assumption. Qed.

Lemma vrel_wk_id Γ Δ y B : vrel identity Γ Δ -> vrel ⟦ \ y as _ ⟧ Γ (ctx_cons Δ y B).
Proof. intros H; pose proof (vrel_wk _ Γ Δ y B H) as H'; rewrite compose_identity_r in H'; exact H'. Qed.

Lemma vrel_wk_skip_id Γ Δ y : vrel identity Γ Δ -> vrel ⟦ \ y as _ ⟧ Γ (ctx_skip Δ y).
Proof. intros H; pose proof (vrel_wk_skip _ Γ Δ y H) as H'; rewrite compose_identity_r in H'; exact H'. Qed.

(** Under a binder both add, the values equal. *)
Lemma vrel_lift σ Γ Δ x y A B :
  B = A -> vrel σ Γ Δ -> vrel ⟦ x | Γ \ y | Γ[σ] ⟧ (ctx_cons Γ x A) (ctx_cons Δ y B).
Proof.
  intros -> H; change ⟦ x | Γ \ y | Γ[σ] ⟧ with (in_free x (Rename (fvar y 0)) (out_free y σ)).
  apply All_cons; split; [rewrite apply_var_in_free_here; apply has_here|].
  intros v B Hv; rewrite apply_var_in_free_shift, out_free_compose; exact (vrel_wk σ Γ Δ y A H v B Hv).
Qed.

(** Contracting an empty binding away, and forgetting an entry's value. *)
Lemma vrel_contract_skip Δ y (w : var 0) : vrel ⟦ y as w ⟧ (ctx_skip Δ y) Δ.
Proof.
  intros v A Hv; destruct (has_skip_cases Δ y v A Hv) as [v' [-> Hv']].
  rewrite apply_var_contract_shift; exact Hv'.
Qed.

Lemma vrel_forget Δ y B : vrel identity (ctx_skip Δ y) (ctx_cons Δ y B).
Proof.
  intros v A Hv; destruct (has_skip_cases Δ y v A Hv) as [v' [-> Hv']].
  rewrite apply_var_identity; apply has_shift, Hv'.
Qed.

End VRel.

(** ** Along substitutions

    [stable_along J P J']: a judgement [J], substituted along a
    [P]-substitution, holds in [J'].  With [J' = J] it is the renaming
    lemma for [J] when [P] is [is_var], and the substitution lemma when
    [P] is [J]'s own typing.  A judgement's kit (in [Renaming.v]) asks
    for the variable rule and stability along renamings, which the
    renaming lemma gives; the substitution lemma comes after, and
    composition after that ([crel_comp]). *)
Section Along.

Context {T : nat -> Type} {tv : forall K, var K -> T K} {Sb : Subst T tv} {V : Type}.

Local Abbreviation L := (@subst_law T tv Sb).

Definition stable_along (J : ctx V -> T 0 -> V -> Prop) (P : ctx V -> T 0 -> V -> Prop) (J' : ctx V -> T 0 -> V -> Prop) : Prop :=
  forall Γ t A, J Γ t A -> forall σ Δ, crel P σ Γ Δ -> J' Δ (subst σ t) A.

(** A variable's judgement along any substitution is that substitution's. *)
Lemma is_var_along P : stable_along is_var P P.
Proof. intros Γ t A [w [-> Hw]] σ Δ H; apply H, Hw. Qed.

(** Composition: [σ] then [τ], given [P]'s judgements along [Q]-substitutions. *)
Theorem crel_comp P Q R σ τ Γ Δ Θ :
  stable_along P Q R -> crel P σ Γ Δ -> crel Q τ Δ Θ -> crel R (compose τ σ) Γ Θ.
Proof. intros Hs H1 H2 v A Hv; rewrite <- (sl_comp _ _ _ L); exact (Hs _ _ _ (H1 v A Hv) τ Θ H2). Qed.

(** Splitting over an entry is an equivalence. *)
Theorem crel_cons_iff (P : ctx V -> T 0 -> V -> Prop) σ Γ Δ x A :
  crel P σ (ctx_cons Γ x A) Δ <->
  P Δ (subst σ (tv 0 (fvar x 0))) A /\ crel P (compose σ ⟦ \ x as _ ⟧) Γ Δ.
Proof.
  split; [|intros [H0 H]; apply crel_cons_intro; assumption].
  intros H; split; [apply H, has_here|].
  intros v B Hv; rewrite <- (sub_tv_same σ (compose σ ⟦ \ x as _ ⟧) (vshift_free x v) v)
    by (symmetry; apply apply_var_compose_weaken).
  apply H, has_shift, Hv.
Qed.

End Along.

Notation "σ ∷ Γ ⇒[ P ] Δ" := (crel P σ Γ Δ)
  (at level 70, Γ at next level, P at level 200, Δ at next level, format "σ  ∷  Γ  ⇒[ P ]  Δ").

(** ** Substituting the values

    A context whose values are terms of a sort with a [Subst] instance
    (System F's term contexts, of types) is substituted value by value:
    [ctx_subst ρ Γ], keys unchanged. *)

Definition ctx_subst {T : nat -> Type} {tv : forall K, var K -> T K} {Sb : Subst T tv} {N M}
  (ρ : adj T N M) (Γ : ctx (T N)) : ctx (T M) := cmap (subst ρ) Γ.

#[global] Arguments ctx_subst : simpl never.


Section CtxSubst.

Context {T : nat -> Type} {tv : forall K, var K -> T K} {Sb : Subst T tv}.

Local Abbreviation L := (@subst_law T tv Sb).

Lemma has_ctx_subst {N M K} (ρ : adj T N M) Γ (v : var K) A : has Γ v A -> has (ctx_subst ρ Γ) v (subst ρ A).
Proof. apply has_cmap. Qed.

Lemma ctx_subst_empty {N M} (ρ : adj T N M) : (ctx_subst ρ ∅ = ∅)%ctx.
Proof. apply cmap_empty. Qed.

Lemma ctx_subst_cons {N M} (ρ : adj T N M) Γ x A : (ctx_subst ρ (Γ & x ~ A) = ctx_subst ρ Γ & x ~ subst ρ A)%ctx.
Proof. apply cmap_cons. Qed.

Lemma ctx_subst_skip {N M} (ρ : adj T N M) Γ x : (ctx_subst ρ (Γ & x) = ctx_subst ρ Γ & x)%ctx.
Proof. apply cmap_skip. Qed.

Lemma ctx_subst_id {N} (Γ : ctx (T N)) : (ctx_subst identity Γ = Γ)%ctx.
Proof. unfold ctx_subst; rewrite <- (cmap_id Γ) at 2; apply cmap_ext, (sl_id _ _ _ L). Qed.

Lemma ctx_subst_comp {N M P} (ρ : adj T M P) (τ : adj T N M) Γ : (ctx_subst ρ (ctx_subst τ Γ) = ctx_subst (compose ρ τ) Γ)%ctx.
Proof. unfold ctx_subst; rewrite cmap_cmap; apply cmap_ext, (sl_comp _ _ _ L). Qed.

(** Two substitutions that agree on every value present: the equation
    on values is what [names] shows. *)
Lemma ctx_subst_ext {N M} (ρ : adj T N M) (g : T N -> T M) (Γ : ctx (T N)) :
  (forall A, subst ρ A = g A) -> (ctx_subst ρ Γ = cmap g Γ)%ctx.
Proof. apply cmap_ext. Qed.

End CtxSubst.
