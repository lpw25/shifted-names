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
From ShiftedNames.Core Require Import Label Var Adjustment Laws Scoped Indexed VMap.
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

(** ** Relations along adjustments *)

Section Relations.

Context {T : nat -> Type} {V : Type}.

Implicit Types (Γ Δ : ctx V) (A B : V) (σ : adj T 0 0).

(** [σ ∷ Γ ⇒[ P ] Δ]: [P] accepts where [σ] sends each variable of [Γ],
    against [Δ] at its value. *)
Definition crel (P : ctx V -> target T 0 -> V -> Prop) σ Γ Δ : Prop :=
  All Γ (fun v A => P Δ (apply_var σ v) A).

(** The renaming judgement: a variable of [Δ] with the value. *)
Definition ren Δ (t : target T 0) A : Prop := exists w, t = Rename w /\ has Δ w A.

(** A target, seen past a new innermost [y]. *)
Definition tout {M} (y : label) (t : target T M) : target T M :=
  match t with Rename w => Rename (vshift_free y w) | Bind u ρ => Bind u ⟦ | Γ \ y as _ | Γ[ρ] ⟧ end.

(** [P] is stable under weakening by an entry. *)
Definition wk_stable (P : ctx V -> target T 0 -> V -> Prop) : Prop :=
  forall Δ t A y B, P Δ t A -> P (ctx_cons Δ y B) (tout y t) A.

Lemma ren_wk : wk_stable ren.
Proof. intros Δ t A y B [w [-> Hw]]; exists (vshift_free y w); split; [reflexivity|apply has_shift, Hw]. Qed.

Lemma crel_impl (P Q : ctx V -> target T 0 -> V -> Prop) σ Γ Δ :
  crel P σ Γ Δ -> (forall t A, P Δ t A -> Q Δ t A) -> crel Q σ Γ Δ.
Proof. intros H1 H2; apply (All_impl _ _ _ H1); intros v A; apply H2. Qed.

#[local] Transparent identity out_free in_free cform cform_id.

(** *** What some adjustments do *)

Lemma apply_var_identity {N} (v : var N) : apply_var (@identity T N) v = Rename v.
Proof. apply apply_var_rename; cbn [adj_raw identity]; apply rapply_identity. Qed.

Lemma apply_var_out_free {N M} y (σ : adj T N M) v : apply_var (out_free y σ) v = tout y (apply_var σ v).
Proof.
  apply apply_var_of; unfold apply; cbn [adj_raw out_free]; rewrite rapply_push_outer.
  fold (apply σ v); rewrite <- to_target_apply_var; destruct (apply_var σ v); reflexivity.
Qed.

Lemma apply_var_weaken {N} x (v : var N) : apply_var (⟦ \ x as _ ⟧ : adj T N N) v = Rename (vshift_free x v).
Proof.
  change (⟦ \ x as _ ⟧ : adj T N N) with (out_free x (@identity T N)).
  rewrite apply_var_out_free, apply_var_identity; reflexivity.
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

(** *** The lemmas *)

Theorem crel_id (P : ctx V -> target T 0 -> V -> Prop) Γ :
  (forall v A, has Γ v A -> P Γ (Rename v) A) -> crel P identity Γ Γ.
Proof. intros H v A Hv; rewrite apply_var_identity; apply H, Hv. Qed.

Corollary ren_id Γ : crel ren identity Γ Γ.
Proof. apply crel_id; intros v A H; exists v; split; [reflexivity|exact H]. Qed.

(** Weakening the target by a new innermost [y]. *)
Theorem crel_weaken (P : ctx V -> target T 0 -> V -> Prop) σ Γ Δ y B :
  wk_stable P -> crel P σ Γ Δ -> crel P ⟦ | Γ \ y as _ | Γ[σ] ⟧ Γ (ctx_cons Δ y B).
Proof.
  intros Hw H v A Hv; change ⟦ | Γ \ y as _ | Γ[σ] ⟧ with (out_free y σ).
  rewrite apply_var_out_free; apply Hw, H, Hv.
Qed.

(** Going under a binder, [x] in the source and [y] in the target. *)
Theorem crel_under (P : ctx V -> target T 0 -> V -> Prop) σ Γ Δ x y A :
  P (ctx_cons Δ y A) (Rename (fvar y 0)) A -> wk_stable P ->
  crel P σ Γ Δ -> crel P ⟦ x | Γ \ y | Γ[σ] ⟧ (ctx_cons Γ x A) (ctx_cons Δ y A).
Proof.
  intros H0 Hw H; change ⟦ x | Γ \ y | Γ[σ] ⟧ with (in_free x (Rename (fvar y 0)) (out_free y σ)).
  apply All_cons; split.
  - rewrite apply_var_in_free_here; exact H0.
  - intros v B Hv; rewrite apply_var_in_free_shift, apply_var_out_free; apply Hw, H, Hv.
Qed.

Corollary ren_under σ Γ Δ x y A :
  crel ren σ Γ Δ -> crel ren ⟦ x | Γ \ y | Γ[σ] ⟧ (ctx_cons Γ x A) (ctx_cons Δ y A).
Proof. apply crel_under; [exists (fvar y 0); split; [reflexivity|apply has_here]|apply ren_wk]. Qed.

Corollary ren_weaken σ Γ Δ y B : crel ren σ Γ Δ -> crel ren ⟦ | Γ \ y as _ | Γ[σ] ⟧ Γ (ctx_cons Δ y B).
Proof. apply crel_weaken, ren_wk. Qed.

(** A singleton substitution. *)
Theorem crel_single (P : ctx V -> target T 0 -> V -> Prop) Γ x A (u : T 0) :
  P Γ (Bind u identity) A -> (forall v B, has Γ v B -> P Γ (Rename v) B) ->
  crel P ⟦ x := u ⟧ (ctx_cons Γ x A) Γ.
Proof.
  intros H0 H; change (⟦ x := u ⟧ : adj T 0 0) with (in_free x (Bind u identity) (@identity T 0)).
  apply All_cons; split.
  - rewrite apply_var_in_free_here; exact H0.
  - intros v B Hv; rewrite apply_var_in_free_shift, apply_var_identity; apply H, Hv.
Qed.

(** *** Splitting over entries, for [names] *)

Lemma apply_var_compose_weaken x σ (v : var 0) :
  apply_var (compose σ ⟦ \ x as _ ⟧) v = apply_var σ (vshift_free x v).
Proof.
  apply apply_var_of; unfold apply; change (⟦ \ x as _ ⟧ : adj T 0 0) with (out_free x (@identity T 0)).
  cbn [adj_raw compose out_free identity]; rewrite rapply_compose, rapply_push_outer, rapply_identity.
  change (shift_rvar (mk_rvar (Some x) 0) (var_raw v)) with (var_raw (vshift_free x v)).
  fold (apply σ (vshift_free x v)); rewrite to_target_apply_var; reflexivity.
Qed.

Theorem crel_cons_intro (P : ctx V -> target T 0 -> V -> Prop) σ Γ Δ x A :
  P Δ (apply_var σ (fvar x 0)) A -> crel P (compose σ ⟦ \ x as _ ⟧) Γ Δ -> crel P σ (ctx_cons Γ x A) Δ.
Proof.
  intros H0 H; apply All_cons; split; [exact H0|].
  intros v B Hv; rewrite <- apply_var_compose_weaken; apply H, Hv.
Qed.

Theorem crel_empty (P : ctx V -> target T 0 -> V -> Prop) σ Δ : crel P σ ctx_empty Δ.
Proof. apply All_empty. Qed.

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

(** Transport and the renaming relation say the same, for a [σ] that
    renames every entry. *)
Theorem incl_ctrans σ Γ Δ : cinj σ Γ -> All Γ (fun v _ => exists w, apply_var σ v = Rename w) ->
  incl (ctrans σ Γ) Δ <-> crel ren σ Γ Δ.
Proof.
  intros Hi Hr; split.
  - intros H v A Hv; destruct (Hr v A Hv) as [w E]; exists w; split; [exact E|].
    apply H, has_ctrans; [exact Hi|exists v; split; assumption].
  - intros H w A Hw; apply has_ctrans in Hw as [v [Hv Ev]]; [|exact Hi].
    destruct (H v A Hv) as [w' [E Hw']]; rewrite Ev in E; injection E as ->; exact Hw'.
Qed.

End Relations.

Notation "σ ∷ Γ ⇒[ P ] Δ" := (crel P σ Γ Δ)
  (at level 70, Γ at next level, P at level 200, Δ at next level, format "σ  ∷  Γ  ⇒[ P ]  Δ").
Notation "σ ▹ Γ" := (ctrans σ Γ) (at level 45, right associativity) : ctx_scope.
