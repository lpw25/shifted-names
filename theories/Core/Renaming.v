(** * Renamings

    [renaming N M] is the type of injective renamings from [N] bound
    variables to [M]: adjustments that send every variable to a variable,
    and no two to the same one.  They are built from

    - the identity [rn_id];
    - weakening by a name [rn_weaken x], [⟦ \ x as _ ⟧], and by the bound
      label [rn_weaken_bound], [⟦ \ · as _ ⟧];
    - opening [rn_open x], [⟦ · \ x ⟧], and closing [rn_close x],
      [⟦ x \ · ⟧];
    - renaming one name to another [rn_rename x y], [⟦ x \ y ⟧];
    - going under a binder, bound or named: [rn_lift r], [⟦ · | r ⟧], and
      [rn_lift_free x r], [⟦ x | r ⟧];
    - and composition [rn_compose r s], [r] after [s].

    Contraction ([⟦ x as y ⟧]) is not one, nor is a substitution.

    A renaming is an adjustment over the family with no terms ([noterm])
    with a left inverse, kept in [SProp]: two renamings are equal when
    their adjustments are ([rn_ext]).  [to_adj] makes one an adjustment of
    any family, and [rename] and [rename_on] apply one through the
    family's [Subst] and [SubstOn] instances.  Injectivity: [rn_var r v]
    is where [r] sends [v] ([apply_var_to_adj]), and [rn_var_inj].
    [crename r Γ] renames the keys of a context ([has_crename]).

    [names] reads renamings by their equations ([rn_adj_*] and
    [to_adj_*]), as the adjustments they stand for, an equation between
    renamings as one between their adjustments, and a look-up in a
    renamed context at a renamed variable as one in the context.  A
    renaming that is not built from the operations above is an atom. *)

From Stdlib Require Import String StrictProp List Bool Arith.
From ShiftedNames.Core Require Import Label Var Adjustment Laws Scoped Indexed GPMap NamesLaws VMap Context SingleNames.

(** The family with no terms. *)
Definition noterm (K : nat) : Type := Empty_set.

Record renaming (N M : nat) : Type := mk_renaming {
  rn_adj : adj noterm N M;
  rn_inv : Squash {b : adj noterm M N | compose b rn_adj = identity} }.

Arguments mk_renaming {N M} _ _.
Arguments rn_adj {N M} _.
Arguments rn_inv {N M} _.

Theorem rn_ext {N M} (r s : renaming N M) : rn_adj r = rn_adj s -> r = s.
Proof. destruct r, s; cbn [rn_adj]; intros ->; reflexivity. Qed.

(** ** The operations *)

Section Inverses.

Context {N M K : nat}.

Lemma inv_id : compose (@identity noterm N) identity = identity.
Proof. names; reflexivity. Qed.

Lemma inv_weaken x : compose (⟦ x as (fvar x 0) ⟧ : adj noterm N N) ⟦ \ x as _ ⟧ = identity.
Proof. names; reflexivity. Qed.

Lemma inv_weaken_bound : compose (⟦ · as vdummy ⟧ : adj noterm (S N) N) ⟦ \ · as _ ⟧ = identity.
Proof. names; reflexivity. Qed.

Lemma inv_open x : compose (⟦ x \ · ⟧ : adj noterm N (S N)) ⟦ · \ x ⟧ = identity.
Proof. names; reflexivity. Qed.

Lemma inv_close x : compose (⟦ · \ x ⟧ : adj noterm (S N) N) ⟦ x \ · ⟧ = identity.
Proof. names; reflexivity. Qed.

Lemma inv_rename x y : compose (⟦ y \ x ⟧ : adj noterm N N) ⟦ x \ y ⟧ = identity.
Proof. names; reflexivity. Qed.

Lemma inv_lift (a : adj noterm N M) b : compose b a = identity -> compose ⟦ · | b ⟧ ⟦ · | a ⟧ = identity.
Proof. intros H; rewrite lift_compose, H; apply lift_identity. Qed.

Lemma lift_free_identity x : ⟦ x | @identity noterm N ⟧ = identity.
Proof. names; reflexivity. Qed.

Lemma inv_lift_free x (a : adj noterm N M) b : compose b a = identity -> compose ⟦ x | b ⟧ ⟦ x | a ⟧ = identity.
Proof. intros H; rewrite lift_free_compose, H; apply lift_free_identity. Qed.

Lemma inv_compose (a : adj noterm M K) (b : adj noterm N M) a' b' :
  compose a' a = identity -> compose b' b = identity -> compose (compose b' a') (compose a b) = identity.
Proof.
  intros Ha Hb; rewrite compose_assoc, <- (compose_assoc b' a' a), Ha, compose_identity_r; exact Hb.
Qed.

End Inverses.

Definition rn_id {N} : renaming N N := mk_renaming identity (squash (exist _ identity inv_id)).

Definition rn_weaken {N} (x : label) : renaming N N :=
  mk_renaming ⟦ \ x as _ ⟧ (squash (exist _ _ (inv_weaken x))).

Definition rn_weaken_bound {N} : renaming N (S N) :=
  mk_renaming ⟦ \ · as _ ⟧ (squash (exist _ _ inv_weaken_bound)).

Definition rn_open {N} (x : label) : renaming (S N) N :=
  mk_renaming ⟦ · \ x ⟧ (squash (exist _ _ (inv_open x))).

Definition rn_close {N} (x : label) : renaming N (S N) :=
  mk_renaming ⟦ x \ · ⟧ (squash (exist _ _ (inv_close x))).

Definition rn_rename {N} (x y : label) : renaming N N :=
  mk_renaming ⟦ x \ y ⟧ (squash (exist _ _ (inv_rename x y))).

Definition rn_lift {N M} (r : renaming N M) : renaming (S N) (S M) :=
  mk_renaming ⟦ · | rn_adj r ⟧
    (match rn_inv r with squash (exist _ b H) => squash (exist _ ⟦ · | b ⟧ (inv_lift _ _ H)) end).

Definition rn_lift_free {N M} (x : label) (r : renaming N M) : renaming N M :=
  mk_renaming ⟦ x | rn_adj r ⟧
    (match rn_inv r with squash (exist _ b H) => squash (exist _ ⟦ x | b ⟧ (inv_lift_free x _ _ H)) end).

Definition rn_compose {N M K} (r : renaming M K) (s : renaming N M) : renaming N K :=
  mk_renaming (compose (rn_adj r) (rn_adj s))
    (match rn_inv r, rn_inv s with
     | squash (exist _ a' Ha), squash (exist _ b' Hb) => squash (exist _ _ (inv_compose _ _ _ _ Ha Hb))
     end).

(** Their adjustments. *)
Lemma rn_adj_id {N} : rn_adj (@rn_id N) = identity.
Proof. reflexivity. Qed.
Lemma rn_adj_weaken {N} x : rn_adj (@rn_weaken N x) = ⟦ \ x as _ ⟧.
Proof. reflexivity. Qed.
Lemma rn_adj_weaken_bound {N} : rn_adj (@rn_weaken_bound N) = ⟦ \ · as _ ⟧.
Proof. reflexivity. Qed.
Lemma rn_adj_open {N} x : rn_adj (@rn_open N x) = ⟦ · \ x ⟧.
Proof. reflexivity. Qed.
Lemma rn_adj_close {N} x : rn_adj (@rn_close N x) = ⟦ x \ · ⟧.
Proof. reflexivity. Qed.
Lemma rn_adj_rename {N} x y : rn_adj (@rn_rename N x y) = ⟦ x \ y ⟧.
Proof. reflexivity. Qed.
Lemma rn_adj_lift {N M} (r : renaming N M) : rn_adj (rn_lift r) = ⟦ · | rn_adj r ⟧.
Proof. reflexivity. Qed.
Lemma rn_adj_lift_free {N M} x (r : renaming N M) : rn_adj (rn_lift_free x r) = ⟦ x | rn_adj r ⟧.
Proof. reflexivity. Qed.
Lemma rn_adj_compose {N M K} (r : renaming M K) (s : renaming N M) :
  rn_adj (rn_compose r s) = compose (rn_adj r) (rn_adj s).
Proof. reflexivity. Qed.

(** ** Injectivity *)

Definition rn_var {N M} (r : renaming N M) (v : var N) : var M :=
  match apply_var (rn_adj r) v with Rename w => w | Bind u _ => match u with end end.

Lemma apply_rn_var {N M} (r : renaming N M) (v : var N) : apply (rn_adj r) v = inl (var_raw (rn_var r v)).
Proof.
  rewrite <- to_target_apply_var; unfold rn_var.
  destruct (apply_var (rn_adj r) v) as [w|K u ρ]; [reflexivity|destruct u].
Qed.

Theorem rn_var_inj {N M} (r : renaming N M) (v w : var N) : rn_var r v = rn_var r w -> v = w.
Proof.
  intros E; destruct (rvar_eqb_spec (var_raw v) (var_raw w)) as [Ev|Ne]; [apply var_eq, Ev|].
  enough sEmpty as [].
  destruct (rn_inv r) as [[b Hb]].
  assert (Hv : forall u, apply (compose b (rn_adj r)) u = inl (var_raw u)).
  { intros u; rewrite Hb; apply rapply_identity. }
  pose proof (Hv v) as H1; pose proof (Hv w) as H2.
  assert (Ec : adj_raw (compose b (rn_adj r)) = rcompose (adj_raw b) (adj_raw (rn_adj r))) by reflexivity.
  unfold apply in H1, H2; rewrite Ec, rapply_compose in H1, H2.
  pose proof (apply_rn_var r v) as Av; pose proof (apply_rn_var r w) as Aw; unfold apply in Av, Aw.
  rewrite Av in H1; rewrite Aw in H2; rewrite E in H1; rewrite H1 in H2.
  injection H2 as H2; destruct (Ne H2).
Qed.

(** ** As adjustments of any family *)

Definition noterm_elim {T : nat -> Type} (K : nat) (u : noterm K) : T K := match u with end.

Definition to_adj {T : nat -> Type} {N M} (r : renaming N M) : adj T N M := pmap (@noterm_elim T) (rn_adj r).

Theorem apply_var_to_adj {T : nat -> Type} {N M} (r : renaming N M) (v : var N) :
  apply_var (to_adj (T := T) r) v = Rename (rn_var r v).
Proof.
  apply apply_var_rename; unfold to_adj.
  assert (Ep : adj_raw (pmap (@noterm_elim T) (rn_adj r)) = rmap (pmapf (@noterm_elim T)) (adj_raw (rn_adj r)))
    by reflexivity.
  rewrite Ep, rapply_rmap.
  pose proof (apply_rn_var r v) as A; unfold apply in A; rewrite A; reflexivity.
Qed.

(** [pmap] on the primitive constructors, and the forms of renamings as
    primitives. *)
Section PMapPrim.

Context {T U : nat -> Type} (h : forall K, T K -> U K).

Lemma pmap_out_free {N M} x (a : adj T N M) : pmap h (out_free x a) = out_free x (pmap h a).
Proof. apply adj_eq; exact (rmap_push_outer _ _ _). Qed.

Lemma pmap_out_bound {N M} (a : adj T N M) : pmap h (out_bound a) = out_bound (pmap h a).
Proof. apply adj_eq; exact (rmap_push_outer _ _ _). Qed.

Lemma pmap_in_free {N M} x (w : var M) (a : adj T N M) : pmap h (in_free x (Rename w) a) = in_free x (Rename w) (pmap h a).
Proof. apply adj_eq; exact (rmap_push_inner _ _ _ _). Qed.

Lemma pmap_in_bound {N M} (w : var M) (a : adj T N M) : pmap h (in_bound (Rename w) a) = in_bound (Rename w) (pmap h a).
Proof. apply adj_eq; exact (rmap_push_inner _ _ _ _). Qed.

Lemma pmap_lift {N M} (a : adj T N M) : pmap h ⟦ · | a ⟧ = ⟦ · | pmap h a ⟧.
Proof. apply adj_eq; exact (rmap_lift _ _ _). Qed.

Lemma pmap_lift_free {N M} x (a : adj T N M) : pmap h ⟦ x | a ⟧ = ⟦ x | pmap h a ⟧.
Proof. apply adj_eq; exact (rmap_lift _ _ _). Qed.

End PMapPrim.

Section Forms.

Context {T : nat -> Type} {N : nat}.

Lemma form_weaken x : (⟦ \ x as _ ⟧ : adj T N N) = out_free x identity.
Proof. apply adj_eq; reflexivity. Qed.

Lemma form_weaken_bound : (⟦ \ · as _ ⟧ : adj T N (S N)) = out_bound identity.
Proof. apply adj_eq; reflexivity. Qed.

Lemma form_open x : (⟦ · \ x ⟧ : adj T (S N) N) = in_bound (Rename (fvar x 0)) (out_free x identity).
Proof. apply adj_eq; reflexivity. Qed.

Lemma form_close x : (⟦ x \ · ⟧ : adj T N (S N)) = in_free x (Rename bvar0) (out_bound identity).
Proof. apply adj_eq; reflexivity. Qed.

Lemma form_rename x y : (⟦ x \ y ⟧ : adj T N N) = in_free x (Rename (fvar y 0)) (out_free y identity).
Proof. apply adj_eq; reflexivity. Qed.

End Forms.

Section ToAdj.

Context {T : nat -> Type}.

Local Ltac prim :=
  rewrite ?form_weaken, ?form_weaken_bound, ?form_open, ?form_close, ?form_rename,
    ?pmap_in_free, ?pmap_in_bound, ?pmap_out_free, ?pmap_out_bound, (pmap_identity (@noterm_elim T)); reflexivity.

Lemma to_adj_id {N} : to_adj (T := T) (@rn_id N) = identity.
Proof. unfold to_adj; rewrite rn_adj_id; apply pmap_identity. Qed.

Lemma to_adj_weaken {N} x : to_adj (T := T) (@rn_weaken N x) = ⟦ \ x as _ ⟧.
Proof. unfold to_adj; rewrite rn_adj_weaken; prim. Qed.

Lemma to_adj_weaken_bound {N} : to_adj (T := T) (@rn_weaken_bound N) = ⟦ \ · as _ ⟧.
Proof. unfold to_adj; rewrite rn_adj_weaken_bound; prim. Qed.

Lemma to_adj_open {N} x : to_adj (T := T) (@rn_open N x) = ⟦ · \ x ⟧.
Proof. unfold to_adj; rewrite rn_adj_open; prim. Qed.

Lemma to_adj_close {N} x : to_adj (T := T) (@rn_close N x) = ⟦ x \ · ⟧.
Proof. unfold to_adj; rewrite rn_adj_close; prim. Qed.

Lemma to_adj_rename {N} x y : to_adj (T := T) (@rn_rename N x y) = ⟦ x \ y ⟧.
Proof. unfold to_adj; rewrite rn_adj_rename; prim. Qed.

Lemma to_adj_lift {N M} (r : renaming N M) : to_adj (T := T) (rn_lift r) = ⟦ · | to_adj r ⟧.
Proof. unfold to_adj; rewrite rn_adj_lift; apply pmap_lift. Qed.

Lemma to_adj_lift_free {N M} x (r : renaming N M) : to_adj (T := T) (rn_lift_free x r) = ⟦ x | to_adj r ⟧.
Proof. unfold to_adj; rewrite rn_adj_lift_free; apply pmap_lift_free. Qed.

Lemma to_adj_compose {N M K} (r : renaming M K) (s : renaming N M) :
  to_adj (T := T) (rn_compose r s) = compose (to_adj r) (to_adj s).
Proof. unfold to_adj; rewrite rn_adj_compose; apply pmap_compose. Qed.

End ToAdj.

(** ** Applying a renaming *)

Definition rename {T tv} {Sb : Subst T tv} {N M} (r : renaming N M) (t : T N) : T M := subst (to_adj r) t.

Definition rename_on {A tvA SA T} {I : @SubstOn A tvA SA T} {N M} (r : renaming N M) (t : T N) : T M :=
  subst_on (to_adj (T := A) r) t.

Lemma rename_def {T tv} {Sb : Subst T tv} {N M} (r : renaming N M) (t : T N) : rename r t = subst (to_adj r) t.
Proof. reflexivity. Qed.

Lemma rename_on_def {A tvA SA T} {I : @SubstOn A tvA SA T} {N M} (r : renaming N M) (t : T N) :
  rename_on r t = subst_on (to_adj (T := A) r) t.
Proof. reflexivity. Qed.

(** A variable goes where the renaming sends it. *)
Lemma rename_var {T tv} {Sb : Subst T tv} {N M} (r : renaming N M) (v : var N) : rename r (tv N v) = tv M (rn_var r v).
Proof.
  unfold rename; rewrite (sl_var _ _ _ (@subst_law T tv Sb)); unfold Indexed.eval; rewrite apply_var_to_adj; reflexivity.
Qed.

#[global] Opaque to_adj rename rename_on.

(** ** Renaming a context

    [crename r Γ] has at [r v] what [Γ] has at [v]: the keys of [Γ]
    moved along the renaming [r], which is injective, so no two entries
    meet. *)

Section CRename.

Context {V : Type}.

(** Where [r] sends the named variable [x⁽ⁱ⁾]: a named variable, as a
    renaming into no bound variables has no other. *)
Definition rn_at (r : renaming 0 0) (x : label) (i : nat) : option (label * nat) :=
  match var_raw (rn_var r (fvar x i)) with mk_rvar (Some y) j => Some (y, j) | mk_rvar None _ => None end.

Definition crename (r : renaming 0 0) (Γ : ctx V) : ctx V := vrename (rn_at r) Γ.

Lemma var0_free (w : var 0) : exists y j, var_raw w = mk_rvar (Some y) j.
Proof. destruct w as [[[y|] j] Hw]; [exists y, j; reflexivity|destruct Hw]. Qed.

Lemma rn_at_var r x i y j : rn_at r x i = Some (y, j) <-> var_raw (rn_var r (fvar x i)) = mk_rvar (Some y) j.
Proof.
  unfold rn_at; destruct (var_raw (rn_var r (fvar x i))) as [[y'|] j']; split; intros H; try discriminate.
  - injection H as -> ->; reflexivity.
  - injection H as -> ->; reflexivity.
Qed.

Lemma rn_at_inj r (Γ : ctx V) : vinj (rn_at r) Γ.
Proof.
  intros x1 i1 x2 i2 [y j] _ _ E1 E2; apply rn_at_var in E1, E2.
  assert (E : rn_var r (fvar x1 i1) = rn_var r (fvar x2 i2)) by (apply var_eq; congruence).
  apply rn_var_inj, (f_equal var_raw) in E; cbn [var_raw fvar] in E; injection E as -> ->; split; reflexivity.
Qed.

Theorem has_crename r (Γ : ctx V) (v : var 0) A : has (crename r Γ) (rn_var r v) A <-> has Γ v A.
Proof.
  destruct (var0_free v) as [x [i Ev]].
  replace v with (@fvar 0 x i) by (apply var_eq; exact (eq_sym Ev)).
  destruct (var0_free (rn_var r (fvar x i))) as [y [j Ew]].
  unfold has, vat, crename; rewrite Ew; cbn [var_raw fvar].
  split.
  - intros H; rewrite (vget_vrename _ _ (rn_at_inj r Γ)) in H.
    destruct (find _ _) as [[[x' i'] a]|] eqn:Ef; [|discriminate].
    apply find_some in Ef as [Hin Hf]; apply In_vsupport in Hin as [Ea Ha].
    destruct (rn_at r x' i') as [[y' j']|] eqn:Er; [|discriminate].
    apply andb_true_iff in Hf as [Hy Hj]; apply String.eqb_eq in Hy; apply Nat.eqb_eq in Hj; subst y' j'.
    apply rn_at_var in Er.
    assert (E : rn_var r (fvar x' i') = rn_var r (fvar x i)) by (apply var_eq; congruence).
    apply rn_var_inj, (f_equal var_raw) in E; cbn [var_raw fvar] in E; injection E as -> ->; congruence.
  - intros H; rewrite (vget_vrename_hit _ _ (rn_at_inj r Γ) x i y j); [exact H|rewrite H; discriminate|].
    apply rn_at_var, Ew.
Qed.

Theorem has_crename_inv r (Γ : ctx V) (w : var 0) A : has (crename r Γ) w A -> exists v, w = rn_var r v /\ has Γ v A.
Proof.
  destruct (var0_free w) as [y [j Ew]].
  unfold has, vat, crename; rewrite Ew; intros H.
  rewrite (vget_vrename _ _ (rn_at_inj r Γ)) in H.
  destruct (find _ _) as [[[x i] a]|] eqn:Ef; [|discriminate].
  apply find_some in Ef as [Hin Hf]; apply In_vsupport in Hin as [Ea Ha].
  destruct (rn_at r x i) as [[y' j']|] eqn:Er; [|discriminate].
  apply andb_true_iff in Hf as [Hy Hj]; apply String.eqb_eq in Hy; apply Nat.eqb_eq in Hj; subst y' j'.
  apply rn_at_var in Er; exists (fvar x i); split; [apply var_eq; congruence|].
  unfold has, vat; cbn [var_raw fvar]; congruence.
Qed.

Lemma vat_crename r (Γ : ctx V) (v : var 0) : vat (crename r Γ) (rn_var r v) = vat Γ v.
Proof.
  pose proof (has_crename r Γ v) as H; unfold has in H.
  destruct (vat Γ v) as [A|] eqn:E1; [apply H; reflexivity|].
  destruct (vat (crename r Γ) (rn_var r v)) as [B|] eqn:E2; [|reflexivity].
  discriminate (proj1 (H B) eq_refl).
Qed.

(** The equation [names] reads a look-up in a renamed context by. *)
Lemma has_crename_eq r (Γ : ctx V) (v : var 0) A : has (crename r Γ) (rn_var r v) A = has Γ v A.
Proof. unfold has; rewrite vat_crename; reflexivity. Qed.

(** The renaming relates a context to its renaming. *)
Theorem crel_crename {T tv} {Sb : Subst T tv} r (Γ : ctx V) : crel ren (to_adj (T := T) r) Γ (crename r Γ).
Proof.
  intros v A H; exists (rn_var r v); split; [exact (rename_var r v)|apply has_crename, H].
Qed.

End CRename.

(** ** Kits

    What a judgement [P] needs for [names] to work on its relation goals
    ([σ ∷ Γ ⇒[P] Δ]): the variable rule, and stability along renamings
    ([kit_ren]: a judgement renamed by [r], which sends the source's
    entries to the target's, holds in the target).  Weakening, the
    identity and going under a binder follow ([kit_wk], [crel_wk_kit],
    [crel_id_kit], [crel_lift_kit]).  For a typing judgement, its
    renaming lemma gives the kit ([kit_of_ren]).  A user registers their
    judgement's kit as an instance. *)
Class Kit {T : nat -> Type} {tv : forall K, var K -> T K} {Sb : Subst T tv} {V : Type} (P : ctx V -> T 0 -> V -> Prop) : Prop := {
  kit_var : forall Δ v A, has Δ v A -> P Δ (tv 0 v) A;
  kit_ren : forall (r : renaming 0 0) Δ Δ' t A, crel ren (to_adj r) Δ Δ' -> P Δ t A -> P Δ' (rename r t) A }.

Section Kits.

Context {T : nat -> Type} {tv : forall K, var K -> T K} {Sb : Subst T tv} {V : Type}.

(** The renaming lemma, with the variable rule, is a kit. *)
Definition kit_of_ren P (Hv : forall Δ v A, has Δ v A -> P Δ (tv 0 v) A) (Hr : stable_along P ren P) : Kit (Sb := Sb) (V := V) P :=
  {| kit_var := Hv; kit_ren := fun r Δ Δ' t A Hc H => Hr Δ t A H (to_adj r) Δ' Hc |}.

#[export] Instance ren_kit : Kit (Sb := Sb) (V := V) ren.
Proof. apply kit_of_ren; [intros Δ v A H; exists v; split; [reflexivity|exact H]|apply ren_along]. Defined.

Lemma kit_wk P {K : Kit (Sb := Sb) P} : wk_stable (V := V) P.
Proof.
  intros Δ t A y B H.
  assert (Hc : crel ren (to_adj (T := T) (rn_weaken y)) Δ (ctx_cons Δ y B)) by (rewrite to_adj_weaken; apply crel_ren_weaken).
  pose proof (kit_ren (rn_weaken y) Δ (ctx_cons Δ y B) t A Hc H) as H'.
  rewrite rename_def, to_adj_weaken in H'; exact H'.
Qed.

#[local] Transparent out_free.

Lemma crel_wk_kit P {K : Kit (Sb := Sb) P} σ Γ Δ y B :
  crel P σ Γ Δ -> crel P (compose ⟦ \ y as _ ⟧ σ) Γ (ctx_cons Δ y (B : V)).
Proof. intros H; rewrite <- out_free_compose; exact (crel_weaken P σ Γ Δ y B (kit_wk P) H). Qed.

Lemma crel_wk_id_kit P {K : Kit (Sb := Sb) P} Γ Δ y B :
  crel P identity Γ Δ -> crel P ⟦ \ y as _ ⟧ Γ (ctx_cons Δ y (B : V)).
Proof. intros H; pose proof (crel_wk_kit P _ Γ Δ y B H) as H'; rewrite compose_identity_r in H'; exact H'. Qed.

Lemma crel_id_kit P {K : Kit (Sb := Sb) P} (Γ : ctx V) : crel P identity Γ Γ.
Proof. apply crel_id; intros v A H; apply kit_var, H. Qed.

(** Under a binder, by the kit: [σ] lifted past [x] in the source and
    [y] in the target, the entries' values equal. *)
Lemma crel_lift_kit P {K : Kit (Sb := Sb) P} σ Γ Δ x y (A B : V) :
  B = A -> crel P σ Γ Δ -> crel P ⟦ x | Γ \ y | Γ[σ] ⟧ (ctx_cons Γ x A) (ctx_cons Δ y B).
Proof. intros ->; apply crel_under; [apply kit_var, has_here|apply (kit_wk P)]. Qed.

End Kits.

(** ** [names] on renamings

    Before anything else, [names] rewrites each application of a renaming
    by its equation, from the outside in: [rename r t] and [rename_on r t]
    to substitutions by [to_adj r], [to_adj] and [rn_adj] of an
    operation to the adjustment it stands for, and [has (crename r Γ)
    (rn_var r v) A] to [has Γ v A] ([vat] alike).  An equation between
    renamings becomes one between their adjustments ([rn_ext]).  Only
    goals that mention renamings pay for more than a look. *)

From Ltac2 Require Import Ltac2.
Set Default Proof Mode "Classic".

(** The operations, with the equations of [rn_adj] and [to_adj] on them. *)
Ltac2 rn_ops () : (constr * constr * constr) list := [
  (constr:(@rn_id), constr:(@rn_adj_id), constr:(@to_adj_id));
  (constr:(@rn_weaken), constr:(@rn_adj_weaken), constr:(@to_adj_weaken));
  (constr:(@rn_weaken_bound), constr:(@rn_adj_weaken_bound), constr:(@to_adj_weaken_bound));
  (constr:(@rn_open), constr:(@rn_adj_open), constr:(@to_adj_open));
  (constr:(@rn_close), constr:(@rn_adj_close), constr:(@to_adj_close));
  (constr:(@rn_rename), constr:(@rn_adj_rename), constr:(@to_adj_rename));
  (constr:(@rn_lift), constr:(@rn_adj_lift), constr:(@to_adj_lift));
  (constr:(@rn_lift_free), constr:(@rn_adj_lift_free), constr:(@to_adj_lift_free));
  (constr:(@rn_compose), constr:(@rn_adj_compose), constr:(@to_adj_compose)) ].

Ltac2 rn_app (f : constr) (a : constr array) : constr := Constr.Unsafe.make (Constr.Unsafe.App f a).

(** The heads [names] looks for. *)
Ltac2 Type rn_heads := { h_rename : constr; h_rename_on : constr; h_rn_adj : constr; h_to_adj : constr;
                         h_has : constr; h_vat : constr; h_crename : constr; h_rn_var : constr;
                         h_ops : (constr * constr * constr) list }.

Ltac2 rn_heads () : rn_heads :=
  { h_rename := constr:(@rename); h_rename_on := constr:(@rename_on);
    h_rn_adj := constr:(@rn_adj); h_to_adj := constr:(@to_adj);
    h_has := constr:(@has); h_vat := constr:(@vat); h_crename := constr:(@crename); h_rn_var := constr:(@rn_var);
    h_ops := rn_ops () }.

(** [Γ] and [v] a renamed context and a variable sent by the same
    renaming: the values' type, the renaming, the context and the
    variable. *)
Ltac2 rn_crename (h : rn_heads) (view : constr -> constr) (g : constr) (v : constr) : (constr * constr * constr * constr) option :=
  match Constr.Unsafe.kind (view g), Constr.Unsafe.kind (view v) with
  | Constr.Unsafe.App fg ag, Constr.Unsafe.App fv av =>
      if Constr.equal fg (h.(h_crename)) then
        if Constr.equal fv (h.(h_rn_var)) then
          if Int.equal (Array.length ag) 3 then
            if Int.equal (Array.length av) 4 then
              if Constr.equal (Array.get ag 1) (Array.get av 2) then Some (Array.get ag 0, Array.get ag 1, Array.get ag 2, Array.get av 3)
              else None
            else None
          else None
        else None
      else None
  | _, _ => None
  end.

(** The equation for [f a], when it is an application of a renaming that
    [names] reads.  An operation's equation takes its arguments, after
    the family for [to_adj]; [rename]'s and [rename_on]'s take theirs.
    [view] shows what a shared node ([rn_share]) stands for. *)
Ltac2 rn_eqn (h : rn_heads) (view : constr -> constr) (f : constr) (a : constr array) : constr option :=
  let n := Array.length a in
  if Constr.equal f (h.(h_rename)) then (if Int.equal n 7 then Some (rn_app constr:(@rename_def) a) else None)
  else if Constr.equal f (h.(h_rename_on)) then (if Int.equal n 9 then Some (rn_app constr:(@rename_on_def) a) else None)
  else if Constr.equal f (h.(h_has)) then
    (* [@has V 0 (crename r Γ) (rn_var r v) A] *)
    (if Int.equal n 5 then
       match rn_crename h view (Array.get a 2) (Array.get a 3) with
       | Some (tV, r, g, v) => Some (rn_app constr:(@has_crename_eq) (Array.of_list [tV; r; g; v; Array.get a 4]))
       | None => None
       end
     else None)
  else if Constr.equal f (h.(h_vat)) then
    (* [@vat (option V) _ 0 (crename r Γ) (rn_var r v)] *)
    (if Int.equal n 5 then
       match rn_crename h view (Array.get a 3) (Array.get a 4) with
       | Some (tV, r, g, v) => Some (rn_app constr:(@vat_crename) (Array.of_list [tV; r; g; v]))
       | None => None
       end
     else None)
  else
    let op (r : constr) (pick : constr * constr * constr -> constr) (pre : constr array) :=
      match Constr.Unsafe.kind (view r) with
      | Constr.Unsafe.App g b =>
          match List.find_opt (fun (o, _, _) => Constr.equal o g) (h.(h_ops)) with
          | Some o => Some (rn_app (pick o) (Array.append pre b))
          | None => None
          end
      | _ => None
      end in
    if Constr.equal f (h.(h_rn_adj)) then
      (if Int.equal n 3 then op (Array.get a 2) (fun (_, e, _) => e) (Array.of_list []) else None)
    else if Constr.equal f (h.(h_to_adj)) then
      (if Int.equal n 4 then op (Array.get a 3) (fun (_, _, e) => e) (Array.make 1 (Array.get a 0)) else None)
    else None.

(** The first closed application with an equation, outermost first. *)
Ltac2 rn_find (h : rn_heads) (skip : constr list) (g : constr) : (constr * constr) option :=
  let rec go c :=
    match Constr.Unsafe.kind c with
    | Constr.Unsafe.App f a =>
        let here :=
          match rn_eqn h (fun c => c) f a with
          | Some e =>
              if Constr.Unsafe.is_closed c then
                (if List.exist (fun s => Constr.equal s c) skip then None else Some (c, e))
              else None
          | None => None
          end in
        match here with
        | Some r => Some r
        | None =>
            match go f with
            | Some r => Some r
            | None => Array.fold_left (fun acc x => match acc with Some _ => acc | None => go x end) None a
            end
        end
    | Constr.Unsafe.Prod bd b => match go (Constr.Binder.type bd) with Some r => Some r | None => go b end
    | Constr.Unsafe.Lambda bd b => match go (Constr.Binder.type bd) with Some r => Some r | None => go b end
    | Constr.Unsafe.LetIn bd v b =>
        match go (Constr.Binder.type bd) with
        | Some r => Some r
        | None => match go v with Some r => Some r | None => go b end
        end
    | Constr.Unsafe.Cast x _ t => match go x with Some r => Some r | None => go t end
    | _ => None
    end in
  go g.

(** [g] with each occurrence of the closed [c] a new variable (outside
    [g]'s binders). *)
Ltac2 rn_abstract (c : constr) (g : constr) : constr :=
  let rec go k x :=
    if Constr.equal x c then Constr.Unsafe.make (Constr.Unsafe.Rel (Int.add k 1)) else
    match Constr.Unsafe.kind x with
    | Constr.Unsafe.App f a => Constr.Unsafe.make (Constr.Unsafe.App (go k f) (Array.map (go k) a))
    | Constr.Unsafe.Prod bd b =>
        Constr.Unsafe.make (Constr.Unsafe.Prod (Constr.Binder.make (Constr.Binder.name bd) (go k (Constr.Binder.type bd))) (go (Int.add k 1) b))
    | Constr.Unsafe.Lambda bd b =>
        Constr.Unsafe.make (Constr.Unsafe.Lambda (Constr.Binder.make (Constr.Binder.name bd) (go k (Constr.Binder.type bd))) (go (Int.add k 1) b))
    | Constr.Unsafe.LetIn bd v b =>
        Constr.Unsafe.make (Constr.Unsafe.LetIn (Constr.Binder.make (Constr.Binder.name bd) (go k (Constr.Binder.type bd))) (go k v) (go (Int.add k 1) b))
    | Constr.Unsafe.Cast y ck t => Constr.Unsafe.make (Constr.Unsafe.Cast (go k y) ck (go k t))
    | _ => x
    end in
  go 0 g.

(** The goal, with [c] replaced by the right side of [e : c = d]. *)
Ltac2 rn_rewrite (c : constr) (e : constr) : unit :=
  let g := Control.goal () in
  let (ty, d) := match Constr.Unsafe.kind (Constr.type e) with
                 | Constr.Unsafe.App _ a => (Array.get a 0, Array.get a 2)
                 | _ => Control.throw Not_found end in
  let body := rn_abstract c g in
  let p := Constr.Unsafe.make (Constr.Unsafe.Lambda (Constr.Binder.make (Some @z) ty) body) in
  let g' := Constr.Unsafe.substnl [d] 0 body in
  refine open_constr:(@eq_rect_r $ty $d $p (_ : $g') $c $e).

(** The type of [f a₀ … aₖ₋₁] (all of [a] when [k] is its length), from
    [f]'s type with the arguments put for its products: [Constr.type]
    would check the arguments again, at each level of a nested term.
    [None] when [f]'s type is not products as far as that. *)
Ltac2 rn_type_at (f : constr) (a : constr array) (k : int) : constr option :=
  let rec peel t i :=
    if Int.equal i k then Some t else
    match Constr.Unsafe.kind t with
    | Constr.Unsafe.Prod _ b => peel b (Int.add i 1)
    | _ => None
    end in
  match peel (Constr.type f) 0 with
  | Some b => Some (Constr.Unsafe.substnl (List.rev (Array.to_list (Array.sub a 0 k))) 0 b)
  | None => None
  end.

(** ** Sharing

    A nested renaming is made from the outside in ([rn_norm]); each
    step's proof names the terms it relates, and those hold the levels
    below.  Written out, the proof would be quadratic in the nesting.  So
    every node the steps name is shared: a fresh variable standing for
    the node with its arguments shared in turn, and the proof is a [let]
    for each, in order, around the steps.  Subterms with nothing to
    rewrite are kept as they are. *)
Ltac2 Type rn_share := { sh_base : string; sh_hyps : ident FSet.t; mutable sh_vals : (ident, constr) FMap.t;
                         mutable sh_defs : (ident * constr * constr) list; mutable sh_n : int;
                         mutable sh_exp : (ident, constr) FMap.t; mutable sh_univ : constr list; sh_lits : inductive list }.

Ltac2 rn_share_new () : rn_share :=
  let hyps := List.fold_left (fun acc (x, _, _) => FSet.add x acc) (FSet.empty FSet.Tags.ident_tag) (Control.hyps ()) in
  { sh_base := Ident.to_string (Fresh.fresh (Fresh.Free.of_goal ()) @rn_s); sh_hyps := hyps; sh_vals := FMap.empty FSet.Tags.ident_tag; sh_defs := []; sh_n := 0;
    sh_exp := FMap.empty FSet.Tags.ident_tag; sh_univ := []; sh_lits := Names.lit_inds () }.

(** What a shared variable stands for (one level). *)
Ltac2 rn_view (st : rn_share) (c : constr) : constr :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Var x => match FMap.find_opt x (st.(sh_vals)) with Some v => v | None => c end
  | _ => c
  end.

(** [c] with its shared variables put back. *)
Ltac2 rec rn_expand (st : rn_share) (c : constr) : constr :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Var x =>
      match FMap.find_opt x (st.(sh_exp)) with
      | Some v => v
      | None =>
          match FMap.find_opt x (st.(sh_vals)) with
          | Some v => let v := rn_expand st v in st.(sh_exp) := FMap.add x v (st.(sh_exp)); v
          | None => c
          end
      end
  | Constr.Unsafe.App f a => if Names.is_lit (st.(sh_lits)) c then c else rn_app f (Array.map (rn_expand st) a)
  | _ => Constr.Unsafe.map (rn_expand st) c
  end.

(** The type of [c], whose arguments may be shared variables. *)
Ltac2 rn_type (st : rn_share) (c : constr) : constr :=
  match Constr.Unsafe.kind (rn_view st c) with
  | Constr.Unsafe.App f a =>
      match rn_type_at f a (Array.length a) with
      | Some t => t
      | None => Constr.type (rn_expand st c)
      end
  | _ => Constr.type (rn_expand st c)
  end.

(** [k] ([eq_trans] or [f_equal]), its universe constraints at the
    types [ts] added, by elaborating it at them (once for each). *)
Ltac2 rn_univ (st : rn_share) (k : constr) (ts : constr list) : constr :=
  let ts := List.map (rn_expand st) ts in
  let key := rn_app k (Array.of_list ts) in
  (if List.exist (Constr.equal key) (st.(sh_univ)) then () else
   (match ts with
    | [t] => let _ := open_constr:(@eq_trans $t) in ()
    | [a; b] => let _ := open_constr:(@f_equal $a $b) in ()
    | _ => ()
    end;
    st.(sh_univ) := key :: st.(sh_univ)));
  k.

(** The type of the [i]-th argument of [f a]. *)
Ltac2 rn_arg_type (st : rn_share) (f : constr) (a : constr array) (i : int) : constr :=
  match rn_type_at f a i with
  | Some t => match Constr.Unsafe.kind t with
              | Constr.Unsafe.Prod bd _ => Constr.Binder.type bd
              | _ => rn_type st (Array.get a i)
              end
  | None => rn_type st (Array.get a i)
  end.

(** The node [c] shared: a fresh variable for it. *)
Ltac2 rn_bind (st : rn_share) (c : constr) : constr :=
  let ty := rn_type st c in
  (* [base_k], for the first [k] not a hypothesis *)
  let rec name k :=
    let x := match Ident.of_string (String.concat "_" [st.(sh_base); Message.to_string (Message.of_int k)]) with
             | Some x => x | None => Control.throw Not_found end in
    if FSet.mem x (st.(sh_hyps)) then name (Int.add k 1) else (x, k) in
  let (x, k) := name (st.(sh_n)) in
  st.(sh_n) := k;
  st.(sh_vals) := FMap.add x c (st.(sh_vals));
  st.(sh_defs) := (x, c, ty) :: st.(sh_defs);
  st.(sh_n) := Int.add (st.(sh_n)) 1;
  Constr.Unsafe.make (Constr.Unsafe.Var x).

(** [c] with each application whose head [names] reads (renamings and
    their operations among them), and those above one, shared; the rest
    kept.  Binders are not entered. *)
Ltac2 rec rn_hc (st : rn_share) (h : rn_heads) (li : inductive list) (c : constr) : constr * bool :=
  if Names.is_lit li c then (c, false) else
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Var x => (c, match FMap.find_opt x (st.(sh_vals)) with Some _ => true | None => false end)
  | Constr.Unsafe.App f a =>
      let any := { contents := false } in
      let a' := Array.map (fun x => let (y, b) := rn_hc st h li x in (if b then any.(contents) := true else ()); y) a in
      let mine := if List.exist (Constr.equal f)
                       [h.(h_rename); h.(h_rename_on); h.(h_rn_adj); h.(h_to_adj); h.(h_has); h.(h_vat); h.(h_crename); h.(h_rn_var)]
                  then true else List.exist (fun (o, _, _) => Constr.equal o f) (h.(h_ops)) in
      if if any.(contents) then true else mine then (rn_bind st (rn_app f a'), true) else (c, false)
  | _ => (c, false)
  end.

(** The [let]s around [p], the shared variables made de Bruijn indices. *)
Ltac2 rn_close (st : rn_share) (p : constr) : constr :=
  let defs := Array.of_list (List.rev (st.(sh_defs))) in
  let m := Array.length defs in
  let pos := { contents := FMap.empty FSet.Tags.ident_tag } in
  Array.iteri (fun j (x, _, _) => pos.(contents) := FMap.add x j (pos.(contents))) defs;
  (* in scope: definitions [0 .. i-1] *)
  let rec cl i d c :=
    match Constr.Unsafe.kind c with
    | Constr.Unsafe.Var x =>
        match FMap.find_opt x (pos.(contents)) with
        | Some j => Constr.Unsafe.make (Constr.Unsafe.Rel (Int.add (Int.sub i j) d))
        | None => c
        end
    | _ => if Names.is_lit (st.(sh_lits)) c then c else Constr.Unsafe.map_with_binders (fun d _ => Int.add d 1) (cl i) d c
    end in
  let rec wrap i :=
    if Int.equal i m then cl m 0 p else
    let (x, v, ty) := Array.get defs i in
    Constr.Unsafe.make (Constr.Unsafe.LetIn (Constr.Binder.make (Some x) (cl i 0 ty)) (cl i 0 v) (wrap (Int.add i 1))) in
  wrap 0.

(** [c] (a shared variable, or a node of them) with its equations made
    from the outside in: the result, shared, and unless it is [c] a proof
    of [c = result] naming shared variables.  An equation's right side
    holds the arguments of its left side once each ([to_adj r],
    [rn_adj r], [subst a t]), so each node is visited once.  Changed
    arguments are put back by [f_equal]; binders are not entered (the
    loop below takes what is left there).  [f_equal] and [eq_trans] are
    elaborated at their types, once per type, for the universe
    constraints those bring. *)
Ltac2 rec rn_norm (st : rn_share) (h : rn_heads) (li : inductive list) (c : constr) : constr * constr option :=
  let c0 := rn_view st c in
  if Names.is_lit li c0 then (c, None) else
  match Constr.Unsafe.kind c0 with
  | Constr.Unsafe.App f a =>
      match rn_eqn h (rn_view st) f a with
      | Some e =>
          match Constr.Unsafe.kind (rn_type st e) with
          | Constr.Unsafe.App _ ea =>
              let ty := Array.get ea 0 in
              let (r, _) := rn_hc st h li (Array.get ea 2) in
              let (d, q) := rn_norm st h li r in
              (d, Some (match q with
                        | None => e
                        | Some q => rn_app (rn_univ st constr:(@eq_trans) [ty]) (Array.of_list [ty; c; r; d; e; q])
                        end))
          | _ => (c, None)
          end
      | None =>
          let n := Array.length a in
          let a' := Array.copy a in
          let pf := { contents := None } in
          let cur := { contents := c } in
          let tyc := { contents := None } in
          let rec args i :=
            if Int.equal i n then () else
            let ai := Array.get a i in
            let (ai', p) := rn_norm st h li ai in
            (match p with
             | None => ()
             | Some p =>
                 let tB := match tyc.(contents) with Some t => t | None => let t := rn_type st c in tyc.(contents) := Some t; t end in
                 let tA := rn_arg_type st f a i in
                 let body := Array.copy a' in
                 Array.set body i (Constr.Unsafe.make (Constr.Unsafe.Rel 1));
                 let fn := Constr.Unsafe.make (Constr.Unsafe.Lambda (Constr.Binder.make None tA) (rn_app f body)) in
                 Array.set a' i ai';
                 let next := rn_app f (Array.copy a') in
                 let step := rn_app (rn_univ st constr:(@f_equal) [tA; tB]) (Array.of_list [tA; tB; fn; ai; ai'; p]) in
                 pf.(contents) := Some (match pf.(contents) with
                                        | None => step
                                        | Some q => rn_app (rn_univ st constr:(@eq_trans) [tB]) (Array.of_list [tB; c; cur.(contents); next; q; step])
                                        end);
                 cur.(contents) := next
             end);
            args (Int.add i 1) in
          args 0;
          match pf.(contents) with
          | None => (c, None)
          | Some p => (rn_bind st (cur.(contents)), Some p)
          end
      end
  | _ => (c, None)
  end.

(** The goal's closed applications with an equation, each made to the
    end ([rn_norm]), then all rewritten at once ([Names.rewrite_many]). *)
Ltac2 rn_once (h : rn_heads) : unit :=
  let li := Names.lit_inds () in
  let eqs := { contents := [] } in
  let rec go c :=
    if Names.is_lit li c then () else
    match Constr.Unsafe.kind c with
    | Constr.Unsafe.App f a =>
        let here :=
          match rn_eqn h (fun c => c) f a with
          | Some _ => Constr.Unsafe.is_closed c
          | None => false
          end in
        if here then
          (if List.exist (fun (l, _, _) => Constr.equal l c) (eqs.(contents)) then () else
           let st := rn_share_new () in
           let (ch, _) := rn_hc st h li c in
           match rn_norm st h li ch with
           | (d, Some p) => eqs.(contents) := (c, rn_expand st d, rn_close st p) :: eqs.(contents)
           | (_, None) => ()
           end)
        else (go f; Array.iter go a)
    | Constr.Unsafe.Prod bd b => go (Constr.Binder.type bd); go b
    | Constr.Unsafe.Lambda bd b => go (Constr.Binder.type bd); go b
    | Constr.Unsafe.LetIn bd v b => go (Constr.Binder.type bd); go v; go b
    | Constr.Unsafe.Cast x _ t => go x; go t
    | _ => ()
    end in
  go (Control.goal ());
  match eqs.(contents) with
  | [] => ()
  | l => Names.rewrite_many (List.rev l)
  end.

(** Rewrite until nothing is left to; an instance whose rewrite fails is
    left as it is. *)
Ltac2 rn_loop () : unit :=
  let h := rn_heads () in
  let rec loop skip :=
    match rn_find h skip (Control.goal ()) with
    | None => ()
    | Some (c, e) =>
        match Control.case (fun () => rn_rewrite c e) with
        | Val _ => loop skip
        | Err _ => loop (c :: skip)
        end
    end in
  loop [].

(** An equation between renamings: between their adjustments. *)
Ltac2 rn_eq () : unit :=
  lazy_match! goal with
  | [ |- @eq (renaming _ _) _ _ ] => apply rn_ext
  | [ |- _ ] => ()
  end.

(** Whether the goal mentions a renaming's application at all (by
    [SingleNames.occurs], which stops at the first, not a walk in Ltac2
    or the matcher, which tries each subterm in turn). *)
Ltac2 rn_mentions () : bool :=
  if SingleNames.occurs pat:(@rename) constr:(@rename) then true
  else if SingleNames.occurs pat:(@rename_on) constr:(@rename_on) then true
  else if SingleNames.occurs pat:(@to_adj) constr:(@to_adj) then true
  else if SingleNames.occurs pat:(@rn_adj) constr:(@rn_adj) then true
  else SingleNames.occurs pat:(@crename) constr:(@crename).

(** What one pass leaves (under binders, or where its rewrite would not
    do): one at a time. *)
Ltac2 rn_pass () : unit := rn_once (rn_heads ()); Control.enter rn_loop.

Ltac2 rn_first () : unit := rn_eq (); Control.enter (fun () => if rn_mentions () then rn_pass () else ()).

#[global] Ltac2 Set SingleNames.names_first_hook as prev := fun () => prev (); Control.enter rn_first.

(** *** Relation goals on contexts

    [crel] as a kind of relation for [names] ([SingleNames.relk]): split
    over [&] ([crel_cons_entry]), and the judgement's kit ([Kit]) for the
    identity, binders and weakenings. *)
Ltac2 crel_kind () : SingleNames.relk := {
  SingleNames.r_rel := constr:(@crel); SingleNames.r_n := 8; SingleNames.r_p := 4;
  SingleNames.r_cons := constr:(@ctx_cons); SingleNames.r_empty := constr:(@ctx_empty);
  SingleNames.r_split := (fun () => apply crel_cons_entry);
  SingleNames.r_nil := (fun () => apply crel_empty);
  SingleNames.r_kit := (fun a => let (tT, tv, sb, v, p) := (Array.get a 0, Array.get a 1, Array.get a 2, Array.get a 3, Array.get a 4) in
                                 '(@Kit $tT $tv $sb $v $p));
  SingleNames.r_eq := (fun a t' => let (tT, tv, sb, v, p, sg, g, d) :=
                         (Array.get a 0, Array.get a 1, Array.get a 2, Array.get a 3, Array.get a 4, Array.get a 5, Array.get a 6, Array.get a 7) in
                       '(@crel_eq $tT $tv $sb $v $p $sg $t' $g $d _ _));
  SingleNames.r_wk := (fun a kt => let (tT, tv, sb, v, p) := (Array.get a 0, Array.get a 1, Array.get a 2, Array.get a 3, Array.get a 4) in
                                   '(@crel_wk_kit $tT $tv $sb $v $p $kt));
  SingleNames.r_wk_id := (fun a kt => let (tT, tv, sb, v, p) := (Array.get a 0, Array.get a 1, Array.get a 2, Array.get a 3, Array.get a 4) in
                                      '(@crel_wk_id_kit $tT $tv $sb $v $p $kt));
  SingleNames.r_id := (fun a kt => let (tT, tv, sb, v, p) := (Array.get a 0, Array.get a 1, Array.get a 2, Array.get a 3, Array.get a 4) in
                                   '(@crel_id_kit $tT $tv $sb $v $p $kt _));
  SingleNames.r_lift := (fun a kt => let (tT, tv, sb, v, p) := (Array.get a 0, Array.get a 1, Array.get a 2, Array.get a 3, Array.get a 4) in
                                     '(@crel_lift_kit $tT $tv $sb $v $p $kt));
  SingleNames.r_lift_eq := (fun _ aa bb => '($bb = $aa));
  SingleNames.r_noid := (fun () => apply crel_id);
  SingleNames.r_evar := (fun p kt => '(@kit_var _ _ _ _ $p $kt _ _ _ _))
}.

#[global] Ltac2 Set SingleNames.rel_kinds as prev := fun () => crel_kind () :: prev ().
