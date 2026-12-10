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
Ltac2 rn_crename (h : rn_heads) (g : constr) (v : constr) : (constr * constr * constr * constr) option :=
  match Constr.Unsafe.kind g, Constr.Unsafe.kind v with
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
    the family for [to_adj]; [rename]'s and [rename_on]'s take theirs. *)
Ltac2 rn_eqn (h : rn_heads) (f : constr) (a : constr array) : constr option :=
  let n := Array.length a in
  if Constr.equal f (h.(h_rename)) then (if Int.equal n 7 then Some (rn_app constr:(@rename_def) a) else None)
  else if Constr.equal f (h.(h_rename_on)) then (if Int.equal n 9 then Some (rn_app constr:(@rename_on_def) a) else None)
  else if Constr.equal f (h.(h_has)) then
    (* [@has V 0 (crename r Γ) (rn_var r v) A] *)
    (if Int.equal n 5 then
       match rn_crename h (Array.get a 2) (Array.get a 3) with
       | Some (tV, r, g, v) => Some (rn_app constr:(@has_crename_eq) (Array.of_list [tV; r; g; v; Array.get a 4]))
       | None => None
       end
     else None)
  else if Constr.equal f (h.(h_vat)) then
    (* [@vat (option V) _ 0 (crename r Γ) (rn_var r v)] *)
    (if Int.equal n 5 then
       match rn_crename h (Array.get a 3) (Array.get a 4) with
       | Some (tV, r, g, v) => Some (rn_app constr:(@vat_crename) (Array.of_list [tV; r; g; v]))
       | None => None
       end
     else None)
  else
    let op (r : constr) (pick : constr * constr * constr -> constr) (pre : constr array) :=
      match Constr.Unsafe.kind r with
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
          match rn_eqn h f a with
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

(** Rewrite until nothing is left to; an instance whose rewrite fails is
    left as it is. *)
Ltac2 rn_pass () : unit :=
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

(** Whether the goal mentions a renaming's application at all (by the
    matcher, not a walk in Ltac2). *)
Ltac2 rn_mentions () : bool :=
  lazy_match! goal with
  | [ |- context [ @rename ] ] => true
  | [ |- context [ @rename_on ] ] => true
  | [ |- context [ @to_adj ] ] => true
  | [ |- context [ @rn_adj ] ] => true
  | [ |- context [ @crename ] ] => true
  | [ |- _ ] => false
  end.

Ltac2 rn_first () : unit := rn_eq (); Control.enter (fun () => if rn_mentions () then rn_pass () else ()).

#[global] Ltac2 Set SingleNames.names_first_hook as prev := fun () => prev (); Control.enter rn_first.
