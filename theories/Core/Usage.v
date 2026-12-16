(** * Usage vectors

    Wood and Atkey's linear-algebraic account of linear and graded
    systems ("A Linear Algebra Approach to Linear Metatheory", 2021; "A
    Framework for Substructural Type Systems", 2022): usages in a
    partially ordered semiring, usage vectors over the labelled variables
    ([vmap], default [0]), relational linear maps between vectors (and
    their fifth law, [lgreatest]), the image of a vector along a map of
    variables ([uimg], [limg]), descriptions of a rule's usages
    ([premises], [psem]), and environments (an adjustment with a linear
    map, [env]) with the lemmas a substitution lemma needs, for any
    judgement with a kit.  A typing
    context and a usage vector are separate: rules share the context and
    split the usages.  See [docs/contexts.md]. *)
From Stdlib Require Import List String Bool StrictProp Arith Lia Permutation.
From ShiftedNames.Core Require Import Strict Label Var Adjustment Indexed VMap NamesLaws RenamingBase Context.

(** ** Partially ordered semirings *)

Class PoSemiring (R : Type) : Type := {
  rzero : R; rone : R;
  radd : R -> R -> R; rmul : R -> R -> R;
  rle : R -> R -> Prop;
  req_dec : forall a b : R, {a = b} + {a <> b};
  rle_dec : forall a b : R, {rle a b} + {~ rle a b} }.

Declare Scope semiring_scope.
Delimit Scope semiring_scope with R.
Notation "0" := rzero : semiring_scope.
Notation "1" := rone : semiring_scope.
Infix "+" := radd : semiring_scope.
Infix "*" := rmul : semiring_scope.
Infix "≤" := rle (at level 70) : semiring_scope.

Class PoSemiringLaws (R : Type) `{PoSemiring R} : Prop := {
  rle_refl : forall a, rle a a;
  rle_trans : forall a b c, rle a b -> rle b c -> rle a c;
  radd_comm : forall a b, radd a b = radd b a;
  radd_assoc : forall a b c, radd a (radd b c) = radd (radd a b) c;
  radd_zero_l : forall a, radd rzero a = a;
  rmul_assoc : forall a b c, rmul a (rmul b c) = rmul (rmul a b) c;
  rmul_one_l : forall a, rmul rone a = a;
  rmul_one_r : forall a, rmul a rone = a;
  rmul_zero_l : forall a, rmul rzero a = rzero;
  rmul_zero_r : forall a, rmul a rzero = rzero;
  rmul_add_l : forall a b c, rmul (radd a b) c = radd (rmul a c) (rmul b c);
  rmul_add_r : forall a b c, rmul a (radd b c) = radd (rmul a b) (rmul a c);
  radd_mono : forall a a' b b', rle a a' -> rle b b' -> rle (radd a b) (radd a' b');
  rmul_mono : forall a a' b b', rle a a' -> rle b b' -> rle (rmul a b) (rmul a' b') }.

(** *** [{0, 1, ω}]: linear and unrestricted, [ω ≤ 0], [ω ≤ 1]. *)
Inductive lin3 := L0 | L1 | Lw.

Definition lin3_add a b := match a, b with L0, x | x, L0 => x | _, _ => Lw end.
Definition lin3_mul a b := match a, b with L0, _ | _, L0 => L0 | L1, x | x, L1 => x | Lw, Lw => Lw end.
Definition lin3_leb a b := match a, b with Lw, _ => true | x, y => match x, y with L0, L0 | L1, L1 => true | _, _ => false end end.

Definition lin3_eq_dec (a b : lin3) : {a = b} + {a <> b}.
Proof. decide equality. Defined.

#[export] Instance lin3_semiring : PoSemiring lin3 := {
  rzero := L0; rone := L1; radd := lin3_add; rmul := lin3_mul;
  rle a b := lin3_leb a b = true;
  req_dec := lin3_eq_dec;
  rle_dec a b := Bool.bool_dec (lin3_leb a b) true }.

#[export] Instance lin3_laws : PoSemiringLaws lin3.
Proof. constructor; intros; repeat match goal with x : lin3 |- _ => destruct x end; cbn in *; congruence. Qed.

(** *** [nat] ordered by [=]: exact counting. *)
#[export] Instance nat_semiring : PoSemiring nat := {
  rzero := 0; rone := 1; radd := Nat.add; rmul := Nat.mul; rle := eq;
  req_dec := Nat.eq_dec; rle_dec := Nat.eq_dec }.

#[export] Instance nat_laws : PoSemiringLaws nat.
Proof. constructor; cbn; intros; subst; lia. Qed.

(** *** The one-element semiring: every constraint holds (STLC). *)
#[export] Instance unit_semiring : PoSemiring unit := {
  rzero := tt; rone := tt; radd _ _ := tt; rmul _ _ := tt; rle _ _ := True;
  req_dec a b := left (match a, b with tt, tt => eq_refl end);
  rle_dec a b := left I }.

#[export] Instance unit_laws : PoSemiringLaws unit.
Proof. constructor; cbn; repeat intros []; reflexivity || exact I. Qed.

(** ** Vectors *)

Section Vectors.

Context {R : Type} {RS : PoSemiring R} {RL : PoSemiringLaws R}.

#[export] Instance r_vdefault : VDefault R :=
  {| vdef := rzero; vdefb a := if req_dec a rzero then true else false |}.

#[export] Instance r_vdefault_ok : VDefaultOk R.
Proof. constructor; intros a; cbn; destruct (req_dec a rzero); split; congruence. Qed.

Definition use : Type := vmap R.

Definition uzero : use := vempty.
Definition uadd (u w : use) : use := vzip radd u w.
Definition uscale (r : R) (u : use) : use := vmapf (rmul r) u.
Definition udelta (v : var 0) : use :=
  match var_raw v with mk_rvar (Some x) i => vupd vempty x i rone | mk_rvar None _ => vempty end.
Definition ucons (u : use) (x : label) (q : R) : use := vcons u x q.
Definition uhead (x : label) (u : use) : R := vget u x 0.
Definition utail (x : label) (u : use) : use := vput u x (tl (ventries u x)).

Definition ule (u w : use) : Prop := forall x i, rle (vget u x i) (vget w x i).

Lemma vget_uzero x i : vget uzero x i = rzero.
Proof. unfold uzero; rewrite vget_empty; reflexivity. Qed.

Lemma vget_uadd u w x i : vget (uadd u w) x i = radd (vget u x i) (vget w x i).
Proof. apply vget_vzip; cbn; apply radd_zero_l. Qed.

Lemma vget_uscale r u x i : vget (uscale r u) x i = rmul r (vget u x i).
Proof. apply vget_vmapf; cbn; apply rmul_zero_r. Qed.

Lemma vget_udelta y j x i :
  vget (udelta (fvar y j)) x i = if String.eqb y x && Nat.eqb i j then rone else rzero.
Proof. unfold udelta; cbn [var_raw fvar]; rewrite vget_vupd, vget_empty; reflexivity. Qed.

Lemma vget_ucons u y q x i :
  vget (ucons u y q) x i = if String.eqb y x then match i with 0 => q | S i => vget u y i end else vget u x i.
Proof. apply vget_vcons. Qed.

Lemma vget_utail y u x i : vget (utail y u) x i = if String.eqb y x then vget u y (S i) else vget u x i.
Proof.
  unfold utail; rewrite vget_vput; destruct (String.eqb_spec y x) as [<-|]; [|reflexivity].
  rewrite vget_spec; destruct (ventries u y); destruct i; reflexivity.
Qed.

Lemma vget_ucons_utail y u x i :
  vget (ucons (utail y u) y (uhead y u)) x i = vget u x i.
Proof.
  rewrite vget_ucons; destruct (String.eqb_spec y x) as [<-|Hne].
  - destruct i; [reflexivity|rewrite vget_utail, String.eqb_refl; reflexivity].
  - rewrite vget_utail, (proj2 (String.eqb_neq y x) Hne); reflexivity.
Qed.

Lemma ucons_utail y u : ucons (utail y u) y (uhead y u) = u.
Proof. apply vmap_ext; intros; apply vget_ucons_utail. Qed.

Lemma utail_ucons y u q : utail y (ucons u y q) = u.
Proof.
  apply vmap_ext; intros x i; rewrite vget_utail; destruct (String.eqb_spec y x) as [<-|Hne].
  - rewrite vget_ucons, String.eqb_refl; reflexivity.
  - rewrite vget_ucons, (proj2 (String.eqb_neq y x) Hne); reflexivity.
Qed.

Lemma uhead_ucons y u q : uhead y (ucons u y q) = q.
Proof. unfold uhead; rewrite vget_ucons, String.eqb_refl; reflexivity. Qed.

(** *** The order *)

Lemma ule_refl u : ule u u.
Proof. intros x i; apply rle_refl. Qed.

Lemma ule_trans u v w : ule u v -> ule v w -> ule u w.
Proof. intros H1 H2 x i; eapply rle_trans; [apply H1|apply H2]. Qed.

Lemma ule_add u u' w w' : ule u u' -> ule w w' -> ule (uadd u w) (uadd u' w').
Proof. intros H1 H2 x i; rewrite !vget_uadd; apply radd_mono; [apply H1|apply H2]. Qed.

Lemma ule_scale r r' u u' : rle r r' -> ule u u' -> ule (uscale r u) (uscale r' u').
Proof. intros H1 H2 x i; rewrite !vget_uscale; apply rmul_mono; [exact H1|apply H2]. Qed.

Lemma ule_ucons u u' y q q' : ule u u' -> rle q q' -> ule (ucons u y q) (ucons u' y q').
Proof.
  intros H1 H2 x i; rewrite !vget_ucons; destruct (String.eqb y x); [destruct i; [exact H2|apply H1]|apply H1].
Qed.

Lemma ule_utail y u u' : ule u u' -> ule (utail y u) (utail y u').
Proof. intros Hu x i; rewrite !vget_utail; destruct (String.eqb y x); apply Hu. Qed.

Lemma ule_uhead y u u' : ule u u' -> rle (uhead y u) (uhead y u').
Proof. intros Hu; apply Hu. Qed.

(** Taking a vector over [Γ & y] apart. *)
Lemma ule_ucons_iff u w y : ule u w <-> ule (utail y u) (utail y w) /\ rle (uhead y u) (uhead y w).
Proof.
  split; [intros Hu; split; [apply ule_utail, Hu|apply Hu]|].
  intros [Ht Hh]; rewrite <- (ucons_utail y u), <- (ucons_utail y w); apply ule_ucons; assumption.
Qed.

Lemma utail_uadd y u w : utail y (uadd u w) = uadd (utail y u) (utail y w).
Proof. apply vmap_ext; intros x i; rewrite vget_utail, !vget_uadd, !vget_utail; destruct (String.eqb y x); reflexivity. Qed.

Lemma uhead_uadd y u w : uhead y (uadd u w) = radd (uhead y u) (uhead y w).
Proof. apply vget_uadd. Qed.

Lemma utail_uscale y r u : utail y (uscale r u) = uscale r (utail y u).
Proof. apply vmap_ext; intros x i; rewrite vget_utail, !vget_uscale, vget_utail; destruct (String.eqb y x); reflexivity. Qed.

Lemma uhead_uscale y r u : uhead y (uscale r u) = rmul r (uhead y u).
Proof. apply vget_uscale. Qed.

Lemma utail_uzero y : utail y uzero = uzero.
Proof. apply vmap_ext; intros x i; rewrite vget_utail, !vget_uzero; destruct (String.eqb y x); reflexivity. Qed.

Lemma uhead_uzero y : uhead y uzero = rzero.
Proof. apply vget_uzero. Qed.

(** [δ] at the new entry, and at an older one. *)
Lemma utail_udelta_here x : utail x (udelta (fvar x 0)) = uzero.
Proof.
  apply vmap_ext; intros y i; rewrite vget_utail, !vget_udelta, vget_uzero.
  destruct (String.eqb_spec x y) as [<-|]; [rewrite String.eqb_refl; reflexivity|].
  destruct (String.eqb_spec x y); [congruence|reflexivity].
Qed.

Lemma uhead_udelta_here x : uhead x (udelta (fvar x 0)) = rone.
Proof. unfold uhead; rewrite vget_udelta, String.eqb_refl; reflexivity. Qed.

Lemma utail_udelta_shift x (v : var 0) : utail x (udelta (rn_var ⟦ \ x as _ ⟧ v)) = udelta v.
Proof.
  apply vmap_ext; intros z i; rewrite vget_utail; unfold udelta; rewrite rn_var_weaken_raw.
  destruct v as [[[y|] j] Hv]; [|exfalso; apply Is_true_s_elim in Hv; destruct j; discriminate].
  unfold shift_rvar; cbn [var_raw v_label v_index label_eqb].
  destruct (String.eqb_spec x y) as [<-|Hne]; cbn [andb Nat.leb].
  - destruct (String.eqb_spec x z) as [<-|Hxz]; rewrite !vget_vupd, ?vget_empty, ?String.eqb_refl; cbn [andb].
    + destruct (Nat.eqb_spec i j), (Nat.eqb_spec (S i) (S j)); try lia; reflexivity.
    + rewrite (proj2 (String.eqb_neq x z) Hxz); reflexivity.
  - destruct (String.eqb_spec x z) as [<-|Hxz]; rewrite !vget_vupd, ?vget_empty.
    + rewrite (proj2 (String.eqb_neq y x)) by congruence; reflexivity.
    + reflexivity.
Qed.

Lemma uhead_udelta_shift x (v : var 0) : uhead x (udelta (rn_var ⟦ \ x as _ ⟧ v)) = rzero.
Proof.
  unfold uhead, udelta; rewrite rn_var_weaken_raw.
  destruct v as [[[y|] j] Hv]; [|exfalso; apply Is_true_s_elim in Hv; destruct j; discriminate].
  unfold shift_rvar; cbn [var_raw v_label v_index label_eqb].
  destruct (String.eqb_spec x y) as [<-|Hne]; cbn [andb Nat.leb]; rewrite vget_vupd, ?vget_empty.
  - rewrite String.eqb_refl; reflexivity.
  - rewrite (proj2 (String.eqb_neq y x)) by congruence; reflexivity.
Qed.

(** *** Vector identities, pointwise *)

Lemma udelta_here x : udelta (fvar x 0) = ucons uzero x rone.
Proof. rewrite <- (ucons_utail x (udelta _)), utail_udelta_here, uhead_udelta_here; reflexivity. Qed.

Lemma udelta_shift x (v : var 0) : udelta (rn_var ⟦ \ x as _ ⟧ v) = ucons (udelta v) x rzero.
Proof. rewrite <- (ucons_utail x (udelta _)), utail_udelta_shift, uhead_udelta_shift; reflexivity. Qed.

Lemma ucons_uzero x : ucons uzero x rzero = uzero.
Proof. apply vmap_ext; intros y i; rewrite vget_ucons, !vget_uzero; destruct (String.eqb x y); [destruct i|]; reflexivity. Qed.

Lemma uadd_ucons u w x p q : uadd (ucons u x p) (ucons w x q) = ucons (uadd u w) x (radd p q).
Proof.
  apply vmap_ext; intros y i; rewrite vget_uadd, !vget_ucons; destruct (String.eqb x y); [destruct i|]; rewrite ?vget_uadd; reflexivity.
Qed.

Lemma uscale_ucons r u x q : uscale r (ucons u x q) = ucons (uscale r u) x (rmul r q).
Proof.
  apply vmap_ext; intros y i; rewrite vget_uscale, !vget_ucons; destruct (String.eqb x y); [destruct i|]; rewrite ?vget_uscale; reflexivity.
Qed.

Lemma uadd_zero_l u : uadd uzero u = u.
Proof. apply vmap_ext; intros; rewrite vget_uadd, vget_uzero; apply radd_zero_l. Qed.

Lemma uscale_zero u : uscale rzero u = uzero.
Proof. apply vmap_ext; intros; rewrite vget_uscale, vget_uzero; apply rmul_zero_l. Qed.

Lemma uscale_one u : uscale rone u = u.
Proof. apply vmap_ext; intros; rewrite vget_uscale; apply rmul_one_l. Qed.

Lemma uscale_uscale r r' u : uscale r (uscale r' u) = uscale (rmul r r') u.
Proof. apply vmap_ext; intros; rewrite !vget_uscale; apply rmul_assoc. Qed.

Lemma uscale_uadd r u w : uscale r (uadd u w) = uadd (uscale r u) (uscale r w).
Proof. apply vmap_ext; intros; rewrite vget_uscale, !vget_uadd, !vget_uscale; apply rmul_add_r. Qed.

Lemma uadd_scale_l r r' u : uscale (radd r r') u = uadd (uscale r u) (uscale r' u).
Proof. apply vmap_ext; intros; rewrite vget_uscale, !vget_uadd, !vget_uscale; apply rmul_add_l. Qed.

Lemma uadd_comm u w : uadd u w = uadd w u.
Proof. apply vmap_ext; intros; rewrite !vget_uadd; apply radd_comm. Qed.

Lemma uadd_assoc u v w : uadd u (uadd v w) = uadd (uadd u v) w.
Proof. apply vmap_ext; intros; rewrite !vget_uadd; apply radd_assoc. Qed.

(** [(a + b) + (c + d) = (a + c) + (b + d)] *)
Lemma uadd_swap a b c d : uadd (uadd a b) (uadd c d) = uadd (uadd a c) (uadd b d).
Proof. rewrite <- !uadd_assoc; f_equal; rewrite !uadd_assoc; f_equal; apply uadd_comm. Qed.

Lemma uadd_zero_r u : uadd u uzero = u.
Proof. rewrite uadd_comm; apply uadd_zero_l. Qed.

Lemma uscale_uzero r : uscale r uzero = uzero.
Proof. apply vmap_ext; intros; rewrite vget_uscale, vget_uzero; apply rmul_zero_r. Qed.

(** *** Finite sums *)

Fixpoint usum {A} (f : A -> use) (l : list A) : use :=
  match l with nil => uzero | cons x l' => uadd (f x) (usum f l') end.

Lemma usum_cons {A} (f : A -> use) x l : usum f (x :: l) = uadd (f x) (usum f l).
Proof. reflexivity. Qed.

Lemma usum_nil {A} (f : A -> use) : usum f nil = uzero.
Proof. reflexivity. Qed.

Lemma usum_app {A} (f : A -> use) l1 l2 : usum f (app l1 l2) = uadd (usum f l1) (usum f l2).
Proof. induction l1 as [|x l1 IH]; cbn; [rewrite uadd_zero_l; reflexivity|rewrite IH; apply uadd_assoc]. Qed.

Lemma usum_map {A B} (f : B -> use) (g : A -> B) l : usum f (map g l) = usum (fun x => f (g x)) l.
Proof. induction l as [|x l IH]; cbn; congruence. Qed.

Lemma usum_ext {A} (f g : A -> use) l : (forall x, In x l -> f x = g x) -> usum f l = usum g l.
Proof. induction l as [|x l IH]; cbn; intros H; [reflexivity|rewrite H, IH; auto]. Qed.

Lemma usum_perm {A} (f : A -> use) l1 l2 : Permutation l1 l2 -> usum f l1 = usum f l2.
Proof.
  induction 1; cbn; try congruence.
  rewrite !uadd_assoc, (uadd_comm (f y)); reflexivity.
Qed.

Lemma usum_uadd {A} (f g : A -> use) l : usum (fun k => uadd (f k) (g k)) l = uadd (usum f l) (usum g l).
Proof. induction l as [|k l IH]; cbn; [rewrite uadd_zero_l; reflexivity|rewrite IH, uadd_swap; reflexivity]. Qed.

Lemma usum_uscale {A} r (f : A -> use) l : usum (fun k => uscale r (f k)) l = uscale r (usum f l).
Proof. induction l as [|k l IH]; cbn; [rewrite uscale_uzero; reflexivity|rewrite IH, uscale_uadd; reflexivity]. Qed.

Lemma usum_mono {A} (f g : A -> use) l : (forall k, ule (f k) (g k)) -> ule (usum f l) (usum g l).
Proof. intros H; induction l as [|k l IH]; cbn; [apply ule_refl|apply ule_add; [apply H|exact IH]]. Qed.

End Vectors.

(** ** Linear maps

    Relational, as in Wood and Atkey's 2022 paper: [lrel Ψ u w] reads
    "[w ≤ u Ψ]", [u] the usages of a term's context, [w] those of the
    result's. *)

Section Linear.

Context {R : Type} {RS : PoSemiring R} {RL : PoSemiringLaws R}.

Record lin : Type := Lin {
  lrel : use -> use -> Prop;
  lin_mono : forall u u' w w', ule u u' -> ule w' w -> lrel u w -> lrel u' w';
  lin_zero : forall u w, ule u uzero -> lrel u w -> ule w uzero;
  lin_add : forall u u0 u1 w, ule u (uadd u0 u1) -> lrel u w ->
    exists w0 w1, lrel u0 w0 /\ lrel u1 w1 /\ ule w (uadd w0 w1);
  lin_scale : forall u r u' w, ule u (uscale r u') -> lrel u w ->
    exists w', lrel u' w' /\ ule w (uscale r w') }.

(** The identity. *)
Definition lid : lin.
Proof.
  refine (Lin (fun u w => ule w u) _ _ _ _).
  - intros u u' w w' Hu Hw H; eapply ule_trans; [exact Hw|eapply ule_trans; [exact H|exact Hu]].
  - intros u w Hu H; eapply ule_trans; eassumption.
  - intros u u0 u1 w Hu H; exists u0, u1; split; [apply ule_refl|split; [apply ule_refl|eapply ule_trans; eassumption]].
  - intros u r u' w Hu H; exists u'; split; [apply ule_refl|eapply ule_trans; eassumption].
Defined.

(** Under a binder, [x] in the source and [y] in the target: [Ψ] on the
    rest, the new entry's usage passed on. *)
Definition lunder (x y : label) (Ψ : lin) : lin.
Proof.
  refine (Lin (fun u w => lrel Ψ (utail x u) (utail y w) /\ rle (uhead y w) (uhead x u)) _ _ _ _).
  - intros u u' w w' Hu Hw [H1 H2]; split.
    + eapply lin_mono; [apply ule_utail, Hu|apply ule_utail, Hw|exact H1].
    + eapply rle_trans; [apply Hw|eapply rle_trans; [exact H2|apply Hu]].
  - intros u w Hu [H1 H2]; apply (ule_ucons_iff _ _ y); rewrite utail_uzero, uhead_uzero; split.
    + eapply lin_zero; [|exact H1]; rewrite <- (utail_uzero x); apply ule_utail, Hu.
    + eapply rle_trans; [exact H2|apply Hu].
  - intros u u0 u1 w Hu [H1 H2].
    destruct (lin_add Ψ (utail x u) (utail x u0) (utail x u1) (utail y w)) as [w0 [w1 [H0 [H1' H3]]]];
      [rewrite <- utail_uadd; apply ule_utail, Hu|exact H1|].
    exists (ucons w0 y (uhead x u0)), (ucons w1 y (uhead x u1)); rewrite !utail_ucons, !uhead_ucons.
    split; [split; [exact H0|apply rle_refl]|split; [split; [exact H1'|apply rle_refl]|]].
    apply (ule_ucons_iff _ _ y); rewrite uadd_ucons, utail_ucons, uhead_ucons; split; [exact H3|].
    eapply rle_trans; [exact H2|rewrite <- uhead_uadd; apply Hu].
  - intros u r u' w Hu [H1 H2].
    destruct (lin_scale Ψ (utail x u) r (utail x u') (utail y w)) as [w' [H0 H3]];
      [rewrite <- utail_uscale; apply ule_utail, Hu|exact H1|].
    exists (ucons w' y (uhead x u')); rewrite utail_ucons, uhead_ucons; split; [split; [exact H0|apply rle_refl]|].
    apply (ule_ucons_iff _ _ y); rewrite uscale_ucons, utail_ucons, uhead_ucons; split; [exact H3|].
    eapply rle_trans; [exact H2|rewrite <- uhead_uscale; apply Hu].
Defined.

(** A singleton substitution for [x], by a term used [p]: [x]'s usage
    times [p], added to the rest. *)
Definition lsingle (x : label) (p : use) : lin.
Proof.
  refine (Lin (fun u w => ule w (uadd (utail x u) (uscale (uhead x u) p))) _ _ _ _).
  - intros u u' w w' Hu Hw H; eapply ule_trans; [exact Hw|eapply ule_trans; [exact H|]].
    apply ule_add; [apply ule_utail, Hu|apply ule_scale; [apply Hu|apply ule_refl]].
  - intros u w Hu H; eapply ule_trans; [exact H|].
    apply (ule_trans _ (uadd uzero (uscale rzero p))); [|rewrite uscale_zero, uadd_zero_l; apply ule_refl].
    apply ule_add; [rewrite <- (utail_uzero x); apply ule_utail, Hu|].
    apply ule_scale; [rewrite <- (uhead_uzero x); apply Hu|apply ule_refl].
  - intros u u0 u1 w Hu H.
    exists (uadd (utail x u0) (uscale (uhead x u0) p)), (uadd (utail x u1) (uscale (uhead x u1) p)).
    split; [apply ule_refl|split; [apply ule_refl|]].
    eapply ule_trans; [exact H|]; rewrite uadd_swap, <- uadd_scale_l, <- uhead_uadd, <- utail_uadd.
    apply ule_add; [apply ule_utail, Hu|apply ule_scale; [apply Hu|apply ule_refl]].
  - intros u r u' w Hu H; exists (uadd (utail x u') (uscale (uhead x u') p)); split; [apply ule_refl|].
    eapply ule_trans; [exact H|]; rewrite uscale_uadd, uscale_uscale, <- uhead_uscale, <- utail_uscale.
    apply ule_add; [apply ule_utail, Hu|apply ule_scale; [apply Hu|apply ule_refl]].
Defined.

(** Weakening by a [y] used [0]. *)
Definition lwk (y : label) : lin.
Proof.
  refine (Lin (fun u w => ule w (ucons u y rzero)) _ _ _ _).
  - intros u u' w w' Hu Hw H; eapply ule_trans; [exact Hw|eapply ule_trans; [exact H|apply ule_ucons; [exact Hu|apply rle_refl]]].
  - intros u w Hu H; eapply ule_trans; [exact H|]; rewrite <- (ucons_uzero y); apply ule_ucons; [exact Hu|apply rle_refl].
  - intros u u0 u1 w Hu H; exists (ucons u0 y rzero), (ucons u1 y rzero).
    split; [apply ule_refl|split; [apply ule_refl|]].
    rewrite uadd_ucons, radd_zero_l; eapply ule_trans; [exact H|apply ule_ucons; [exact Hu|apply rle_refl]].
  - intros u r u' w Hu H; exists (ucons u' y rzero); split; [apply ule_refl|].
    rewrite uscale_ucons, rmul_zero_r; eapply ule_trans; [exact H|apply ule_ucons; [exact Hu|apply rle_refl]].
Defined.


(** Composition: [Ψ] then [Φ]. *)
Definition lcomp (Ψ Φ : lin) : lin.
Proof.
  refine (Lin (fun u w => exists v, lrel Ψ u v /\ lrel Φ v w) _ _ _ _).
  - intros u u' w w' Hu Hw [v [H1 H2]]; exists v; split;
      [eapply lin_mono; [exact Hu|apply ule_refl|exact H1]|eapply lin_mono; [apply ule_refl|exact Hw|exact H2]].
  - intros u w Hu [v [H1 H2]]; eapply lin_zero; [eapply lin_zero; [exact Hu|exact H1]|exact H2].
  - intros u u0 u1 w Hu [v [H1 H2]].
    destruct (lin_add Ψ u u0 u1 v Hu H1) as [v0 [v1 [H0 [H1' H3]]]].
    destruct (lin_add Φ v v0 v1 w H3 H2) as [w0 [w1 [G0 [G1 G2]]]].
    exists w0, w1; split; [exists v0; split; assumption|split; [exists v1; split; assumption|exact G2]].
  - intros u r u' w Hu [v [H1 H2]].
    destruct (lin_scale Ψ u r u' v Hu H1) as [v' [H0 H3]].
    destruct (lin_scale Φ v r v' w H3 H2) as [w' [G0 G1]].
    exists w'; split; [exists v'; split; assumption|exact G1].
Defined.

(** *** The fifth law: a greatest related vector

    Wood and Atkey's fifth law of linear maps, kept as a property of a
    map rather than a field of [lin]: for every [u], a greatest [w] with
    [lrel Ψ u w].  Every map the library builds has one; [psem_lin]
    (rule descriptions, below) uses it to give each premise of a rule one
    usage in the result. *)
Definition lgreatest (Ψ : lin) : Prop :=
  forall u, exists w, lrel Ψ u w /\ forall w', lrel Ψ u w' -> ule w' w.

(** A map with the fifth law is [≤] its greatest vector, at each [u]. *)
Lemma lgreatest_iff Ψ : lgreatest Ψ -> forall u, exists m, forall w, lrel Ψ u w <-> ule w m.
Proof.
  intros H u; destruct (H u) as [m [Hm Hg]]; exists m; intros w; split; [apply Hg|].
  intros Hw; exact (lin_mono Ψ u u m w (ule_refl u) Hw Hm).
Qed.

Lemma lgreatest_lid : lgreatest lid.
Proof. intros u; exists u; split; [apply ule_refl|exact (fun w' H => H)]. Qed.

Lemma lgreatest_lunder x y Ψ : lgreatest Ψ -> lgreatest (lunder x y Ψ).
Proof.
  intros H u; destruct (H (utail x u)) as [m [Hm Hg]]; exists (ucons m y (uhead x u)).
  split; [split; [rewrite utail_ucons; exact Hm|rewrite uhead_ucons; apply rle_refl]|].
  intros w' [H1 H2]; apply (ule_ucons_iff _ _ y); rewrite utail_ucons, uhead_ucons; split; [apply Hg, H1|exact H2].
Qed.

Lemma lgreatest_lsingle x p : lgreatest (lsingle x p).
Proof. intros u; exists (uadd (utail x u) (uscale (uhead x u) p)); split; [apply ule_refl|exact (fun w' H => H)]. Qed.

Lemma lgreatest_lwk y : lgreatest (lwk y).
Proof. intros u; exists (ucons u y rzero); split; [apply ule_refl|exact (fun w' H => H)]. Qed.

Lemma lgreatest_lcomp Ψ Φ : lgreatest Ψ -> lgreatest Φ -> lgreatest (lcomp Ψ Φ).
Proof.
  intros H1 H2 u; destruct (H1 u) as [m1 [Hm1 Hg1]]; destruct (H2 m1) as [m2 [Hm2 Hg2]].
  exists m2; split; [exists m1; split; assumption|].
  intros w' [v [Hv Hw]]; apply Hg2; exact (lin_mono Φ v m1 w' w' (Hg1 v Hv) (ule_refl _) Hw).
Qed.

End Linear.

(** ** The image of a vector along a map of variables

    [uimg f u] adds the usages of the variables [f] sends to the same
    place: its value at [y] is the sum of [u]'s values at the [v] with
    [f v = y].  It is the sum of [uᵥ · δ (f v)] over [u]'s support (any
    list of [u]'s variables with no repetition that has its support gives
    the same sum, [uimg_any]), linear and monotone.  Along a renaming
    ([UsageRen.lren]) it is Wood and Atkey's [I_{f×id}]: contraction
    adds the two usages, weakening gives the new variable [0]. *)

Section Image.

Context {R : Type} {RS : PoSemiring R} {RL : PoSemiringLaws R}.

Definition key_dec (a b : label * nat) : {a = b} + {a <> b}.
Proof. decide equality; [apply Nat.eq_dec|apply String.string_dec]. Defined.

(** The variables where [u] is not [0], once each. *)
Definition ukeys (u : use) : list (label * nat) :=
  nodup key_dec (map (fun e => match e with (x, i, _) => (x, i) end) (vsupport u)).

Lemma In_ukeys u x i : In (x, i) (ukeys u) <-> vget u x i <> rzero.
Proof.
  unfold ukeys; rewrite nodup_In, in_map_iff; split.
  - intros [[[y j] a] [E Hin]]; injection E as -> ->; apply In_vsupport in Hin as [-> Ha]; exact Ha.
  - intros H; exists (x, i, vget u x i); split; [reflexivity|apply In_vsupport; split; [reflexivity|exact H]].
Qed.

Lemma NoDup_ukeys u : NoDup (ukeys u).
Proof. apply NoDup_nodup. Qed.

Definition uimg_at (f : var 0 -> var 0) (u : use) (k : label * nat) : use :=
  uscale (vget u (fst k) (snd k)) (udelta (f (fvar (fst k) (snd k)))).

Definition uimg (f : var 0 -> var 0) (u : use) : use := usum (uimg_at f u) (ukeys u).

(** The sum leaves out the variables where [u] is [0]. *)
Lemma usum_filter f u l :
  usum (uimg_at f u) l = usum (uimg_at f u) (filter (fun k => if req_dec (vget u (fst k) (snd k)) rzero then false else true) l).
Proof.
  induction l as [|k l IH]; [reflexivity|]; cbn [filter]; rewrite ?usum_cons.
  destruct (req_dec (vget u (fst k) (snd k)) rzero) as [E|E]; [|rewrite IH; reflexivity].
  unfold uimg_at at 1; rewrite E, uscale_zero, uadd_zero_l; exact IH.
Qed.

(** Any list of variables without repetition that has [u]'s support. *)
Theorem uimg_any f u l : NoDup l -> (forall x i, vget u x i <> rzero -> In (x, i) l) ->
  uimg f u = usum (uimg_at f u) l.
Proof.
  intros Hl Hin; unfold uimg; rewrite (usum_filter f u l), (usum_filter f u (ukeys u)).
  apply usum_perm, NoDup_Permutation; [apply NoDup_filter, NoDup_ukeys|apply NoDup_filter, Hl|].
  intros [x i]; rewrite !filter_In; cbn [fst snd].
  destruct (req_dec (vget u x i) rzero) as [E|E]; [split; intros [_ H]; discriminate H|].
  rewrite In_ukeys; split; intros [H _]; split; [apply Hin, E|reflexivity|exact E|reflexivity].
Qed.

(** The keys of two vectors together. *)
Lemma ukeys2 u w : NoDup (nodup key_dec (app (ukeys u) (ukeys w))) /\
  (forall x i, vget u x i <> rzero -> In (x, i) (nodup key_dec (app (ukeys u) (ukeys w)))) /\
  (forall x i, vget w x i <> rzero -> In (x, i) (nodup key_dec (app (ukeys u) (ukeys w)))).
Proof.
  split; [apply NoDup_nodup|split; intros x i H; apply nodup_In, in_or_app; [left|right]; apply In_ukeys, H].
Qed.

Lemma uimg_uzero f : uimg f uzero = uzero.
Proof. rewrite (uimg_any f uzero nil); [reflexivity|constructor|intros x i H; rewrite vget_uzero in H; congruence]. Qed.

Lemma uimg_uadd f u w : uimg f (uadd u w) = uadd (uimg f u) (uimg f w).
Proof.
  destruct (ukeys2 u w) as [Hn [Hu Hw]].
  rewrite (uimg_any f u _ Hn Hu), (uimg_any f w _ Hn Hw), (uimg_any f (uadd u w) _ Hn), <- usum_uadd.
  - apply usum_ext; intros k _; unfold uimg_at; rewrite vget_uadd, uadd_scale_l; reflexivity.
  - intros x i H; rewrite vget_uadd in H; destruct (req_dec (vget u x i) rzero) as [E|E]; [|apply Hu, E].
    apply Hw; rewrite E, radd_zero_l in H; exact H.
Qed.

Lemma uimg_uscale f r u : uimg f (uscale r u) = uscale r (uimg f u).
Proof.
  rewrite (uimg_any f (uscale r u) (ukeys u)); [|apply NoDup_ukeys|].
  - unfold uimg; rewrite <- usum_uscale; apply usum_ext; intros k _; unfold uimg_at; rewrite vget_uscale, uscale_uscale; reflexivity.
  - intros x i H; apply In_ukeys; intros E; rewrite vget_uscale, E, rmul_zero_r in H; congruence.
Qed.

Lemma uimg_udelta f v : uimg f (udelta v) = udelta (f v).
Proof.
  destruct v as [[[y|] j] Hv]; [|exfalso; apply Is_true_s_elim in Hv; destruct j; discriminate].
  change (mk_var (mk_rvar (Some y) j) Hv) with (@fvar 0 y j).
  rewrite (uimg_any f _ ((y, j) :: nil)); [|repeat constructor; intros []|].
  - rewrite ?usum_cons, ?usum_nil; unfold uimg_at; cbn [fst snd].
    rewrite vget_udelta, String.eqb_refl, Nat.eqb_refl, uadd_zero_r; apply uscale_one.
  - intros x i H; rewrite vget_udelta in H.
    destruct (String.eqb_spec y x) as [<-|]; [destruct (Nat.eqb_spec i j) as [<-|]|]; cbn in H; [left; reflexivity|congruence..].
Qed.

Lemma uimg_ext f g u : (forall v, f v = g v) -> uimg f u = uimg g u.
Proof. intros H; apply usum_ext; intros k _; unfold uimg_at; rewrite H; reflexivity. Qed.

Lemma uimg_mono f u w : ule u w -> ule (uimg f u) (uimg f w).
Proof.
  intros H; destruct (ukeys2 u w) as [Hn [Hu Hw]]; rewrite (uimg_any f u _ Hn Hu), (uimg_any f w _ Hn Hw).
  apply usum_mono; intros k; apply ule_scale; [apply H|apply ule_refl].
Qed.

(** The image of any combination of basis vectors. *)
Lemma uimg_usum f (c : label * nat -> R) (h : label * nat -> var 0) l :
  uimg f (usum (fun k => uscale (c k) (udelta (h k))) l) = usum (fun k => uscale (c k) (udelta (f (h k)))) l.
Proof.
  induction l as [|k l IH]; rewrite ?usum_cons, ?usum_nil; [apply uimg_uzero|].
  rewrite uimg_uadd, uimg_uscale, uimg_udelta, IH; reflexivity.
Qed.

Lemma vget_usum_delta (c : label * nat -> R) l x i : NoDup l ->
  vget (usum (fun k => uscale (c k) (udelta (fvar (fst k) (snd k)))) l) x i = if in_dec key_dec (x, i) l then c (x, i) else rzero.
Proof.
  induction 1 as [|[y j] l Hy _ IH]; rewrite ?usum_cons, ?usum_nil; [apply vget_uzero|].
  rewrite vget_uadd, vget_uscale, vget_udelta, IH; cbn [fst snd].
  destruct (in_dec key_dec (x, i) ((y, j) :: l)) as [[E|Hin]|Hn].
  - injection E as -> ->; rewrite String.eqb_refl, Nat.eqb_refl; cbn [andb]; rewrite rmul_one_r.
    destruct (in_dec key_dec (x, i) l); [contradiction|rewrite radd_comm; apply radd_zero_l].
  - destruct (in_dec key_dec (x, i) l) as [_|]; [|contradiction].
    destruct (String.eqb_spec y x) as [<-|]; [destruct (Nat.eqb_spec i j) as [<-|]|]; cbn [andb];
      [contradiction|rewrite rmul_zero_r, radd_zero_l; reflexivity..].
  - destruct (in_dec key_dec (x, i) l) as [Hin|]; [exfalso; apply Hn; right; exact Hin|].
    destruct (String.eqb_spec y x) as [<-|]; [destruct (Nat.eqb_spec i j) as [<-|]|]; cbn [andb];
      [exfalso; apply Hn; left; reflexivity|rewrite rmul_zero_r, radd_zero_l; reflexivity..].
Qed.

(** Every vector is the sum of its values times basis vectors. *)
Lemma uimg_id u : uimg (fun v => v) u = u.
Proof.
  apply vmap_ext; intros x i.
  pose proof (vget_usum_delta (fun k => vget u (fst k) (snd k)) (ukeys u) x i (NoDup_ukeys u)) as E.
  etransitivity; [exact E|]; clear E.
  destruct (in_dec key_dec (x, i) (ukeys u)) as [_|Hn]; [reflexivity|].
  destruct (req_dec (vget u x i) rzero) as [E|E]; [symmetry; exact E|exfalso; apply Hn, In_ukeys, E].
Qed.

Lemma uimg_comp f g u : uimg g (uimg f u) = uimg (fun v => g (f v)) u.
Proof. exact (uimg_usum g (fun k => vget u (fst k) (snd k)) (fun k => f (fvar (fst k) (snd k))) (ukeys u)). Qed.


(** A vector extended by [x] is its image along the weakening past [x]
    plus [x⁰]'s usage. *)
Lemma uimg_weaken x u : uimg (rn_var ⟦ \ x as _ ⟧) u = ucons u x rzero.
Proof.
  transitivity (ucons (uimg (fun v => v) u) x rzero); [|rewrite uimg_id; reflexivity].
  unfold uimg; induction (ukeys u) as [|k l IH]; rewrite ?usum_cons, ?usum_nil; [symmetry; apply ucons_uzero|].
  rewrite IH; unfold uimg_at; cbv beta; rewrite udelta_shift, uscale_ucons, rmul_zero_r, uadd_ucons, radd_zero_l; reflexivity.
Qed.

Lemma uimg_ucons f u x q :
  uimg f (ucons u x q) = uadd (uimg (fun v => f (rn_var ⟦ \ x as _ ⟧ v)) u) (uscale q (udelta (f (fvar x 0)))).
Proof.
  assert (E : ucons u x q = uadd (ucons u x rzero) (uscale q (udelta (fvar x 0)))).
  { rewrite udelta_here, uscale_ucons, uscale_uzero, rmul_one_r, uadd_ucons, uadd_zero_r, radd_zero_l; reflexivity. }
  rewrite E, uimg_uadd, uimg_uscale, uimg_udelta, <- uimg_weaken, uimg_comp; reflexivity.
Qed.

End Image.

(** The linear map of the image along [f]. *)
Section ImageMap.

Context {R : Type} {RS : PoSemiring R} {RL : PoSemiringLaws R}.

Definition limg (f : var 0 -> var 0) : lin.
Proof.
  refine (Lin (fun u w => ule w (uimg f u)) _ _ _ _).
  - intros u u' w w' Hu Hw H; eapply ule_trans; [exact Hw|eapply ule_trans; [exact H|apply uimg_mono, Hu]].
  - intros u w Hu H; eapply ule_trans; [exact H|rewrite <- (uimg_uzero f); apply uimg_mono, Hu].
  - intros u u0 u1 w Hu H; exists (uimg f u0), (uimg f u1); split; [apply ule_refl|split; [apply ule_refl|]].
    rewrite <- uimg_uadd; eapply ule_trans; [exact H|apply uimg_mono, Hu].
  - intros u r u' w Hu H; exists (uimg f u'); split; [apply ule_refl|].
    rewrite <- uimg_uscale; eapply ule_trans; [exact H|apply uimg_mono, Hu].
Defined.

Lemma lgreatest_limg f : lgreatest (limg f).
Proof. intros u; exists (uimg f u); split; [apply ule_refl|exact (fun w' H => H)]. Qed.

End ImageMap.

(** ** Rule descriptions

    Wood and Atkey's [Premises] (2022), for the usages of a rule: how the
    conclusion's usage [u] is made of its premises', [a] (the [i]th
    premise's usage is [nth i a uzero]).  [pv i] is the [i]th premise;
    [ptop] asks nothing ([⊤]); [punit] asks [u ≤ 0] ([I∗]); [pand p q]
    gives [u] to both ([×̇], additive); [pstar p q] splits it,
    [u ≤ u₁ + u₂] ([∗], multiplicative); [pscale r p] scales it,
    [u ≤ r · u₁] ([r ·]).  A rule states its usages as one [psem], and its
    other premises as usual at [nth i a uzero]; e.g. an application
    [psem (pstar (pv 0) (pscale r (pv 1))) [u₁; u₂] u], for
    [u ≤ u₁ + r · u₂].

    What the traversal needs from a rule's usages is then one lemma for
    every rule ([psem_lin]): along a linear map with the fifth law, a
    conclusion related to [w] has premises related to [b] with [w]
    described by [b] as [u] by [a].  Subusaging is [psem_sub].  The
    premises themselves (subterms, binders) are the user's: the
    description is of usages only, so that the rules stay ordinary
    constructors with the usual induction principle. *)

Section Premises.

Context {R : Type} {RS : PoSemiring R} {RL : PoSemiringLaws R}.

Inductive premises : Type :=
| pv (i : nat)
| ptop
| punit
| pand (p q : premises)
| pstar (p q : premises)
| pscale (r : R) (p : premises).

Fixpoint psem (p : premises) (a : list use) (u : use) : Prop :=
  match p with
  | pv i => ule u (nth i a uzero)
  | ptop => True
  | punit => ule u uzero
  | pand p q => psem p a u /\ psem q a u
  | pstar p q => exists u1 u2, ule u (uadd u1 u2) /\ psem p a u1 /\ psem q a u2
  | pscale r p => exists u1, ule u (uscale r u1) /\ psem p a u1
  end.

(** Subusaging: a description holds of less. *)
Lemma psem_sub p a u w : ule w u -> psem p a u -> psem p a w.
Proof.
  revert u w; induction p as [i| | |p IHp q IHq|p _ q _|r p _]; cbn [psem]; intros u w Hw H.
  - eapply ule_trans; eassumption.
  - exact I.
  - eapply ule_trans; eassumption.
  - destruct H as [H1 H2]; split; [eapply IHp|eapply IHq]; eassumption.
  - destruct H as [u1 [u2 [Hu [H1 H2]]]]; exists u1, u2; split; [eapply ule_trans; eassumption|split; assumption].
  - destruct H as [u1 [Hu H1]]; exists u1; split; [eapply ule_trans; eassumption|exact H1].
Qed.

(** Each vector of [a] related to its greatest by [Ψ]. *)
Lemma lgreatest_list Ψ : lgreatest Ψ -> forall a,
  exists b, Forall2 (fun u w => lrel Ψ u w /\ forall w', lrel Ψ u w' -> ule w' w) a b.
Proof.
  intros H a; induction a as [|u a [b IH]]; [exists nil; constructor|].
  destruct (H u) as [m Hm]; exists (m :: b); constructor; assumption.
Qed.

(** Along [Ψ]: the premises' usages related to [b], with [w] described
    by [b] as [u] is by [a]. *)
Theorem psem_lin Ψ p a u w : lgreatest Ψ -> psem p a u -> lrel Ψ u w ->
  exists b, Forall2 (lrel Ψ) a b /\ psem p b w.
Proof.
  intros HΨ Hp Hw; destruct (lgreatest_list Ψ HΨ a) as [b Hb]; exists b.
  split; [eapply Forall2_impl; [|exact Hb]; intros ? ? []; assumption|].
  revert u w Hp Hw; induction p as [i| | |p IHp q IHq|p IHp q IHq|r p IHp]; cbn [psem]; intros u w Hp Hw.
  - assert (Hi : forall a b, Forall2 (fun u w => lrel Ψ u w /\ forall w', lrel Ψ u w' -> ule w' w) a b -> forall i,
                   (lrel Ψ (nth i a uzero) (nth i b uzero) /\ forall w', lrel Ψ (nth i a uzero) w' -> ule w' (nth i b uzero))
                   \/ (nth i a uzero = uzero /\ nth i b uzero = uzero)).
    { clear; induction 1 as [|u w a b H _ IH]; intros [|i]; cbn [nth]; [right; split; reflexivity..|left; exact H|apply IH]. }
    destruct (Hi a b Hb i) as [[_ Hg]|[Ea Eb]].
    + apply Hg; exact (lin_mono Ψ u _ w w Hp (ule_refl w) Hw).
    + rewrite Eb; rewrite Ea in Hp; exact (lin_zero Ψ u w Hp Hw).
  - exact I.
  - exact (lin_zero Ψ u w Hp Hw).
  - destruct Hp as [H1 H2]; split; [eapply IHp|eapply IHq]; eassumption.
  - destruct Hp as [u1 [u2 [Hu [H1 H2]]]].
    destruct (lin_add Ψ u u1 u2 w Hu Hw) as [w1 [w2 [G1 [G2 G]]]].
    exists w1, w2; split; [exact G|split; [eapply IHp|eapply IHq]; eassumption].
  - destruct Hp as [u1 [Hu H1]].
    destruct (lin_scale Ψ u r u1 w Hu Hw) as [w1 [G1 G]].
    exists w1; split; [exact G|eapply IHp; eassumption].
Qed.

End Premises.

(** ** Environments

    [env P σ Ψ Γ Δ], Wood and Atkey's environment: for each [v ~ A] of
    [Γ], the term [σ] puts for [v] is a [P] at [A] in [Δ], used [w], for
    every pair [u], [w] that [Ψ] relates with [u] at most [v]'s basis
    vector.  The look-up is over every such pair, so one environment
    serves every subterm (their "relocation"). *)

(** The renaming judgement: a variable of [Δ] with the value, used at
    most once.  (The syntax's [Subst] is an argument, so that its
    variables [tv] are found from [T].) *)
Definition uis_var {R : Type} {RS : PoSemiring R} {T : nat -> Type} {tv : forall K, var K -> T K} {Sb : Subst T tv} {V : Type}
    (Δ : ctx V) (r : use) (t : T 0) (A : V) : Prop :=
  exists y, t = tv 0 y /\ has Δ y A /\ ule r (udelta y).

Section Env.

Context {R : Type} {RS : PoSemiring R} {RL : PoSemiringLaws R}.
Context {T : nat -> Type} {tv : forall K, var K -> T K} {Sb : Subst T tv} {V : Type}.

Local Abbreviation L := (@subst_law T tv Sb).

Definition env (P : ctx V -> use -> T 0 -> V -> Prop) (σ : adj T 0 0) (Ψ : lin) (Γ Δ : ctx V) : Prop :=
  All Γ (fun v A => forall u w, lrel Ψ u w -> ule u (udelta v) -> P Δ w (subst σ (tv 0 v)) A).

(** What a judgement must provide (their kits): to be used less ([psh]),
    a variable used once ([vr]), and weakening by an entry used [0]
    ([wk]). *)
Record kit (P : ctx V -> use -> T 0 -> V -> Prop) : Prop := {
  k_psh : forall Δ w w' t A, ule w w' -> P Δ w' t A -> P Δ w t A;
  k_vr : forall Δ v A, has Δ v A -> P Δ (udelta v) (tv 0 v) A;
  k_wk : forall Δ w t A y B, P Δ w t A -> P (ctx_cons Δ y B) (ucons w y rzero) (subst ⟦ \ y as _ ⟧ t) A }.

Lemma uis_var_kit : kit uis_var.
Proof.
  constructor.
  - intros Δ w w' t A Hw [y [-> [Hy Hr]]]; exists y; split; [reflexivity|split; [exact Hy|eapply ule_trans; eassumption]].
  - intros Δ v A Hv; exists v; split; [reflexivity|split; [exact Hv|apply ule_refl]].
  - intros Δ w t A y B [z [-> [Hz Hr]]]; exists (rn_var ⟦ \ y as _ ⟧ z); split; [apply sub_tv_rename, apply_var_weaken|].
    split; [apply has_shift, Hz|rewrite udelta_shift; apply ule_ucons; [exact Hr|apply rle_refl]].
Qed.

Lemma env_lin P σ (Ψ Ψ' : lin) Γ Δ :
  (forall u w, lrel Ψ' u w -> lrel Ψ u w) -> env P σ Ψ Γ Δ -> env P σ Ψ' Γ Δ.
Proof. intros HΨ H v A Hv u w Hw; apply H, HΨ, Hw; exact Hv. Qed.

#[local] Transparent identity out_free in_free cform cform_id.

Theorem env_id P Γ : kit P -> env P identity lid Γ Γ.
Proof.
  intros K v A Hv u w Hw Hu; rewrite (sl_id _ _ _ L).
  apply (k_psh _ K _ w (udelta v)); [exact (ule_trans _ _ _ Hw Hu)|apply (k_vr _ K), Hv].
Qed.

(** Weakening the target by a [y] used [0]. *)
Theorem env_weaken P σ Ψ Γ Δ y B :
  kit P -> env P σ Ψ Γ Δ -> env P ⟦ | Γ \ y as _ | Γ[σ] ⟧ (lcomp Ψ (lwk y)) Γ (ctx_cons Δ y B).
Proof.
  intros K H v A Hv u w [m [H1 H2]] Hu; change ⟦ | Γ \ y as _ | Γ[σ] ⟧ with (out_free y σ).
  rewrite out_free_compose, <- (sl_comp _ _ _ L).
  apply (k_psh _ K _ w (ucons m y rzero)); [exact H2|apply (k_wk _ K), (H v A Hv u m H1 Hu)].
Qed.

(** Going under a binder, [x] in the source and [y] in the target. *)
Theorem env_under P σ Ψ Γ Δ x y A :
  kit P -> env P σ Ψ Γ Δ -> env P ⟦ x | Γ \ y | Γ[σ] ⟧ (lunder x y Ψ) (ctx_cons Γ x A) (ctx_cons Δ y A).
Proof.
  intros K H; change ⟦ x | Γ \ y | Γ[σ] ⟧ with (in_free x (Rename (fvar y 0)) (out_free y σ)).
  apply All_cons; split.
  - intros u w [H1 H2] Hu.
    rewrite (sub_tv_rename _ _ (fvar y 0)) by apply apply_var_in_free_here.
    apply (k_psh _ K _ w (udelta (fvar y 0))); [|apply (k_vr _ K), has_here].
    rewrite udelta_here; apply (ule_ucons_iff _ _ y); rewrite utail_ucons, uhead_ucons; split.
    + eapply lin_zero; [|exact H1]; rewrite <- (utail_udelta_here x); apply ule_utail, Hu.
    + eapply rle_trans; [exact H2|]; rewrite <- (uhead_udelta_here x); apply Hu.
  - intros v B Hv u w [H1 H2] Hu.
    rewrite (sub_tv_same _ (out_free y σ) _ v) by apply apply_var_in_free_shift.
    rewrite out_free_compose, <- (sl_comp _ _ _ L).
    apply (k_psh _ K _ w (ucons (utail y w) y rzero)).
    + apply (ule_ucons_iff _ _ y); rewrite utail_ucons, uhead_ucons; split; [apply ule_refl|].
      eapply rle_trans; [exact H2|]; rewrite <- (uhead_udelta_shift x v); apply Hu.
    + apply (k_wk _ K), (H v B Hv (utail x u)); [exact H1|].
      rewrite <- (utail_udelta_shift x v); apply ule_utail, Hu.
Qed.

(** A singleton substitution, by a term used [p]. *)
Theorem env_single P Γ x A p (t : T 0) :
  kit P -> P Γ p t A -> env P ⟦ x := t ⟧ (lsingle x p) (ctx_cons Γ x A) Γ.
Proof.
  intros K Ht; change (⟦ x := t ⟧ : adj T 0 0) with (in_free x (Bind t identity) (@identity T 0)).
  apply All_cons; split.
  - intros u w Hw Hu.
    rewrite (sub_tv_bind _ _ t identity) by apply apply_var_in_free_here; rewrite (sl_id _ _ _ L).
    apply (k_psh _ K _ w p); [|exact Ht].
    eapply ule_trans; [exact Hw|].
    apply (ule_trans _ (uadd uzero (uscale rone p))); [|rewrite uadd_zero_l, uscale_one; apply ule_refl].
    apply ule_add; [rewrite <- (utail_udelta_here x); apply ule_utail, Hu|].
    apply ule_scale; [rewrite <- (uhead_udelta_here x); apply Hu|apply ule_refl].
  - intros v B Hv u w Hw Hu.
    rewrite (sub_tv_rename _ _ v); [|rewrite apply_var_in_free_shift; apply apply_var_identity].
    apply (k_psh _ K _ w (udelta v)); [|apply (k_vr _ K), Hv].
    eapply ule_trans; [exact Hw|].
    apply (ule_trans _ (uadd (udelta v) (uscale rzero p))); [|rewrite uscale_zero, uadd_comm, uadd_zero_l; apply ule_refl].
    apply ule_add; [rewrite <- (utail_udelta_shift x v); apply ule_utail, Hu|].
    apply ule_scale; [rewrite <- (uhead_udelta_shift x v); apply Hu|apply ule_refl].
Qed.

End Env.
