(** * A graded linear calculus: ⊗, &, ⊕, ! and 1

    Wood and Atkey's calculus over any partially ordered semiring [R]
    of usages: multiplicative pairs, units and functions split the
    usage, additive pairs share it, [!r] boxes scale it, and binders
    give their variables a usage ([LFn r]'s argument and [!r]'s
    contents used [r], the rest [1]).  Subusaging, the traversal
    (renaming, weakening, substitution) and subject reduction for every
    β-rule and evaluation context.

    The two variables a tensor elimination binds are opened with one
    name [x], into [Γ & x ~ A & x ~ B]: [x¹] is the first component,
    [x⁰] the second.  No freshness is asked for. *)

From Stdlib Require Import String StrictProp List.
Import ListNotations.
From ShiftedNames.Core Require Import Label Var Adjustment Indexed Syntax Names GPMap VMap Context Usage
  Single SingleLaws SingleSubst SingleNamesLaws SingleNames.
From ShiftedNames.Core Require UsageNorm.
From ShiftedNames.Tests Require Import SameForm.
Open Scope ctx_scope.

(** ** Terms *)

Inductive tm (N : nat) : Type :=
| tvar (v : var N)
| tunit
| tletunit (e b : tm N)
| tpair (e1 e2 : tm N)
| tletpair (e : tm N) (b : tm (S (S N)))
| tlam (b : tm (S N))
| tapp (f e : tm N)
| tbox (e : tm N)
| tletbox (e : tm N) (b : tm (S N))
| twith (e1 e2 : tm N)
| tfst (e : tm N)
| tsnd (e : tm N)
| tinl (e : tm N)
| tinr (e : tm N)
| tcase (e : tm N) (b1 b2 : tm (S N)).

Arguments tvar {N} v.
Arguments tunit {N}.
Arguments tletunit {N} e b.
Arguments tpair {N} e1 e2.
Arguments tletpair {N} e b.
Arguments tlam {N} b.
Arguments tapp {N} f e.
Arguments tbox {N} e.
Arguments tletbox {N} e b.
Arguments twith {N} e1 e2.
Arguments tfst {N} e.
Arguments tsnd {N} e.
Arguments tinl {N} e.
Arguments tinr {N} e.
Arguments tcase {N} e b1 b2.

Definition tm_s : fam 1 := Fam [0] tm.
Definition gr_sig : syntax 1 := [tm_s].

Fixpoint kl [g K L] (f : sub gr_sig 0 g K L) (t : tm @ K) : tm (first L) :=
  match t with
  | tvar v => at_var 0 f tvar v
  | tunit => tunit
  | tletunit e b => tletunit (kl f e) (kl f b)
  | tpair e1 e2 => tpair (kl f e1) (kl f e2)
  | tletpair e b => tletpair (kl f e) (kl (up 0 (up 0 f)) b)
  | tlam b => tlam (kl (up 0 f) b)
  | tapp g e => tapp (kl f g) (kl f e)
  | tbox e => tbox (kl f e)
  | tletbox e b => tletbox (kl f e) (kl (up 0 f) b)
  | twith e1 e2 => twith (kl f e1) (kl f e2)
  | tfst e => tfst (kl f e)
  | tsnd e => tsnd (kl f e)
  | tinl e => tinl (kl f e)
  | tinr e => tinr (kl f e)
  | tcase e b1 b2 => tcase (kl f e) (kl (up 0 f) b1) (kl (up 0 f) b2)
  end.

Definition grS := Syn gr_sig kl (@tvar).

Lemma gr_laws : Lawful grS.
Proof. lawful. Qed.

#[export] Instance tm_subst : Subst tm _ := lawful_subst gr_laws.

Abbreviation sub N M := (adj tm N M).

Lemma subst_id {N} (t : tm N) : subst identity t = t.
Proof. exact (sl_id _ _ _ (@NamesLaws.subst_law tm _ tm_subst) _ t). Qed.

(** ** Types and typing *)

Reserved Notation "Γ ; u ⊢ e ~ A" (at level 70, u at next level, e at next level).

Section Graded.

Context {R : Type} {RS : PoSemiring R} {RL : PoSemiringLaws R}.

Inductive ty : Type :=
| One
| Tensor (A B : ty)
| Fn (r : R) (A B : ty)
| Bang (r : R) (A : ty)
| With (A B : ty)
| Sum (A B : ty).

Inductive types (Γ : ctx ty) : use -> tm 0 -> ty -> Prop :=
| VAR u (v : var 0) A : Γ ∋ v ~ A -> ule u (udelta v) -> Γ ; u ⊢ tvar v ~ A
| UNIT u : ule u uzero -> Γ ; u ⊢ tunit ~ One
| LETUNIT u u1 u2 e b C : ule u (uadd u1 u2) -> Γ ; u1 ⊢ e ~ One -> Γ ; u2 ⊢ b ~ C -> Γ ; u ⊢ tletunit e b ~ C
| PAIR u u1 u2 e1 e2 A B : ule u (uadd u1 u2) -> Γ ; u1 ⊢ e1 ~ A -> Γ ; u2 ⊢ e2 ~ B -> Γ ; u ⊢ tpair e1 e2 ~ Tensor A B
| LETPAIR u u1 u2 e b A B C : ule u (uadd u1 u2) -> Γ ; u1 ⊢ e ~ Tensor A B ->
    (forall x, Γ & x ~ A & x ~ B ; ucons (ucons u2 x rone) x rone ⊢ subst ⟦ ·; · \ x; x ⟧ b ~ C) ->
    Γ ; u ⊢ tletpair e b ~ C
| LAM u b r A B : (forall x, Γ & x ~ A ; ucons u x r ⊢ subst ⟦ · \ x ⟧ b ~ B) -> Γ ; u ⊢ tlam b ~ Fn r A B
| APP u u1 u2 f e r A B : ule u (uadd u1 (uscale r u2)) -> Γ ; u1 ⊢ f ~ Fn r A B -> Γ ; u2 ⊢ e ~ A ->
    Γ ; u ⊢ tapp f e ~ B
| BOX u u1 e r A : ule u (uscale r u1) -> Γ ; u1 ⊢ e ~ A -> Γ ; u ⊢ tbox e ~ Bang r A
| LETBOX u u1 u2 e b r A C : ule u (uadd u1 u2) -> Γ ; u1 ⊢ e ~ Bang r A ->
    (forall x, Γ & x ~ A ; ucons u2 x r ⊢ subst ⟦ · \ x ⟧ b ~ C) -> Γ ; u ⊢ tletbox e b ~ C
| WITH u e1 e2 A B : Γ ; u ⊢ e1 ~ A -> Γ ; u ⊢ e2 ~ B -> Γ ; u ⊢ twith e1 e2 ~ With A B
| FST u e A B : Γ ; u ⊢ e ~ With A B -> Γ ; u ⊢ tfst e ~ A
| SND u e A B : Γ ; u ⊢ e ~ With A B -> Γ ; u ⊢ tsnd e ~ B
| INL u e A B : Γ ; u ⊢ e ~ A -> Γ ; u ⊢ tinl e ~ Sum A B
| INR u e A B : Γ ; u ⊢ e ~ B -> Γ ; u ⊢ tinr e ~ Sum A B
| CASE u u1 u2 e b1 b2 A B C : ule u (uadd u1 u2) -> Γ ; u1 ⊢ e ~ Sum A B ->
    (forall x, Γ & x ~ A ; ucons u2 x rone ⊢ subst ⟦ · \ x ⟧ b1 ~ C) ->
    (forall x, Γ & x ~ B ; ucons u2 x rone ⊢ subst ⟦ · \ x ⟧ b2 ~ C) -> Γ ; u ⊢ tcase e b1 b2 ~ C
where "Γ ; u ⊢ e ~ A" := (types Γ u e A).

Lemma conv {Γ u} e {e' A} : Γ ; u ⊢ e ~ A -> e = e' -> Γ ; u ⊢ e' ~ A.
Proof. intros H <-; exact H. Qed.

(** ** Subusaging *)

Theorem subusage {Γ u' e A} : Γ ; u' ⊢ e ~ A -> forall u, ule u u' -> Γ ; u ⊢ e ~ A.
Proof.
  induction 1; intros u0 Hle;
    first [apply LAM; intros x; apply H0, ule_ucons; [exact Hle|apply rle_refl]
          |econstructor; solve [eapply ule_trans; eassumption|eauto]].
Qed.

(** ** The traversal *)

Section Traverse.

Variable P : ctx ty -> use -> tm 0 -> ty -> Prop.
Hypothesis K : kit P.
Hypothesis HP : forall Δ w t A, P Δ w t A -> Δ ; w ⊢ t ~ A.

(** A multiplicative split, pushed through [Ψ]. *)
Lemma split {Ψ u u1 u2 w} : ule u (uadd u1 u2) -> lrel Ψ u w ->
  exists w1 w2, lrel Ψ u1 w1 /\ lrel Ψ u2 w2 /\ ule w (uadd w1 w2).
Proof. intros Hu Hw; exact (lin_add Ψ u u1 u2 w Hu Hw). Qed.

Theorem traverse {Γ u e A} :
  Γ ; u ⊢ e ~ A -> forall (σ : sub 0 0) Ψ Δ w, env P σ Ψ Γ Δ -> lrel Ψ u w -> Δ ; w ⊢ subst σ e ~ A.
Proof.
  induction 1 as
    [Γ u v A Hv Hu
    |Γ u Hu
    |Γ u u1 u2 e b C Hu _ IHe _ IHb
    |Γ u u1 u2 e1 e2 A B Hu _ IH1 _ IH2
    |Γ u u1 u2 e b A B C Hu _ IHe _ IHb
    |Γ u b r A B _ IHb
    |Γ u u1 u2 f e r A B Hu _ IHf _ IHe
    |Γ u u1 e r A Hu _ IHe
    |Γ u u1 u2 e b r A C Hu _ IHe _ IHb
    |Γ u e1 e2 A B _ IH1 _ IH2
    |Γ u e A B _ IHe
    |Γ u e A B _ IHe
    |Γ u e A B _ IHe
    |Γ u e A B _ IHe
    |Γ u u1 u2 e b1 b2 A B C Hu _ IHe _ IHb1 _ IHb2];
    intros σ Ψ Δ w Hσ Hw.
  - apply HP, (Hσ v A Hv u w Hw Hu).
  - apply UNIT, (lin_zero Ψ u w Hu Hw).
  - destruct (split Hu Hw) as [w1 [w2 [H1 [H2 H3]]]].
    cbn; names; eapply LETUNIT; [exact H3|apply (IHe σ Ψ Δ w1 Hσ H1)|apply (IHb σ Ψ Δ w2 Hσ H2)].
  - destruct (split Hu Hw) as [w1 [w2 [H1 [H2 H3]]]].
    cbn; names; eapply PAIR; [exact H3|apply (IH1 σ Ψ Δ w1 Hσ H1)|apply (IH2 σ Ψ Δ w2 Hσ H2)].
  - destruct (split Hu Hw) as [w1 [w2 [H1 [H2 H3]]]].
    cbn; names; eapply LETPAIR; [exact H3|apply (IHe σ Ψ Δ w1 Hσ H1)|]; intros x.
    refine (conv _ (IHb x _ _ (Δ & x ~ A & x ~ B) _
      (env_under P _ _ _ _ x x B K (env_under P σ Ψ Γ Δ x x A K Hσ)) _) _).
    + names; exact H2.
    + names; same_form.
  - cbn; names; constructor; intros x.
    refine (conv _ (IHb x _ _ (Δ & x ~ A) _ (env_under P σ Ψ Γ Δ x x A K Hσ) _) _).
    + names; exact Hw.
    + names; same_form.
  - destruct (lin_add Ψ u u1 (uscale r u2) w Hu Hw) as [w1 [w2' [H1 [H2 H3]]]].
    destruct (lin_scale Ψ (uscale r u2) r u2 w2' (ule_refl _) H2) as [w2 [H4 H5]].
    cbn; names; eapply APP; [|apply (IHf σ Ψ Δ w1 Hσ H1)|apply (IHe σ Ψ Δ w2 Hσ H4)].
    eapply ule_trans; [exact H3|apply ule_add; [apply ule_refl|exact H5]].
  - destruct (lin_scale Ψ u r u1 w Hu Hw) as [w1 [H1 H2]].
    cbn; names; eapply BOX; [exact H2|apply (IHe σ Ψ Δ w1 Hσ H1)].
  - destruct (split Hu Hw) as [w1 [w2 [H1 [H2 H3]]]].
    cbn; names; eapply LETBOX; [exact H3|apply (IHe σ Ψ Δ w1 Hσ H1)|]; intros x.
    refine (conv _ (IHb x _ _ (Δ & x ~ A) _ (env_under P σ Ψ Γ Δ x x A K Hσ) _) _).
    + names; exact H2.
    + names; same_form.
  - cbn; names; apply WITH; [apply (IH1 σ Ψ Δ w Hσ Hw)|apply (IH2 σ Ψ Δ w Hσ Hw)].
  - cbn; names; eapply FST; apply (IHe σ Ψ Δ w Hσ Hw).
  - cbn; names; eapply SND; apply (IHe σ Ψ Δ w Hσ Hw).
  - cbn; names; apply INL; apply (IHe σ Ψ Δ w Hσ Hw).
  - cbn; names; apply INR; apply (IHe σ Ψ Δ w Hσ Hw).
  - destruct (split Hu Hw) as [w1 [w2 [H1 [H2 H3]]]].
    cbn; names; eapply CASE; [exact H3|apply (IHe σ Ψ Δ w1 Hσ H1)| |]; intros x.
    + refine (conv _ (IHb1 x _ _ (Δ & x ~ A) _ (env_under P σ Ψ Γ Δ x x A K Hσ) _) _).
      * names; exact H2.
      * names; same_form.
    + refine (conv _ (IHb2 x _ _ (Δ & x ~ B) _ (env_under P σ Ψ Γ Δ x x B K Hσ) _) _).
      * names; exact H2.
      * names; same_form.
Qed.

End Traverse.

(** ** Renaming, weakening, substitution *)

Corollary renaming {Γ u e A} :
  Γ ; u ⊢ e ~ A -> forall (σ : sub 0 0) Ψ Δ w, env uis_var σ Ψ Γ Δ -> lrel Ψ u w -> Δ ; w ⊢ subst σ e ~ A.
Proof.
  apply traverse; [apply uis_var_kit|].
  intros Δ' w' t C [y [-> [Hy Hw]]]; apply VAR; assumption.
Qed.

Corollary weakening {Γ u e A} y B : Γ ; u ⊢ e ~ A -> Γ & y ~ B ; ucons u y rzero ⊢ subst ⟦ \ y as _ ⟧ e ~ A.
Proof.
  intros H.
  refine (conv _ (renaming H _ _ _ _ (env_weaken uis_var identity lid Γ Γ y B uis_var_kit (env_id uis_var Γ uis_var_kit)) _) _).
  - exists u; split; [apply ule_refl|apply ule_refl].
  - names; same_form.
Qed.

Lemma types_kit : kit types.
Proof.
  constructor.
  - intros Δ w w' t A Hw H; exact (subusage H w Hw).
  - intros Δ v A Hv; apply VAR; [exact Hv|apply ule_refl].
  - intros Δ w t A y B H; exact (weakening y B H).
Qed.

Corollary substitution {Γ u e A} :
  Γ ; u ⊢ e ~ A -> forall (σ : sub 0 0) Ψ Δ w, env types σ Ψ Γ Δ -> lrel Ψ u w -> Δ ; w ⊢ subst σ e ~ A.
Proof. apply traverse; [apply types_kit|intros; assumption]. Qed.

(** Instantiating [x], used [r], by a term used [p]: [u + r · p]. *)
Corollary instantiate {Γ u p b e A B} x r :
  Γ & x ~ A ; ucons u x r ⊢ b ~ B -> Γ ; p ⊢ e ~ A -> Γ ; uadd u (uscale r p) ⊢ subst ⟦ x := e ⟧ b ~ B.
Proof.
  intros Hb He; apply (substitution Hb _ (lsingle x p) Γ); [exact (env_single types Γ x A p e types_kit He)|names].
Qed.

(** Both variables of a tensor elimination, [x¹] then [x⁰]: the second
    term weakened past the first variable, then the first. *)
Corollary instantiate2 {Γ u p1 p2 b e1 e2 A B C} x :
  Γ & x ~ A & x ~ B ; ucons (ucons u x rone) x rone ⊢ b ~ C -> Γ ; p1 ⊢ e1 ~ A -> Γ ; p2 ⊢ e2 ~ B ->
  Γ ; uadd (uadd u p2) p1 ⊢ subst ⟦ x := e1 ⟧ (subst ⟦ x := (subst ⟦ \ x as _ ⟧ e2) ⟧ b) ~ C.
Proof.
  intros Hb H1 H2.
  pose proof (instantiate x rone Hb (weakening x A H2)) as H.
  apply (subusage (u' := uadd (uadd u p2) (uscale rone p1))); [|names].
  apply (instantiate (A := A) x rone); [|exact H1].
  apply (subusage H); names.
Qed.

(** ** Subject reduction *)

Inductive step : tm 0 -> tm 0 -> Prop :=
| s_beta b e : step (tapp (tlam b) e) (subst ⟦ · := e ⟧ b)
| s_unit b : step (tletunit tunit b) b
| s_pair e1 e2 b : step (tletpair (tpair e1 e2) b) (subst ⟦ · := e2; · := e1 ⟧ b)
| s_box e b : step (tletbox (tbox e) b) (subst ⟦ · := e ⟧ b)
| s_fst e1 e2 : step (tfst (twith e1 e2)) e1
| s_snd e1 e2 : step (tsnd (twith e1 e2)) e2
| s_inl e b1 b2 : step (tcase (tinl e) b1 b2) (subst ⟦ · := e ⟧ b1)
| s_inr e b1 b2 : step (tcase (tinr e) b1 b2) (subst ⟦ · := e ⟧ b2)
| s_app1 f f' e : step f f' -> step (tapp f e) (tapp f' e)
| s_app2 f e e' : step e e' -> step (tapp f e) (tapp f e')
| s_letunit e e' b : step e e' -> step (tletunit e b) (tletunit e' b)
| s_pair1 e1 e1' e2 : step e1 e1' -> step (tpair e1 e2) (tpair e1' e2)
| s_pair2 e1 e2 e2' : step e2 e2' -> step (tpair e1 e2) (tpair e1 e2')
| s_letpair e e' b : step e e' -> step (tletpair e b) (tletpair e' b)
| s_inbox e e' : step e e' -> step (tbox e) (tbox e')
| s_letbox e e' b : step e e' -> step (tletbox e b) (tletbox e' b)
| s_with1 e1 e1' e2 : step e1 e1' -> step (twith e1 e2) (twith e1' e2)
| s_with2 e1 e2 e2' : step e2 e2' -> step (twith e1 e2) (twith e1 e2')
| s_fst' e e' : step e e' -> step (tfst e) (tfst e')
| s_snd' e e' : step e e' -> step (tsnd e) (tsnd e')
| s_inl' e e' : step e e' -> step (tinl e) (tinl e')
| s_inr' e e' : step e e' -> step (tinr e) (tinr e')
| s_case e e' b1 b2 : step e e' -> step (tcase e b1 b2) (tcase e' b1 b2).

(** The β-rules, one lemma each: invert the redex, instantiate, and
    compare usages. *)

Lemma beta_lam {Γ u b e B} : Γ ; u ⊢ tapp (tlam b) e ~ B -> Γ ; u ⊢ subst ⟦ · := e ⟧ b ~ B.
Proof.
  intros H; inversion H; subst.
  match goal with Hf : _ ; _ ⊢ tlam _ ~ _ |- _ => inversion Hf; subst end.
  match goal with Hu : ule u _, Hb : forall x, _ ; _ ⊢ subst _ b ~ _, He : _ ; _ ⊢ e ~ _ |- _ =>
    eapply subusage; [|exact Hu]; refine (conv _ (instantiate "x"%string _ (Hb "x"%string) He) _) end.
  names; same_form.
Qed.

Lemma beta_unit {Γ u b C} : Γ ; u ⊢ tletunit tunit b ~ C -> Γ ; u ⊢ b ~ C.
Proof.
  intros H; inversion H; subst.
  match goal with Hz : _ ; _ ⊢ tunit ~ _ |- _ => inversion Hz; subst end.
  match goal with Hu : ule u _, Hz : ule _ uzero, Hb : _ ; _ ⊢ b ~ _ |- _ =>
    eapply subusage; [exact Hb|eapply ule_trans; [exact Hu|]];
    eapply ule_trans; [apply ule_add; [exact Hz|apply ule_refl]|] end.
  names.
Qed.

Lemma beta_pair {Γ u e1 e2 b C} : Γ ; u ⊢ tletpair (tpair e1 e2) b ~ C -> Γ ; u ⊢ subst ⟦ · := e2; · := e1 ⟧ b ~ C.
Proof.
  intros H; inversion H; subst.
  match goal with Hp : _ ; _ ⊢ tpair _ _ ~ _ |- _ => inversion Hp; subst end.
  match goal with Hu : ule u _, Hp : ule _ (uadd _ _), Hb : forall x, _ ; _ ⊢ subst _ b ~ _,
                  H1 : _ ; _ ⊢ e1 ~ _, H2 : _ ; _ ⊢ e2 ~ _ |- _ =>
    eapply subusage; [refine (conv _ (instantiate2 "x"%string (Hb "x"%string) H1 H2) _)|];
    [names; same_form|eapply ule_trans; [exact Hu|]];
    eapply ule_trans; [apply ule_add; [exact Hp|apply ule_refl]|] end.
  names.
Qed.

Lemma beta_box {Γ u e b C} : Γ ; u ⊢ tletbox (tbox e) b ~ C -> Γ ; u ⊢ subst ⟦ · := e ⟧ b ~ C.
Proof.
  intros H; inversion H; subst.
  match goal with Hp : _ ; _ ⊢ tbox _ ~ _ |- _ => inversion Hp; subst end.
  match goal with Hu : ule u _, Hp : ule _ (uscale _ _), Hb : forall x, _ ; _ ⊢ subst _ b ~ _,
                  He : _ ; _ ⊢ e ~ _ |- _ =>
    eapply subusage; [refine (conv _ (instantiate "x"%string _ (Hb "x"%string) He) _)|];
    [names; same_form|eapply ule_trans; [exact Hu|]];
    eapply ule_trans; [apply ule_add; [exact Hp|apply ule_refl]|] end.
  names.
Qed.

Lemma beta_case {Γ u e b1 b2 C} :
  (Γ ; u ⊢ tcase (tinl e) b1 b2 ~ C -> Γ ; u ⊢ subst ⟦ · := e ⟧ b1 ~ C) /\
  (Γ ; u ⊢ tcase (tinr e) b1 b2 ~ C -> Γ ; u ⊢ subst ⟦ · := e ⟧ b2 ~ C).
Proof.
  split; intros H; inversion H; subst;
    match goal with Hp : _ ; _ ⊢ _ e ~ Sum _ _ |- _ => inversion Hp; subst end;
    match goal with Hu : ule u _, Hb : forall x, _ ; _ ⊢ subst _ ?b ~ _, He : _ ; _ ⊢ e ~ _ |- _ ; _ ⊢ subst _ ?b ~ _ =>
      eapply subusage; [refine (conv _ (instantiate "x"%string _ (Hb "x"%string) He) _)|];
      [names; same_form|eapply ule_trans; [exact Hu|]] end;
    names.
Qed.

Theorem preservation {e e'} : step e e' -> forall Γ u A, Γ ; u ⊢ e ~ A -> Γ ; u ⊢ e' ~ A.
Proof.
  induction 1; intros Γ u T HT;
    [exact (beta_lam HT)|exact (beta_unit HT)|exact (beta_pair HT)|exact (beta_box HT)| |
     |exact (proj1 beta_case HT)|exact (proj2 beta_case HT)|..];
    inversion HT; subst;
    try (match goal with Hp : _ ; _ ⊢ twith _ _ ~ _ |- _ => inversion Hp; subst; assumption end);
    econstructor; eauto.
Qed.

(** ** Typing concrete terms: the splits found

    The rules ask the user for every split [u ≤ u₁ + u₂].  For a
    concrete term they are determined: each subterm is typed at the
    most it can be given (its "greatest" usage: a variable at its basis
    vector, a pair at the sum of its components'), and the conclusion's
    usage compared with that once, at the end.  The rules in that form,
    a binder opened with one name (by renaming, any name will do), and
    a tactic, [gtype], applying them; what is left are inequations of
    usages, for [names]. *)

(** One name is enough: the others by renaming [x] to them. *)
Lemma open_any {Γ u b r A B} x :
  Γ & x ~ A ; ucons u x r ⊢ subst ⟦ · \ x ⟧ b ~ B -> forall y, Γ & y ~ A ; ucons u y r ⊢ subst ⟦ · \ y ⟧ b ~ B.
Proof.
  intros H y.
  refine (conv _ (renaming H _ _ _ _ (env_under uis_var identity lid Γ Γ x y A uis_var_kit (env_id uis_var Γ uis_var_kit)) _) _);
    [names|names; same_form].
Qed.

Lemma open_any2 {Γ u b A B C} x :
  Γ & x ~ A & x ~ B ; ucons (ucons u x rone) x rone ⊢ subst ⟦ ·; · \ x; x ⟧ b ~ C ->
  forall y, Γ & y ~ A & y ~ B ; ucons (ucons u y rone) y rone ⊢ subst ⟦ ·; · \ y; y ⟧ b ~ C.
Proof.
  intros H y.
  refine (conv _ (renaming H _ _ _ _ (env_under uis_var _ _ _ _ x y B uis_var_kit
            (env_under uis_var identity lid Γ Γ x y A uis_var_kit (env_id uis_var Γ uis_var_kit))) _) _);
    [names|names; same_form].
Qed.

Lemma ule_cons_l u x r w : ule u (utail x w) -> rle r (uhead x w) -> ule (ucons u x r) w.
Proof. intros H1 H2; apply (ule_ucons_iff _ _ x); rewrite utail_ucons, uhead_ucons; split; assumption. Qed.

(** The body's usage [w] gives the binder's usage [r] and the rest's,
    [utail x w]. *)
Lemma open_tail {Γ w t r A B} x : Γ & x ~ A ; w ⊢ t ~ B -> rle r (uhead x w) -> Γ & x ~ A ; ucons (utail x w) x r ⊢ t ~ B.
Proof. intros H Hr; apply (subusage H), ule_cons_l; [apply ule_refl|exact Hr]. Qed.

Lemma gVAR {Γ} v A : Γ ∋ v ~ A -> Γ ; udelta v ⊢ tvar v ~ A.
Proof. intros H; apply VAR; [exact H|apply ule_refl]. Qed.

Lemma gUNIT {Γ} : Γ ; uzero ⊢ tunit ~ One.
Proof. apply UNIT, ule_refl. Qed.

Lemma gLETUNIT {Γ u1 u2 e b C} : Γ ; u1 ⊢ e ~ One -> Γ ; u2 ⊢ b ~ C -> Γ ; uadd u1 u2 ⊢ tletunit e b ~ C.
Proof. intros; eapply LETUNIT; [apply ule_refl|eassumption..]. Qed.

Lemma gPAIR {Γ u1 u2 e1 e2 A B} : Γ ; u1 ⊢ e1 ~ A -> Γ ; u2 ⊢ e2 ~ B -> Γ ; uadd u1 u2 ⊢ tpair e1 e2 ~ Tensor A B.
Proof. intros; eapply PAIR; [apply ule_refl|eassumption..]. Qed.

Lemma gLETPAIR {Γ u1 w e b A B C} x : Γ ; u1 ⊢ e ~ Tensor A B ->
  Γ & x ~ A & x ~ B ; w ⊢ subst ⟦ ·; · \ x; x ⟧ b ~ C ->
  rle rone (uhead x w) -> rle rone (uhead x (utail x w)) ->
  Γ ; uadd u1 (utail x (utail x w)) ⊢ tletpair e b ~ C.
Proof.
  intros He Hb H1 H2; eapply LETPAIR; [apply ule_refl|exact He|apply (open_any2 x)].
  apply (subusage Hb), ule_cons_l; [apply ule_cons_l; [apply ule_refl|exact H2]|exact H1].
Qed.

Lemma gLAM {Γ w b r A B} x : Γ & x ~ A ; w ⊢ subst ⟦ · \ x ⟧ b ~ B -> rle r (uhead x w) -> Γ ; utail x w ⊢ tlam b ~ Fn r A B.
Proof. intros H Hr; apply LAM, (open_any x), open_tail; assumption. Qed.

Lemma gAPP {Γ u1 u2 f e r A B} : Γ ; u1 ⊢ f ~ Fn r A B -> Γ ; u2 ⊢ e ~ A -> Γ ; uadd u1 (uscale r u2) ⊢ tapp f e ~ B.
Proof. intros; eapply APP; [apply ule_refl|eassumption..]. Qed.

Lemma gBOX {Γ u1 e r A} : Γ ; u1 ⊢ e ~ A -> Γ ; uscale r u1 ⊢ tbox e ~ Bang r A.
Proof. intros; eapply BOX; [apply ule_refl|eassumption]. Qed.

Lemma gLETBOX {Γ u1 w e b r A C} x : Γ ; u1 ⊢ e ~ Bang r A -> Γ & x ~ A ; w ⊢ subst ⟦ · \ x ⟧ b ~ C ->
  rle r (uhead x w) -> Γ ; uadd u1 (utail x w) ⊢ tletbox e b ~ C.
Proof. intros He Hb Hr; eapply LETBOX; [apply ule_refl|exact He|apply (open_any x), open_tail; assumption]. Qed.

(** Additive: both components at the first's usage, if the second's is
    no more. *)
Lemma gWITH {Γ u1 u2 e1 e2 A B} : Γ ; u1 ⊢ e1 ~ A -> Γ ; u2 ⊢ e2 ~ B -> ule u1 u2 -> Γ ; u1 ⊢ twith e1 e2 ~ With A B.
Proof. intros H1 H2 Hu; apply WITH; [exact H1|exact (subusage H2 _ Hu)]. Qed.

Lemma gCASE {Γ u1 w1 w2 e b1 b2 A B C} x : Γ ; u1 ⊢ e ~ Sum A B ->
  Γ & x ~ A ; w1 ⊢ subst ⟦ · \ x ⟧ b1 ~ C -> Γ & x ~ B ; w2 ⊢ subst ⟦ · \ x ⟧ b2 ~ C ->
  rle rone (uhead x w1) -> ule (ucons (utail x w1) x rone) w2 -> Γ ; uadd u1 (utail x w1) ⊢ tcase e b1 b2 ~ C.
Proof.
  intros He H1 H2 Hr Hw; eapply CASE; [apply ule_refl|exact He| |]; apply (open_any x).
  - apply open_tail; assumption.
  - exact (subusage H2 _ Hw).
Qed.

End Graded.

Notation "Γ ; u ⊢ e ~ A" := (types Γ u e A).

(** ** Concrete derivations, over [{0, 1, ω}] *)

(** Looking a name up in a concrete context. *)
Lemma has_same {V} (Γ : ctx V) x A j B : Γ ∋ @fvar 0 x j ~ B -> Γ & x ~ A ∋ @fvar 0 x (S j) ~ B.
Proof.
  intros H; refine (eq_rect _ (fun v => _ & _ ~ _ ∋ v ~ _) (has_shift Γ x A (fvar x j) B H) _ _).
  apply var_eq; cbn; unfold shift_rvar; cbn [v_label v_index]; rewrite label_eqb_refl; reflexivity.
Qed.

Lemma has_other {V} (Γ : ctx V) x A y j B : String.eqb x y = false -> Γ ∋ @fvar 0 y j ~ B -> Γ & x ~ A ∋ @fvar 0 y j ~ B.
Proof.
  intros E H; refine (eq_rect _ (fun v => _ & _ ~ _ ∋ v ~ _) (has_shift Γ x A (fvar y j) B H) _ _).
  assert (L : label_eqb (@Some label x) (@Some label y) = false)
    by (apply label_eqb_neq; intros [=->]; rewrite String.eqb_refl in E; discriminate).
  apply var_eq; cbn; unfold shift_rvar; cbn [v_label v_index]; rewrite L; reflexivity.
Qed.

Ltac has_find :=
  repeat first [ apply has_here | apply has_same | apply has_other; [reflexivity|] ].

Ltac gtype_step :=
  first
    [ lazymatch goal with |- _ ; _ ⊢ subst _ _ ~ _ => cbn; names end
    | eapply gVAR
    | eapply gUNIT
    | eapply gLETUNIT
    | eapply gPAIR
    | eapply (gLETPAIR "x"%string)
    | eapply (gLAM "x"%string)
    | eapply gAPP
    | eapply gBOX
    | eapply (gLETBOX "x"%string)
    | eapply gWITH
    | eapply (gCASE "x"%string)
    | eapply FST
    | eapply SND
    | eapply INL
    | eapply INR
    | lazymatch goal with |- _ ∋ _ ~ _ => has_find end ].

(** Type a concrete term: every split found; then the usage
    inequations, by [names]. *)
Ltac gtype := eapply subusage; [repeat gtype_step|]; names.

Section Lin3.

Open Scope string_scope.

Abbreviation gty := (@ty lin3).
Variable A B : gty.


(** Swapping a tensor: each component used once. *)
Example swap : ctx_empty ; uzero ⊢ tlam (tletpair (tvar bvar0) (tpair (tvar bvar0) (tvar (@bvar 3 1 stt)))) ~ Fn L1 (Tensor A B) (Tensor B A).
Proof. gtype. Qed.

(** Duplicating needs a box at [ω]. *)
Example dup : ctx_empty ; uzero ⊢ tlam (tletbox (tvar bvar0) (tpair (tvar bvar0) (tvar bvar0))) ~ Fn L1 (Bang Lw A) (Tensor A A).
Proof. gtype. Qed.

(** Applying twice uses the function [ω] times and the argument once. *)
Example twice : ctx_empty ; uzero
  ⊢ tlam (tlam (tapp (tvar (@bvar 2 1 stt)) (tapp (tvar (@bvar 2 1 stt)) (tvar bvar0)))) ~ Fn Lw (Fn L1 A A) (Fn L1 A A).
Proof. gtype. Qed.

(** An additive pair shares its argument. *)
Example with_share : ctx_empty ; uzero ⊢ tlam (twith (tvar bvar0) (tvar bvar0)) ~ Fn L1 A (With A A).
Proof. gtype. Qed.

(** Commuting a sum: each branch uses its variable once. *)
Example comm : ctx_empty ; uzero
  ⊢ tlam (tcase (tvar bvar0) (tinr (tvar bvar0)) (tinl (tvar bvar0))) ~ Fn L1 (Sum A B) (Sum B A).
Proof. gtype. Qed.

(** In an open context, at the usage it is given. *)
Example open_term : ctx_empty & "f" ~ Fn L1 A B & "a" ~ A ; uadd (udelta (fvar "f" 0)) (udelta (fvar "a" 0))
  ⊢ tapp (tvar (fvar "f" 0)) (tvar (fvar "a" 0)) ~ B.
Proof. gtype. Qed.

(** Not linear: [λ x. (x, x)] uses [x] twice, at [1].  [gtype] leaves
    what fails, [1 ≤ 1 + 1], false at [{0, 1, ω}]. *)
Example not_linear : ctx_empty ; uzero ⊢ tlam (tpair (tvar bvar0) (tvar bvar0)) ~ Fn L1 A (Tensor A A).
Proof.
  gtype.
  lazymatch goal with |- rle L1 (radd rone rone) => idtac end.
Abort.

End Lin3.
