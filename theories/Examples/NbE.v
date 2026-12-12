(** * Normalisation by evaluation for the simply typed λ-calculus

    [STLC.v]'s terms and types, evaluated into Rocq's own functions and
    read back as βη-normal forms.

    The model is Kripke's over renamings: a function type's meaning takes
    a renaming before its argument ([sem]), so that a value can be moved
    past a new name ([sem_ren]).  Worlds are the free names: a value
    means a term of scope [0], and a renaming [renaming 0 0] is a move
    between worlds.  Reading a function back ([reify]) goes under its
    binder with one fixed name [y]: the function is applied along
    [⟦ \ y as _ ⟧], which shifts every [y] it holds to [y¹], to [y⁰]
    reflected, and the result is closed over [y].  No name is chosen
    fresh.

    Evaluation recurses on a typing derivation ([deriv], in [Type]),
    into an environment of values for the derivation's context ([env]).

    Soundness ([nbe_sound]): the normal form is βη-convertible to the
    term, and β-normal.  The proof is a Kripke logical relation between
    terms and values ([R]).  [normalise]: every term STLC types has a
    normal form.  Every equation between substitutions is [names]. *)

From Stdlib Require Import Bool StrictProp String.
From ShiftedNames.Core Require Import Label Var Adjustment Indexed Syntax Names Context
  Single SingleSubst SingleNames Renaming.
From ShiftedNames.Examples Require Import Lambda STLC.
From ShiftedNames.Tests Require Import SameForm.
Open Scope ctx_scope.

(** ** βη-conversion, at any scope *)

Inductive conv (N : nat) : tm N -> tm N -> Prop :=
| c_refl t : conv N t t
| c_sym t u : conv N t u -> conv N u t
| c_trans t u w : conv N t u -> conv N u w -> conv N t w
| c_beta b u : conv N (tapp (tlam b) u) (subst ⟦ · := u ⟧ b)
| c_eta t : conv N t (tlam (tapp (subst ⟦ \ · as _ ⟧ t) (tvar bvar0)))
| c_app t t' u u' : conv N t t' -> conv N u u' -> conv N (tapp t u) (tapp t' u')
| c_lam b b' : conv (S N) b b' -> conv N (tlam b) (tlam b').

Arguments conv {N} t u.

Lemma conv_eq {N} {t u : tm N} u' : conv t u -> u = u' -> conv t u'.
Proof. intros H <-; exact H. Qed.

Theorem conv_subst {N} {t u : tm N} : conv t u -> forall M (σ : sub N M), conv (subst σ t) (subst σ u).
Proof.
  induction 1 as [N t|N t u _ IH|N t u w _ IH1 _ IH2|N b u|N t|N t t' u u' _ IHt _ IHu|N b b' _ IH];
    intros M σ.
  - apply c_refl.
  - apply c_sym, IH.
  - eapply c_trans; [apply IH1|apply IH2].
  - cbn; names; refine (conv_eq _ (c_beta _ _ _) _); names; same_form.
  - cbn; names; refine (conv_eq _ (c_eta _ _) _); cbn; names; same_form.
  - cbn; names; apply c_app; [apply IHt|apply IHu].
  - cbn; names; apply c_lam, IH.
Qed.

(** ** Normal and neutral forms *)

Inductive nf : forall N, tm N -> Prop :=
| nf_lam N b : nf (S N) b -> nf N (tlam b)
| nf_const N n : nf N (tconst n)
| nf_ne N t : ne N t -> nf N t
with ne : forall N, tm N -> Prop :=
| ne_var N v : ne N (tvar v)
| ne_app N t u : ne N t -> nf N u -> ne N (tapp t u).

Scheme nf_mind := Induction for nf Sort Prop
  with ne_mind := Induction for ne Sort Prop.
Combined Scheme nf_ne_mind from nf_mind, ne_mind.

Lemma nf_rename :
  (forall N t, nf N t -> forall M (r : renaming N M), nf M (rename r t)) /\
  (forall N t, ne N t -> forall M (r : renaming N M), ne M (rename r t)).
Proof.
  apply nf_ne_mind.
  - intros N b _ IH M r; cbn; names; apply nf_lam, IH.
  - intros N n M r; apply nf_const.
  - intros N t _ IH M r; apply nf_ne, IH.
  - intros N v M r; rewrite rename_var; apply ne_var.
  - intros N t u _ IHt _ IHu M r; cbn; names; apply ne_app; [apply IHt|apply IHu].
Qed.

(** ** The model

    A value of base type is a normal form; of a function type, a
    function from a renaming and a value.  A value moves along a
    renaming: a normal form is renamed, a function composes the
    renaming with the one it is given. *)
Fixpoint sem (A : ty) : Type :=
  match A with
  | Base => tm 0
  | Fn A B => forall r : renaming 0 0, sem A -> sem B
  end.

Definition sem_ren (A : ty) : renaming 0 0 -> sem A -> sem A :=
  match A with
  | Base => fun r n => rename r n
  | Fn A B => fun r f s a => f (r ⨾ s) a
  end.

(** The name a function is read back under. *)
Definition y : label := "y"%string.

(** Reading back, and reflecting a neutral term. *)
Fixpoint reify (A : ty) : sem A -> tm 0 :=
  match A with
  | Base => fun n => n
  | Fn A B => fun f =>
      tlam (rename ⟦ y \ · ⟧ (reify B (f ⟦ \ y as _ ⟧ (reflect A (tvar (fvar y 0))))))
  end
with reflect (A : ty) : tm 0 -> sem A :=
  match A with
  | Base => fun n => n
  | Fn A B => fun n r a => reflect B (tapp (rename r n) (reify A a))
  end.

(** ** Evaluation

    Typing derivations, in [Type]: evaluation recurses on them.  A
    binder is typed by opening it with one name, which evaluation
    binds. *)
Inductive deriv (Γ : ctx ty) : tm 0 -> ty -> Type :=
| dVAR v A : Γ ∋ v ~ A -> deriv Γ (tvar v) A
| dBASE k : deriv Γ (tconst k) Base
| dLAM x body A B : deriv (Γ & x ~ A) (subst ⟦ · \ x ⟧ body) B -> deriv Γ (tlam body) (Fn A B)
| dAPP f e A B : deriv Γ f (Fn A B) -> deriv Γ e A -> deriv Γ (tapp f e) B.

(** An environment: a value for each entry of the context. *)
Definition env (Γ : ctx ty) : Type := forall (v : var 0) A, Γ ∋ v ~ A -> sem A.

Definition env_ren {Γ} (r : renaming 0 0) (ρ : env Γ) : env Γ := fun v A h => sem_ren A r (ρ v A h).

(** Extending an environment with a value for [x⁰].  A variable of
    [Γ & x ~ A] is [x⁰], of type [A], or one of [Γ]'s shifted past [x],
    which [⟦ x as x⁰ ⟧] shifts back.  Deciding which is a computation
    (so that [nbe] runs); at [x⁰], the value is cast to the type the
    context gives, which is [A]. *)
Definition ty_eq_dec (A B : ty) : {A = B} + {A <> B}.
Proof. decide equality. Defined.

Lemma rn_var_contract_shift x (v : var 0) : rn_var ⟦ x as (fvar x 0) ⟧ (vshift_free x v) = v.
Proof. unfold rn_var; rewrite apply_var_contract_shift; reflexivity. Qed.

Definition cons_view {Γ : ctx ty} {x A} (v : var 0) {B} (h : Γ & x ~ A ∋ v ~ B) :
  (A = B /\ v = fvar x 0) + {v' : var 0 | v = vshift_free x v' /\ Γ ∋ v' ~ B}.
Proof.
  destruct (rvar_eqb (var_raw v) (mk_rvar (Some x) 0)) eqn:E.
  - assert (e : v = fvar x 0) by (apply var_eq, (reflect_iff _ _ (rvar_eqb_spec _ _)), E).
    destruct (ty_eq_dec A B) as [AB|n]; [left; split; assumption|exfalso].
    pose proof (has_here (N := 0) Γ x A) as h'; subst v; unfold has in *; congruence.
  - right; exists (rn_var ⟦ x as (fvar x 0) ⟧ v).
    destruct (has_cons_cases _ _ _ _ _ h) as [[e _]|[v' [-> h']]].
    + rewrite e, rvar_eqb_refl in E; discriminate.
    + rewrite rn_var_contract_shift; split; [reflexivity|exact h'].
Defined.

Definition ext {Γ x A} (ρ : env Γ) (a : sem A) : env (Γ & x ~ A) :=
  fun v B h =>
    match cons_view v h with
    | inl e => eq_rect A sem a B (match e with conj AB _ => AB end)
    | inr (exist _ v' e) => ρ v' B (match e with conj _ h' => h' end)
    end.

(** A function's value, at a renaming and an argument, is its body's in
    the environment moved along the renaming and extended. *)
Fixpoint eval {Γ t A} (D : deriv Γ t A) : env Γ -> sem A :=
  match D in deriv _ t A return env _ -> sem A with
  | dVAR _ v A h => fun ρ => ρ v A h
  | dBASE _ k => fun _ => tconst k
  | dLAM _ x body A B D => fun ρ r a => eval D (ext (env_ren r ρ) a)
  | dAPP _ f e A B Df De => fun ρ => eval Df ρ identity (eval De ρ)
  end.

(** Normalisation: evaluation in the environment of the context's
    variables, reflected, then reading back. *)
Definition nbe {Γ t A} (D : deriv Γ t A) : tm 0 := reify A (eval D (fun v B _ => reflect B (tvar v))).

(** ** The logical relation

    [R A t a]: the value [a] means the term [t].  At base type, [a] is a
    normal form convertible to [t]; at a function type, [a] at any
    renaming [r] sends a value meaning [u] to one meaning [t] renamed by
    [r] applied to [u]. *)
Fixpoint R (A : ty) : tm 0 -> sem A -> Prop :=
  match A with
  | Base => fun t n => conv t n /\ nf 0 n
  | Fn A B => fun t f => forall r u a, R A u a -> R B (tapp (rename r t) u) (f r a)
  end.

Lemma R_conv A : forall t t' a, R A t a -> conv t' t -> R A t' a.
Proof.
  induction A as [|A _ B IHB]; cbn [R].
  - intros t t' n [Hc Hn] H; split; [exact (c_trans _ _ _ _ H Hc)|exact Hn].
  - intros t t' f H Ht r u a Ha; apply (IHB _ _ _ (H r u a Ha)).
    apply c_app; [apply conv_subst, Ht|apply c_refl].
Qed.

(** Along a renaming. *)
Lemma R_ren A r t a : R A t a -> R A (rename r t) (sem_ren A r a).
Proof.
  destruct A as [|A B]; cbn [R sem_ren].
  - intros [Hc Hn]; split; [apply conv_subst, Hc|apply (proj1 nf_rename _ _ Hn)].
  - intros H s u b Hb; specialize (H (r ⨾ s) u b Hb); names in H; names; exact H.
Qed.

(** Reading back gives a normal form convertible to the term; a neutral
    term reflected means any term convertible to it. *)
Lemma reify_reflect A :
  (forall t a, R A t a -> conv t (reify A a) /\ nf 0 (reify A a)) /\
  (forall t n, conv t n -> ne 0 n -> R A t (reflect A n)).
Proof.
  induction A as [|A [IHA IHA'] B [IHB IHB']]; cbn [R reify reflect].
  - split; [intros t a H; exact H|intros t n Hc Hn; split; [exact Hc|apply nf_ne, Hn]].
  - split.
    + intros t f H.
      assert (Hy : R A (tvar (fvar y 0)) (reflect A (tvar (fvar y 0)))) by (apply IHA'; [apply c_refl|apply ne_var]).
      destruct (IHB _ _ (H ⟦ \ y as _ ⟧ _ _ Hy)) as [Hc Hn]; split.
      * pose proof (conv_subst Hc _ (to_adj ⟦ y \ · ⟧)) as H'; cbn in H'; names in H'.
        exact (c_trans _ _ _ _ (c_eta _ _) (c_lam _ _ _ H')).
      * apply nf_lam, (proj1 nf_rename _ _ Hn).
    + intros t n Hc Hn r u a Ha; destruct (IHA _ _ Ha) as [Hc' Hn'].
      apply IHB'; [apply c_app; [apply conv_subst, Hc|exact Hc']|].
      apply ne_app; [apply (proj2 nf_rename _ _ Hn)|exact Hn'].
Qed.

(** An environment means a substitution when each of its values means
    the substitution's term at that variable. *)
Definition Renv {Γ} (σ : sub 0 0) (ρ : env Γ) : Prop := forall (v : var 0) A h, R A (subst σ (tvar v)) (ρ v A h).

(** A variable shifted past [x] is the variable weakened. *)
Lemma tvar_wk_free x (v : var 0) : tvar (vshift_free x v) = subst ⟦ \ x as _ ⟧ (tvar v).
Proof. symmetry; apply sub_tv_rename, apply_var_weaken. Qed.

Lemma Renv_ext {Γ x A} σ (ρ : env Γ) (a : sem A) :
  R A (subst σ (tvar (fvar x 0))) a ->
  (forall v B h, R B (subst σ (subst ⟦ \ x as _ ⟧ (tvar v))) (ρ v B h)) ->
  Renv σ (ext (x := x) ρ a).
Proof.
  intros Ha Hρ v B h; unfold ext.
  destruct (cons_view v h) as [[AB ->]|[v' [-> h']]].
  - destruct AB; exact Ha.
  - rewrite tvar_wk_free; apply Hρ.
Qed.

(** The fundamental lemma: a typed term's value, in an environment
    meaning [σ], means the term substituted by [σ]. *)
Theorem fundamental {Γ t A} (D : deriv Γ t A) : forall σ ρ, Renv σ ρ -> R A (subst σ t) (eval D ρ).
Proof.
  induction D as [Γ v A h|Γ k|Γ x body A B D IH|Γ f e A B Df IHf De IHe]; intros σ ρ Hρ.
  - apply Hρ.
  - cbn; names; split; [apply c_refl|apply nf_const].
  - intros r u a Ha.
    refine (R_conv _ _ _ _ (IH ⟦ x := u | σ ⨾ to_adj r ⟧ _ _) _).
    + apply Renv_ext; [names; exact Ha|].
      intros v B' h; pose proof (R_ren _ r _ _ (Hρ v B' h)) as H.
      unfold env_ren; names in H; names; exact H.
    + cbn; names; refine (conv_eq _ (c_beta _ _ _) _); names; same_form.
  - pose proof (IHf σ ρ Hρ identity _ _ (IHe σ ρ Hρ)) as H.
    cbn; names; names in H; exact H.
Qed.

(** ** Soundness

    The context's variables, reflected, mean the identity; so a typed
    term's normal form is convertible to it, and normal. *)
Theorem nbe_sound {Γ t A} (D : deriv Γ t A) : conv t (nbe D) /\ nf 0 (nbe D).
Proof.
  apply (proj1 (reify_reflect A)).
  assert (H : Renv (Γ := Γ) identity (fun v B _ => reflect B (tvar v))).
  { intros v B _; apply (proj2 (reify_reflect B)); [names; apply c_refl|apply ne_var]. }
  pose proof (fundamental D identity _ H) as H'; names in H'; exact H'.
Qed.

(** Every term [STLC.v] types has a derivation, the binder opened with
    [y]; so every typed term has a normal form. *)
Lemma deriv_of_types {Γ t A} : Γ ⊢ t ~ A -> inhabited (deriv Γ t A).
Proof.
  induction 1 as [Γ v A h|Γ k|Γ body A B _ IH|Γ f e A B _ [Df] _ [De]].
  - constructor; exact (dVAR _ v A h).
  - constructor; apply dBASE.
  - destruct (IH y) as [D]; constructor; exact (dLAM _ y body A B D).
  - constructor; exact (dAPP _ f e A B Df De).
Qed.

Corollary normalise {Γ t A} : Γ ⊢ t ~ A -> exists n, conv t n /\ nf 0 n.
Proof. intros H; destruct (deriv_of_types H) as [D]; exists (nbe D); apply nbe_sound. Qed.

(** ** Running it

    [f : Base → Base] is η-expanded, and [(λ g. λ z. g (g z)) f]
    normalised. *)
Definition f : label := "f"%string.
Definition g : label := "g"%string.
Definition z : label := "z"%string.
Definition Γf : ctx ty := ∅ & f ~ Fn Base Base.

Example nbe_eta :
  nbe (dVAR Γf (fvar f 0) (Fn Base Base) (has_here _ _ _)) = tlam (tapp (tvar (fvar f 0)) (tvar bvar0)).
Proof. reflexivity. Qed.

Definition twice {N} : tm N :=
  tlam (tlam (tapp (tvar (@bvar (S (S N)) 1 stt)) (tapp (tvar (@bvar (S (S N)) 1 stt)) (tvar bvar0)))).

Definition twice_f : deriv Γf (tapp twice (tvar (fvar f 0))) (Fn Base Base).
Proof.
  refine (dAPP _ _ _ (Fn Base Base) _ (dLAM _ g (tlam (tapp (tvar (@bvar 2 1 stt)) (tapp (tvar (@bvar 2 1 stt)) (tvar bvar0)))) _ _
    (dLAM _ z (tapp (tvar (fvar g 0)) (tapp (tvar (fvar g 0)) (tvar bvar0))) Base Base _)) (dVAR _ _ _ (has_here _ _ _))).
  refine (dAPP _ (tvar (fvar g 0)) _ Base _ (dVAR _ _ _ _) (dAPP _ (tvar (fvar g 0)) (tvar (fvar z 0)) Base _ (dVAR _ _ _ _) (dVAR _ _ _ _)));
    reflexivity.
Defined.

Example nbe_twice : nbe twice_f = tlam (tapp (tvar (fvar f 0)) (tapp (tvar (fvar f 0)) (tvar bvar0))).
Proof. reflexivity. Qed.

Print Assumptions nbe_sound.
Print Assumptions normalise.
