(** * Normalisation by evaluation, untyped

    [Lambda.v]'s terms evaluated in an environment of semantic values
    and read back.  The semantic values ([dom]) are closures, constants
    and neutral terms over free names.  The evaluator ([eval]) is a
    definitional interpreter: a closure keeps its environment, and a free
    name evaluates to itself, a neutral.

    Reading a closure back goes under its binder with one fixed name
    [x]: the closure is weakened past [x] ([dwk]: every free name in it,
    in its environment's values and in its body, shifted), applied to
    [x⁰], and the result read back and closed over [x] ([⟦ x \ · ⟧]).
    No name is chosen fresh.

    A value means a term ([quote]), an environment a substitution
    ([esub]).  [nbe_sound]: the result is β-convertible to the term;
    [nbe_normal]: it is normal.  [nbef] runs it, with fuel
    ([nbef_sound]).  [interp_correct]: the interpreter agrees with the
    big-step semantics by substitution.

    Every step about substitutions is [names], except that a fact about
    what an environment means is stated at every variable ([seq]) and
    used through [subst_seq]: adjustments are data, and
    [⟦ · := (subst r u) | a ⟧] and [⟦ · := u⟨| r ⟩ | a ⟧] act alike
    without being equal. *)

From Stdlib Require Import Arith List Lia Bool StrictProp String.
From ShiftedNames.Core Require Import Label Var Adjustment Scoped Indexed Syntax Names GPMap NamesLaws
  Single SingleLaws SingleSubst SingleNamesLaws SingleNames Context Renaming ScopedRel.
From ShiftedNames.Examples Require Import Lambda.
From ShiftedNames.Tests Require Import SameForm.
Import ListNotations.

(** ** β-conversion, at any scope *)

Inductive conv (N : nat) : tm N -> tm N -> Prop :=
| c_refl t : conv N t t
| c_sym t u : conv N t u -> conv N u t
| c_trans t u w : conv N t u -> conv N u w -> conv N t w
| c_beta b u : conv N (tapp (tlam b) u) (subst ⟦ · := u ⟧ b)
| c_app t t' u u' : conv N t t' -> conv N u u' -> conv N (tapp t u) (tapp t' u')
| c_lam b b' : conv (S N) b b' -> conv N (tlam b) (tlam b').

Arguments conv {N} t u.

Lemma conv_eq {N} {t u : tm N} u' : conv t u -> u = u' -> conv t u'.
Proof. intros H <-; exact H. Qed.

Lemma conv_eq_l {N} {t u : tm N} t' : t' = t -> conv t u -> conv t' u.
Proof. intros -> H; exact H. Qed.

Theorem conv_subst {N} {t u : tm N} : conv t u -> forall M (σ : sub N M), conv (subst σ t) (subst σ u).
Proof.
  induction 1 as [N t|N t u _ IH|N t u w _ IH1 _ IH2|N b u|N t t' u u' _ IHt _ IHu|N b b' _ IH]; intros M σ.
  - apply c_refl.
  - apply c_sym, IH.
  - eapply c_trans; [apply IH1|apply IH2].
  - cbn; names; refine (conv_eq _ (c_beta _ _ _) _); names; same_form.
  - cbn; names; apply c_app; [apply IHt|apply IHu].
  - cbn; names; apply c_lam, IH.
Qed.

(** ** Semantic values *)

Inductive dom : Type :=
| dconst (n : nat)
| dclo {N} (ρ : env N) (b : tm (S N))
| dne (n : neu)
with neu : Type :=
| nvar (v : var 0)
| napp (n : neu) (d : dom)
with env : nat -> Type :=
| enil : env 0
| econs {N} (d : dom) (ρ : env N) : env (S N).

Scheme dom_mind := Induction for dom Sort Prop
  with neu_mind := Induction for neu Sort Prop
  with env_mind := Induction for env Sort Prop.
Combined Scheme dom_neu_env_mind from dom_mind, neu_mind, env_mind.

Fixpoint elookup {N} (ρ : env N) (i : nat) : option dom :=
  match ρ with
  | enil => None
  | econs d ρ => match i with 0 => Some d | S i => elookup ρ i end
  end.

(** What a value means: a closure is the abstraction with its
    environment substituted; an environment, the substitution of its
    values' meanings for the bound variables. *)
Fixpoint quote (d : dom) : tm 0 :=
  match d with
  | dconst n => tconst n
  | dclo ρ b => tlam (subst (lift (esub ρ)) b)
  | dne n => qneu n
  end
with qneu (n : neu) : tm 0 :=
  match n with
  | nvar v => tvar v
  | napp n d => tapp (qneu n) (quote d)
  end
with esub {N} (ρ : env N) : sub N 0 :=
  match ρ with
  | enil => identity
  | econs d ρ => ⟦ · := (quote d) | esub ρ ⟧
  end.

(** Weakening past [x]: every free name, in neutrals and in closures'
    bodies. *)
Fixpoint dwk (x : label) (d : dom) : dom :=
  match d with
  | dconst n => dconst n
  | dclo ρ b => dclo (ewk x ρ) (subst ⟦ \ x as _ ⟧ b)
  | dne n => dne (nwk x n)
  end
with nwk (x : label) (n : neu) : neu :=
  match n with
  | nvar v => nvar (vshift_free x v)
  | napp n d => napp (nwk x n) (dwk x d)
  end
with ewk (x : label) {N} (ρ : env N) : env N :=
  match ρ with
  | enil => enil
  | econs d ρ => econs (dwk x d) (ewk x ρ)
  end.

(** ** Evaluation and read-back *)

Inductive eval : forall N, env N -> tm N -> dom -> Prop :=
| ev_bvar N (ρ : env N) i Hv d : elookup ρ i = Some d -> eval N ρ (tvar (@mk_var N (mk_rvar None i) Hv)) d
| ev_fvar N (ρ : env N) x j : eval N ρ (tvar (fvar x j)) (dne (nvar (fvar x j)))
| ev_const N (ρ : env N) n : eval N ρ (tconst n) (dconst n)
| ev_lam N (ρ : env N) b : eval N ρ (tlam b) (dclo ρ b)
| ev_app N (ρ : env N) t u f a d : eval N ρ t f -> eval N ρ u a -> dapp f a d -> eval N ρ (tapp t u) d
with dapp : dom -> dom -> dom -> Prop :=
| ap_clo N (ρ : env N) b a d : eval (S N) (econs a ρ) b d -> dapp (dclo ρ b) a d
| ap_ne n a : dapp (dne n) a (dne (napp n a)).

Arguments eval {N} ρ t d.

Scheme eval_mind := Induction for eval Sort Prop
  with dapp_mind := Induction for dapp Sort Prop.
Combined Scheme eval_dapp_mind from eval_mind, dapp_mind.

Definition xl : label := "x"%string.

Inductive rb : dom -> tm 0 -> Prop :=
| rb_const n : rb (dconst n) (tconst n)
| rb_clo N (ρ : env N) b d n :
    dapp (dwk xl (dclo ρ b)) (dne (nvar (fvar xl 0))) d -> rb d n -> rb (dclo ρ b) (tlam (subst ⟦ xl \ · ⟧ n))
| rb_ne n m : rbn n m -> rb (dne n) m
with rbn : neu -> tm 0 -> Prop :=
| rbn_var v : rbn (nvar v) (tvar v)
| rbn_app n d m t : rbn n m -> rb d t -> rbn (napp n d) (tapp m t).

Scheme rb_mind := Induction for rb Sort Prop
  with rbn_mind := Induction for rbn Sort Prop.
Combined Scheme rb_rbn_mind from rb_mind, rbn_mind.

Definition nbe (t : tm 0) (n : tm 0) : Prop := exists d, eval enil t d /\ rb d n.

(** ** Variables under substitutions *)

(** A variable of scope [S N] other than the new bound one is an old one
    weakened past it. *)
Lemma tvar_wk {N} (w : var N) : tvar (rn_var rn_weaken_bound w) = subst ⟦ \ · as _ ⟧ (tvar w).
Proof. rewrite <- to_adj_weaken_bound, <- rename_def; symmetry; apply rename_var. Qed.

Lemma tvar_wk_free {N} x (v : var N) : tvar (vshift_free x v) = subst ⟦ \ x as _ ⟧ (tvar v).
Proof. symmetry; apply sub_tv_rename, apply_var_weaken. Qed.

Lemma tvar_ren {N M} (r : renaming N M) (v : var N) : subst (to_adj r) (tvar v) = tvar (rn_var r v).
Proof. rewrite <- rename_def; apply rename_var. Qed.

(** ** Environments as substitutions *)

Lemma esub_fvar {N} (ρ : env N) x j : subst (esub ρ) (tvar (fvar x j)) = tvar (fvar x j).
Proof.
  induction ρ as [|N d ρ IH]; cbn [esub]; [exact (sl_id _ _ _ tm_law _ _)|].
  replace (fvar x j : var (S N)) with (rn_var rn_weaken_bound (fvar x j : var N)) by (apply var_eq; reflexivity).
  rewrite tvar_wk, <- IH; names; same_form.
Qed.

Lemma esub_bvar {N} (ρ : env N) : forall i Hv d,
  elookup ρ i = Some d -> subst (esub ρ) (tvar (@mk_var N (mk_rvar None i) Hv)) = quote d.
Proof.
  induction ρ as [|N d0 ρ IH]; intros i Hv d Hl; [discriminate|].
  cbn [esub]; destruct i as [|i]; cbn in Hl.
  - injection Hl as <-.
    replace (@mk_var (S N) (mk_rvar None 0) Hv) with (@bvar0 N) by (apply var_eq; reflexivity).
    transitivity (subst ⟦ · := (quote d0) ⟧ (subst (lift (esub ρ)) (tvar bvar0))); [names; same_form|].
    rewrite (subst_lift_bvar0 (tv := @tvar)); exact (subst_single_bvar0 (tv := @tvar) _).
  - assert (Hw : Is_true_s (wf_var N (mk_rvar None i))) by (apply Is_true_s_intro; cbn in *; exact (Is_true_s_elim Hv)).
    replace (@mk_var (S N) (mk_rvar None (S i)) Hv) with (rn_var rn_weaken_bound (@mk_var N (mk_rvar None i) Hw))
      by (apply var_eq; reflexivity).
    rewrite tvar_wk, <- (IH i Hw d Hl); names; same_form.
Qed.

(** ** Substitutions equal at every variable *)

(** [seq σ τ]: [σ] and [τ] agree on variables.  Adjustments are data:
    [⟦ · := (subst r u) | a ⟧] and [⟦ · := u⟨| r ⟩ | a ⟧] act alike but
    are different values, so a fact about what an environment means is
    stated on variables, and used through [subst_seq]. *)
Abbreviation seq := (@srel tm _ tm_subst (fun K => @eq (tm K))).

Lemma seq_lift {N M} (σ τ : sub N M) : seq σ τ -> seq (lift σ) (lift τ).
Proof. apply srel_lift; [intros K v; reflexivity|intros K t u ->; reflexivity]. Qed.

Lemma subst_tapp {N M} (σ : sub N M) t u : subst σ (tapp t u) = tapp (subst σ t) (subst σ u).
Proof. cbn; names; same_form. Qed.

Lemma subst_tlam {N M} (σ : sub N M) b : subst σ (tlam b) = tlam (subst (lift σ) b).
Proof. cbn; names; same_form. Qed.

Lemma subst_comp {N M K} (a : sub M K) (b : sub N M) t : subst a (subst b t) = subst (b ⨾ a) t.
Proof. exact (sl_comp _ _ _ tm_law _ _ _ a b t). Qed.

Lemma subst_id {N} (t : tm N) : subst identity t = t.
Proof. exact (sl_id _ _ _ tm_law _ t). Qed.

Lemma subst_seq {N} (t : tm N) : forall M (σ τ : sub N M), seq σ τ -> subst σ t = subst τ t.
Proof.
  induction t as [N v|N n|N t1 IH1 t2 IH2|N b IH]; intros M σ τ H.
  - apply H.
  - reflexivity.
  - rewrite !subst_tapp, (IH1 _ σ τ H), (IH2 _ σ τ H); reflexivity.
  - rewrite !subst_tlam, (IH _ _ _ (seq_lift σ τ H)); reflexivity.
Qed.

(** ** Weakening a value is weakening what it means

    A weakened environment sends the old bound variables to weakened
    values and the free names to themselves: [⟦ x | esub ρ ⟧]. *)
Lemma wk_mind x :
  (forall d, quote (dwk x d) = subst ⟦ \ x as _ ⟧ (quote d)) /\
  (forall n, qneu (nwk x n) = subst ⟦ \ x as _ ⟧ (qneu n)) /\
  (forall N (ρ : env N), seq (esub (ewk x ρ)) ⟦ x | esub ρ ⟧).
Proof.
  apply dom_neu_env_mind.
  - intros n; cbn; names; same_form.
  - intros N ρ IH b; cbn [dwk quote].
    rewrite (subst_seq _ _ _ _ (seq_lift _ _ IH)), subst_tlam; names; same_form.
  - intros n IH; exact IH.
  - intros v; cbn [nwk qneu]; apply tvar_wk_free.
  - intros n IHn d IHd; cbn [nwk qneu]; rewrite IHn, IHd; cbn; names; same_form.
  - intros v; cbn [ewk esub]; names; same_form.
  - intros N d IHd ρ IHρ v; cbn [ewk esub]; destruct (tv_S_cases (tv := @tvar) v) as [->|[w ->]].
    + names; rewrite IHd; same_form.
    + names; rewrite IHρ; names; same_form.
Qed.

Lemma quote_wk x d : quote (dwk x d) = subst ⟦ \ x as _ ⟧ (quote d).
Proof. apply wk_mind. Qed.

(** ** Soundness: evaluation and read-back keep the meaning, up to β *)

Theorem eval_sound :
  (forall N (ρ : env N) t d, eval ρ t d -> conv (subst (esub ρ) t) (quote d)) /\
  (forall f a d, dapp f a d -> conv (tapp (quote f) (quote a)) (quote d)).
Proof.
  apply eval_dapp_mind.
  - intros N ρ i Hv d Hl; rewrite (esub_bvar ρ i Hv d Hl); apply c_refl.
  - intros N ρ x j; rewrite esub_fvar; apply c_refl.
  - intros N ρ n; cbn; names; apply c_refl.
  - intros N ρ b; cbn; names; apply c_refl.
  - intros N ρ t u f a d _ IHt _ IHu _ IHd; cbn; names.
    exact (c_trans _ _ _ _ (c_app _ _ _ _ _ IHt IHu) IHd).
  - intros N ρ b a d _ IH; cbn [quote].
    refine (c_trans _ _ _ _ (c_beta _ _ _) (conv_eq_l _ _ IH)); cbn [esub]; names; same_form.
  - intros n a; apply c_refl.
Qed.

(** [Q] and its η-expansion, if [Q] is an abstraction. *)
Lemma conv_eta_lam {N} (B : tm (S N)) :
  conv (tlam B) (tlam (tapp (subst ⟦ \ · as _ ⟧ (tlam B)) (tvar bvar0))).
Proof.
  apply c_lam, c_sym; refine (conv_eq _ (c_beta _ _ _) _); cbn; names; same_form.
Qed.

Theorem rb_sound :
  (forall d n, rb d n -> conv (quote d) n) /\ (forall m n, rbn m n -> conv (qneu m) n).
Proof.
  apply rb_rbn_mind.
  - intros n; apply c_refl.
  - intros N ρ b d n Hap _ IH.
    pose proof (proj2 eval_sound _ _ _ Hap) as H; rewrite quote_wk in H.
    pose proof (conv_subst (c_trans _ _ _ _ H IH) _ ⟦ xl \ · ⟧) as H'.
    cbn [quote qneu] in H' |- *.
    refine (c_trans _ _ _ _ (conv_eta_lam _) (c_lam _ _ _ (conv_eq_l _ _ H'))).
    rewrite !subst_tapp; names; same_form.
  - intros n m _ IH; exact IH.
  - intros v; apply c_refl.
  - intros n d m t _ IHn _ IHd; exact (c_app _ _ _ _ _ IHn IHd).
Qed.

Theorem nbe_sound t n : nbe t n -> conv t n.
Proof.
  intros [d [He Hr]].
  pose proof (proj1 eval_sound _ _ _ _ He) as H; cbn [esub] in H.
  rewrite subst_id in H.
  exact (c_trans _ _ _ _ H (proj1 rb_sound _ _ Hr)).
Qed.

(** ** The result is normal *)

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
  (forall N t, nf N t -> forall M (r : renaming N M), nf M (subst (to_adj r) t)) /\
  (forall N t, ne N t -> forall M (r : renaming N M), ne M (subst (to_adj r) t)).
Proof.
  apply nf_ne_mind.
  - intros N b _ IH M r; rewrite subst_tlam, <- to_adj_lift; apply nf_lam, IH.
  - intros N n M r; apply nf_const.
  - intros N t _ IH M r; apply nf_ne, IH.
  - intros N v M r; rewrite tvar_ren; apply ne_var.
  - intros N t u _ IHt _ IHu M r; rewrite subst_tapp; apply ne_app; [apply IHt|apply IHu].
Qed.

Theorem rb_normal : (forall d n, rb d n -> nf 0 n) /\ (forall m n, rbn m n -> ne 0 n).
Proof.
  apply rb_rbn_mind.
  - intros n; apply nf_const.
  - intros N ρ b d n _ _ IH; apply nf_lam.
    rewrite <- (to_adj_close (T := tm)); apply (proj1 nf_rename _ _ IH).
  - intros n m _ IH; apply nf_ne, IH.
  - intros v; apply ne_var.
  - intros n d m t _ IHn _ IHd; apply ne_app; assumption.
Qed.

Theorem nbe_normal t n : nbe t n -> nf 0 n.
Proof. intros [d [_ Hr]]; exact (proj1 rb_normal _ _ Hr). Qed.

(** ** Running it

    The relations as a function, with fuel: what it returns, the
    relations give. *)
Fixpoint evalf (fuel : nat) {N} (ρ : env N) (t : tm N) {struct fuel} : option dom :=
  match fuel with
  | 0 => None
  | S fuel =>
      match t with
      | tvar v =>
          match var_raw v with
          | mk_rvar None i => elookup ρ i
          | mk_rvar (Some x) j => Some (dne (nvar (fvar x j)))
          end
      | tconst n => Some (dconst n)
      | tlam b => Some (dclo ρ b)
      | tapp t u =>
          match evalf fuel ρ t, evalf fuel ρ u with
          | Some f, Some a => dappf fuel f a
          | _, _ => None
          end
      end
  end
with dappf (fuel : nat) (f a : dom) {struct fuel} : option dom :=
  match fuel with
  | 0 => None
  | S fuel =>
      match f with
      | dclo ρ b => evalf fuel (econs a ρ) b
      | dne n => Some (dne (napp n a))
      | dconst _ => None
      end
  end.

Lemma evalf_sound fuel :
  (forall N (ρ : env N) t d, evalf fuel ρ t = Some d -> eval ρ t d) /\
  (forall f a d, dappf fuel f a = Some d -> dapp f a d).
Proof.
  induction fuel as [|fuel [IHe IHa]]; [split; discriminate|split].
  - intros N ρ [[[[x|] j] Hv]|n|t u|b] d E; cbn in E.
    + injection E as <-; apply ev_fvar.
    + exact (ev_bvar _ ρ j Hv d E).
    + injection E as <-; apply ev_const.
    + destruct (evalf fuel ρ t) as [f|] eqn:Et; [|discriminate].
      destruct (evalf fuel ρ u) as [a|] eqn:Eu; [|discriminate].
      exact (ev_app _ _ _ _ _ _ _ (IHe _ _ _ _ Et) (IHe _ _ _ _ Eu) (IHa _ _ _ E)).
    + injection E as <-; apply ev_lam.
  - intros [n|M ρ b|m] a d E; cbn in E; [discriminate| |].
    + exact (ap_clo _ ρ b a d (IHe _ _ _ _ E)).
    + injection E as <-; apply ap_ne.
Qed.

Fixpoint rbf (fuel : nat) (d : dom) {struct fuel} : option (tm 0) :=
  match fuel with
  | 0 => None
  | S fuel =>
      match d with
      | dconst n => Some (tconst n)
      | dclo ρ b =>
          match dappf fuel (dwk xl d) (dne (nvar (fvar xl 0))) with
          | Some d' => match rbf fuel d' with Some n => Some (tlam (subst ⟦ xl \ · ⟧ n)) | None => None end
          | None => None
          end
      | dne m => rbnf fuel m
      end
  end
with rbnf (fuel : nat) (m : neu) {struct fuel} : option (tm 0) :=
  match fuel with
  | 0 => None
  | S fuel =>
      match m with
      | nvar v => Some (tvar v)
      | napp m d =>
          match rbnf fuel m, rbf fuel d with
          | Some m', Some t => Some (tapp m' t)
          | _, _ => None
          end
      end
  end.

Lemma rbf_sound fuel : (forall d n, rbf fuel d = Some n -> rb d n) /\ (forall m n, rbnf fuel m = Some n -> rbn m n).
Proof.
  induction fuel as [|fuel [IHd IHn]]; [split; discriminate|split].
  - intros [k|N ρ b|m] n E; cbn in E.
    + injection E as <-; apply rb_const.
    + destruct (dappf fuel _ _) as [d'|] eqn:Ea; [|discriminate].
      destruct (rbf fuel d') as [n'|] eqn:Er; [|discriminate]; injection E as <-.
      exact (rb_clo _ ρ b d' n' (proj2 (evalf_sound fuel) _ _ _ Ea) (IHd _ _ Er)).
    + apply rb_ne, IHn, E.
  - intros [v|m d] n E; cbn in E.
    + injection E as <-; apply rbn_var.
    + destruct (rbnf fuel m) as [m'|] eqn:Em; [|discriminate].
      destruct (rbf fuel d) as [t|] eqn:Et; [|discriminate]; injection E as <-.
      exact (rbn_app _ _ _ _ (IHn _ _ Em) (IHd _ _ Et)).
Qed.

Definition nbef (fuel : nat) (t : tm 0) : option (tm 0) :=
  match evalf fuel enil t with Some d => rbf fuel d | None => None end.

Theorem nbef_sound fuel t n : nbef fuel t = Some n -> conv t n /\ nf 0 n.
Proof.
  unfold nbef; destruct (evalf fuel enil t) as [d|] eqn:E; [|discriminate]; intros R.
  assert (H : nbe t n) by (exists d; split; [exact (proj1 (evalf_sound fuel) _ _ _ _ E)|exact (proj1 (rbf_sound fuel) _ _ R)]).
  split; [exact (nbe_sound _ _ H)|exact (nbe_normal _ _ H)].
Qed.

(** Church numerals: [two two] is four.  A read-back body is closed
    over [x], so its variable is [·] again.  (Run by [reflexivity]:
    [vm_compute] would also normalise the proofs in variables.) *)
Definition church2 {N} : tm N :=
  tlam (tlam (tapp (tvar (@bvar (S (S N)) 1 stt)) (tapp (tvar (@bvar (S (S N)) 1 stt)) (tvar bvar0)))).

Example nbe_two_two :
  nbef 100 (tapp church2 church2)
  = Some (tlam (tlam (tapp (tvar (@bvar (S (S _)) 1 stt)) (tapp (tvar (@bvar (S (S _)) 1 stt))
            (tapp (tvar (@bvar (S (S _)) 1 stt)) (tapp (tvar (@bvar (S (S _)) 1 stt)) (tvar bvar0))))))).
Proof. reflexivity. Qed.

(** A free name stays: [(λ y. y) f] is [f]. *)
Example nbe_free :
  nbef 10 (tapp (tlam (tvar bvar0)) (tvar (fvar "f"%string 0))) = Some (tvar (fvar "f"%string 0)).
Proof. reflexivity. Qed.

(** ** The interpreter agrees with substitution

    [eval] is a definitional interpreter: environments and closures,
    no substitution.  Against the big-step semantics by substitution
    (call by value, weak, with stuck applications of free names): what
    the interpreter returns means what substitution evaluates the term
    to. *)

Inductive whne : tm 0 -> Prop :=
| whne_var v : whne (tvar v)
| whne_app n a : whne n -> whne (tapp n a).

Inductive bs : tm 0 -> tm 0 -> Prop :=
| bs_var v : bs (tvar v) (tvar v)
| bs_const n : bs (tconst n) (tconst n)
| bs_lam b : bs (tlam b) (tlam b)
| bs_beta t u b a v : bs t (tlam b) -> bs u a -> bs (subst ⟦ · := a ⟧ b) v -> bs (tapp t u) v
| bs_stuck t u n a : bs t n -> whne n -> bs u a -> bs (tapp t u) (tapp n a).

Lemma quote_val :
  (forall d, bs (quote d) (quote d)) /\
  (forall n, whne (qneu n) /\ bs (qneu n) (qneu n)) /\
  (forall N (ρ : env N), True).
Proof.
  apply dom_neu_env_mind; cbn [quote qneu]; try solve [constructor|auto].
  - intros n [_ H]; exact H.
  - intros v; split; constructor.
  - intros n [Hw Hb] d Hd; split; [constructor; exact Hw|exact (bs_stuck _ _ _ _ Hb Hw Hd)].
Qed.

Theorem interp_correct :
  (forall N (ρ : env N) t d, eval ρ t d -> bs (subst (esub ρ) t) (quote d)) /\
  (forall f a d, dapp f a d -> forall t u, bs t (quote f) -> bs u (quote a) -> bs (tapp t u) (quote d)).
Proof.
  apply eval_dapp_mind.
  - intros N ρ i Hv d Hl; rewrite (esub_bvar ρ i Hv d Hl); apply quote_val.
  - intros N ρ x j; rewrite esub_fvar; apply bs_var.
  - intros N ρ n; cbn; names; apply bs_const.
  - intros N ρ b; rewrite subst_tlam; apply bs_lam.
  - intros N ρ t u f a d _ IHt _ IHu _ IHd; rewrite subst_tapp; exact (IHd _ _ IHt IHu).
  - intros N ρ b a d _ IH t u Ht Hu; cbn [quote] in Ht.
    refine (bs_beta _ _ _ _ _ Ht Hu _).
    replace (subst ⟦ · := (quote a) ⟧ (subst (lift (esub ρ)) b)) with (subst (esub (econs a ρ)) b)
      by (cbn [esub]; names; same_form).
    exact IH.
  - intros n a t u Ht Hu; exact (bs_stuck _ _ _ _ Ht (proj1 (proj1 (proj2 quote_val) n)) Hu).
Qed.

Corollary interp_closed t d : eval enil t d -> bs t (quote d).
Proof. intros H; pose proof (proj1 interp_correct _ _ _ _ H) as H'; cbn [esub] in H'; rewrite subst_id in H'; exact H'. Qed.

Print Assumptions nbef_sound.
Print Assumptions interp_closed.
