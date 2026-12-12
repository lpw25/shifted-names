(** * Substitutions on opaque terms: the normaliser is complete

    The second level of [docs/names.md]'s completeness: terms built from
    opaque term atoms, named variables [h ^ (o + i)] (with an index atom
    [o] or none) and substitution [t [a]],
    with adjustments built from the identity, adjustment atoms,
    composition, the weakening [p_h] past a label and the pairing
    [⟨σ, t⟩_h] (an entry on [h]).  The equations every syntax satisfies
    are the σ-calculus's, one copy per label, with the labels the facts
    order commuting ([seq], [teq]): the free substitution algebra over
    the atoms is these terms up to these equations.

    [names] converts a substitution into a term before normalising: into
    a variable it is a look-up through the substitution, into a term
    with a payload it composes with the payload ([push]); the result is
    an expression of the first level ([conv_a], [conv_t]).  Each equation
    holds in every comprehension model under the conversion
    ([free_model_sound]), and in the term model an expression means its
    normal form ([CComplete.tm_norm_all]).  So two terms (or two
    adjustments) equal in the free algebra have the same normal form
    ([free_complete_t], [free_complete_a]): [names] decides every
    equation that holds in every syntax.  (The converse is soundness,
    which every [names] proof gives.) *)

From Stdlib Require Import List.
From ShiftedNames.Core Require Import Label Normalise CNorm Comp CSound CComplete.
Import ListNotations.

(** ** The free algebra's terms and adjustments *)

Inductive fterm : Type :=
| FVarT (h : lexp) (o : option nat) (i : nat)
| FAtomT (u : nat)
| FSubstT (a : fadj) (t : fterm)
with fadj : Type :=
| FId
| FAtomA (n : nat)
| FComp (a b : fadj)
| FWk (h : lexp)
| FPair (h : lexp) (s : fadj) (t : fterm).

(** [FComp a b]: [b] acts first on a variable, as [ACompose a b]; as a
    map of environments, [a] first.  The lift under a binder for [h] is
    derived: [⟨p_h ⨾ σ, h₀⟩_h]. *)
Definition flift (h : lexp) (s : fadj) : fadj := FPair h (FComp (FWk h) s) (FVarT h None 0).

Section Free.

Variable F : order.

(** ** Its equations

    The σ-calculus with names: projection and pairing are inverse, a
    pairing composed is the pairing of the composites, substitution is
    an action of composition, and the labels the facts order commute.
    Nothing is said of [h ^ (j + 0)] under a pairing on [h], [j] an
    index atom: it is [t] only if [j] is 0. *)
Inductive teq : fterm -> fterm -> Prop :=
| teq_refl t : teq t t
| teq_sym t u : teq t u -> teq u t
| teq_trans t u v : teq t u -> teq u v -> teq t v
| teq_subst a a' t t' : seq a a' -> teq t t' -> teq (FSubstT a t) (FSubstT a' t')
| teq_id t : teq (FSubstT FId t) t
| teq_comp a b t : teq (FSubstT a (FSubstT b t)) (FSubstT (FComp a b) t)
| teq_hd h s t : teq (FSubstT (FPair h s t) (FVarT h None 0)) t
| teq_wk h o i : teq (FSubstT (FWk h) (FVarT h o i)) (FVarT h o (S i))
| teq_wk_other g h o i : lt_known F g h = true \/ lt_known F h g = true ->
    teq (FSubstT (FWk g) (FVarT h o i)) (FVarT h o i)
with seq : fadj -> fadj -> Prop :=
| seq_refl a : seq a a
| seq_sym a b : seq a b -> seq b a
| seq_trans a b c : seq a b -> seq b c -> seq a c
| seq_comp a a' b b' : seq a a' -> seq b b' -> seq (FComp a b) (FComp a' b')
| seq_pair h s s' t t' : seq s s' -> teq t t' -> seq (FPair h s t) (FPair h s' t')
| seq_id_l a : seq (FComp FId a) a
| seq_id_r a : seq (FComp a FId) a
| seq_assoc a b c : seq (FComp (FComp a b) c) (FComp a (FComp b c))
| seq_pop h s t : seq (FComp (FPair h s t) (FWk h)) s
| seq_eta h : seq (FPair h (FWk h) (FVarT h None 0)) FId
| seq_dist r h s t : seq (FComp r (FPair h s t)) (FPair h (FComp r s) (FSubstT r t))
| seq_wk_comm g h : lt_known F g h = true -> seq (FComp (FWk h) (FWk g)) (FComp (FWk g) (FWk h)).

Scheme teq_mind := Induction for teq Sort Prop
with seq_mind := Induction for seq Sort Prop.
Combined Scheme teq_seq_mut from teq_mind, seq_mind.

(** ** The conversion

    A substitution [a] pushed into a first-level term: a look-up of a
    name through [a], [a] composed with a payload. *)
Fixpoint push (a : aexp) (t : texp) : texp :=
  match t with
  | TVarE h o i => TLookE h o i a
  | TBindE u p => TBindE u (ACompose a p)
  | TShiftE h t' => push (ACompose a (AOuter h AId)) t'
  | TLookE h o i b => TLookE h o i (ACompose a b)
  end.

Fixpoint conv_a (a : fadj) : aexp :=
  match a with
  | FId => AId
  | FAtomA n => AAtom n
  | FComp a b => ACompose (conv_a a) (conv_a b)
  | FWk h => AOuter h AId
  | FPair h s t => AInner h (conv_t t) (conv_a s)
  end
with conv_t (t : fterm) : texp :=
  match t with
  | FVarT h o i => TVarE h o i
  | FAtomT u => TBindE u AId
  | FSubstT a t => push (conv_a a) (conv_t t)
  end.

(** ** Every comprehension model satisfies the equations *)

Section Model.

Variable M : cmodel.
Hypothesis HM : ccons F M.

Lemma push_meaning t : forall a (x : cU M), ct (push a t) x = ct t (ca a x).
Proof. induction t as [h o i|u p|h t IH|h o i b]; intros a x; cbn [push ct ca]; try reflexivity; rewrite IH; reflexivity. Qed.

Lemma cname_pop' h o i (x : cU M) : cname h o i (cpop h x) = cname h o (S i) x.
Proof.
  unfold cname; cbn [iter]; f_equal.
  induction i as [|i IH]; cbn [iter]; [reflexivity|rewrite IH; reflexivity].
Qed.

Lemma cname_pop_other g h o i (x : cU M) : known_distinct F g h -> cname h o i (cpop g x) = cname h o i x.
Proof.
  intros D; unfold cname.
  assert (E : iter i (cpop h) (cpop g x) = cpop g (iter i (cpop h) x)).
  { induction i as [|i IH]; cbn [iter]; [reflexivity|rewrite IH].
    symmetry; apply (proj1 (kd_pops F M HM g h D _)). }
  rewrite E; apply (kd_cvar_pop F M HM h g o (known_distinct_sym F _ _ D)).
Qed.

Theorem free_model_sound :
  (forall t u, teq t u -> forall x : cU M, ct (conv_t t) x = ct (conv_t u) x) /\
  (forall a b, seq a b -> forall x : cU M, ca (conv_a a) x = ca (conv_a b) x).
Proof.
  apply teq_seq_mut; intros; cbn [conv_t conv_a ca ct]; rewrite ?push_meaning; cbn [ca ct];
    try reflexivity; try congruence.
  - unfold cname; cbn [iter]; apply chd_push.
  - apply cname_pop'.
  - apply cname_pop_other; destruct o0 as [L|L]; [left|right]; exact L.
  - apply cpop_push.
  - unfold cname; cbn [iter]; apply cpush_pop.
  - apply (proj1 (HM g h e x)).
Qed.

End Model.

(** ** In the term model: the normal form *)

Hypothesis Hirr : forall a, lt_known F a a = false.
Hypothesis Htrans : forall a b c, lt_known F a b = true -> lt_known F b c = true -> lt_known F a c = true.

Let x0 : TU F := exist (fun w => nfb F w = true) [] eq_refl.

(** Equal in the free algebra, the same normal form. *)
Theorem free_complete_a a b : seq a b -> norm F (conv_a a) [] = norm F (conv_a b) [].
Proof.
  intros H; pose proof (f_equal (@proj1_sig _ _) (proj2 (free_model_sound (tmodel F Hirr Htrans) (tm_ccons F Hirr Htrans)) a b H x0)) as E.
  rewrite !(proj1 (tm_norm_all F Hirr Htrans)) in E; exact E.
Qed.

Theorem free_complete_t t u : teq t u -> tval F (conv_t t) [] = tval F (conv_t u) [].
Proof.
  intros H; pose proof (proj1 (free_model_sound (tmodel F Hirr Htrans) (tm_ccons F Hirr Htrans)) t u H x0) as E.
  rewrite !(proj2 (tm_norm_all F Hirr Htrans)) in E; exact E.
Qed.

(** In particular, [u [a] = u [b]] for an atom [u] holds in the free
    algebra only when [a] and [b] have the same normal word: [names]
    tells the two apart unless they are equal in every syntax. *)
Corollary free_atom_payload a b u :
  teq (FSubstT a (FAtomT u)) (FSubstT b (FAtomT u)) -> norm F (conv_a a) [] = norm F (conv_a b) [].
Proof. intros H; pose proof (free_complete_t _ _ H) as E; cbn in E; injection E as E; exact E. Qed.

End Free.
