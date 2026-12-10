(** * Deciding labels by the goal's facts

    Shared by the normalisers that are not the adjustments' ([UsageNorm],
    [CtxNorm]): two label expressions are decided equal or distinct by the
    order [order_of l] builds from the facts [l] of the context
    ([Normalise]), as for adjustments.  [ldec F a b] is [Some true] only
    when [a] and [b] are the same expression, [Some false] when they are
    known distinct, and [None] otherwise. *)
From Stdlib Require Import List String Bool NArith Arith Lia.
From ShiftedNames.Core Require Import Label Normalise.
Import ListNotations.

(** ** A syntactic total order on label expressions

    Used to sort what commutes (entries of contexts, atoms of vectors). *)

Definition lexp_cmp (a b : lexp) : comparison :=
  match a, b with
  | LNone, LNone => Eq
  | LNone, _ => Lt
  | _, LNone => Gt
  | LCon s, LCon t => lab_cmp s t
  | LCon _, LAtom _ => Lt
  | LAtom _, LCon _ => Gt
  | LAtom n, LAtom m => N.compare n m
  end.

Lemma lab_cmp_eq s t : lab_cmp s t = Eq -> s = t.
Proof.
  rewrite lab_cmp_spec; destruct (is_less_than_label s t) eqn:E1; [discriminate|].
  destruct (is_less_than_label t s) eqn:E2; [discriminate|]; intros _; apply is_less_than_label_total; assumption.
Qed.

Lemma lab_cmp_sym s t : lab_cmp t s = CompOpp (lab_cmp s t).
Proof.
  rewrite !lab_cmp_spec; destruct (is_less_than_label s t) eqn:E1.
  - rewrite (is_less_than_label_asymmetric _ _ E1); reflexivity.
  - destruct (is_less_than_label t s); reflexivity.
Qed.

Lemma lab_cmp_lt s t : lab_cmp s t = Lt -> is_less_than_label s t = true.
Proof.
  rewrite lab_cmp_spec; destruct (is_less_than_label s t); [reflexivity|].
  destruct (is_less_than_label t s); discriminate.
Qed.

Lemma lab_cmp_lt' s t : is_less_than_label s t = true -> lab_cmp s t = Lt.
Proof. rewrite lab_cmp_spec; intros ->; reflexivity. Qed.

Lemma lexp_cmp_eq a b : lexp_cmp a b = Eq -> a = b.
Proof.
  destruct a as [|s|n], b as [|t|m]; cbn; try discriminate; try reflexivity.
  - intros H; rewrite (lab_cmp_eq _ _ H); reflexivity.
  - intros H; rewrite (N.compare_eq _ _ H); reflexivity.
Qed.

Lemma lexp_cmp_refl a : lexp_cmp a a = Eq.
Proof.
  destruct a as [|s|n]; cbn; [reflexivity| |apply N.compare_refl].
  rewrite lab_cmp_spec; destruct (is_less_than_label s s) eqn:E; [exfalso; exact (label_lt_irrefl s E)|reflexivity].
Qed.

Lemma lexp_cmp_sym a b : lexp_cmp b a = CompOpp (lexp_cmp a b).
Proof.
  destruct a as [|s|n], b as [|t|m]; cbn; try reflexivity; [apply lab_cmp_sym|apply N.compare_antisym].
Qed.

Lemma lexp_cmp_trans a b c : lexp_cmp a b = Lt -> lexp_cmp b c = Lt -> lexp_cmp a c = Lt.
Proof.
  destruct a as [|s|n], b as [|t|m], c as [|u|k]; cbn; try discriminate; try reflexivity.
  - intros H1 H2; apply lab_cmp_lt', (is_less_than_label_transitive _ t); apply lab_cmp_lt; assumption.
  - rewrite !N.compare_lt_iff; lia.
Qed.

Section Dec.

Variable F : order.

Definition ldec (a b : lexp) : option bool :=
  match a, b with
  | LNone, _ | _, LNone => None
  | _, _ => match lcmp F a b with Some Eq => Some true | Some _ => Some false | None => None end
  end.

Definition is_some {A} (o : option A) : bool := match o with Some _ => true | None => false end.

(** Every pair of [l] decided. *)
Definition decided (l : list lexp) : bool := forallb (fun a => forallb (fun b => is_some (ldec a b)) l) l.

End Dec.

Section Lab.

Variable le : list label.

(** A label expression's label ([LNone] read as the empty string). *)
Definition lab (x : lexp) : label := match lden le x with Some s => s | None => EmptyString end.

Variable F : order.
Hypothesis HF : facts_ok le F.

Lemma ldec_spec a b c : ldec F a b = Some c -> String.eqb (lab a) (lab b) = c.
Proof.
  intros H.
  assert (Hn : a <> LNone /\ b <> LNone /\ exists d, lcmp F a b = Some d /\ c = match d with Eq => true | _ => false end).
  { unfold ldec in H; destruct a, b; try discriminate; destruct (lcmp F _ _) as [d|]; try discriminate;
      (split; [discriminate|split; [discriminate|exists d; split; [reflexivity|destruct d; injection H as <-; reflexivity]]]). }
  destruct Hn as [Ha [Hb [d [E ->]]]].
  destruct d.
  - apply (lcmp_sound le F HF) in E; cbn in E; subst; apply String.eqb_refl.
  - apply (lcmp_neq le F HF) in E; [|discriminate]; apply String.eqb_neq; unfold lab; intros Hl; apply E.
    destruct a; [contradiction| |]; destruct b; try contradiction; cbn [lden] in *; congruence.
  - apply (lcmp_neq le F HF) in E; [|discriminate]; apply String.eqb_neq; unfold lab; intros Hl; apply E.
    destruct a; [contradiction| |]; destruct b; try contradiction; cbn [lden] in *; congruence.
Qed.

(** Two labels decided equal are the same expression. *)
Lemma ldec_true a b : ldec F a b = Some true -> a = b.
Proof.
  unfold ldec; intros H.
  destruct a as [|s|n], b as [|t|m]; try discriminate; destruct (lcmp F _ _) as [[]|] eqn:E; try discriminate;
    apply (lcmp_sound le F HF) in E; exact E.
Qed.

Lemma ldec_neq a b : ldec F a b = Some false -> lab a <> lab b.
Proof. intros H; apply ldec_spec in H; apply String.eqb_neq, H. Qed.

Lemma ldec_eq a b : ldec F a b = Some true -> lab a = lab b.
Proof. intros H; apply ldec_spec in H; apply String.eqb_eq, H. Qed.

(** Within a decided list, labels are equal exactly when their
    expressions are. *)
Lemma lab_eqb_decided L a b : decided F L = true -> In a L -> In b L -> String.eqb (lab a) (lab b) = lexp_eqb a b.
Proof.
  intros Hd Ha Hb; unfold decided in Hd; rewrite forallb_forall in Hd.
  specialize (Hd a Ha); rewrite forallb_forall in Hd; specialize (Hd b Hb).
  destruct (ldec F a b) as [c|] eqn:E; [|discriminate]; rewrite (ldec_spec _ _ _ E).
  destruct c; [apply ldec_true in E; subst; symmetry; apply lexp_eqb_eq; reflexivity|].
  destruct (lexp_eqb a b) eqn:E2; [|reflexivity]; apply lexp_eqb_eq in E2; subst.
  apply ldec_spec in E; rewrite String.eqb_refl in E; discriminate.
Qed.

End Lab.

Lemma string_length_app s t : String.length (s ++ t) = String.length s + String.length t.
Proof. induction s as [|a s IH]; cbn; [reflexivity|rewrite IH; reflexivity]. Qed.

(** A label not in [l]: the models the completeness proofs build need one. *)
Lemma fresh_label (l : list label) : exists z, ~ In z l.
Proof.
  assert (Hpos : forall k, 0 < String.length (fold_right String.append "x"%string k)).
  { induction k as [|t k IH]; cbn [fold_right]; [cbn; lia|rewrite string_length_app; lia]. }
  assert (H : forall s, In s l -> String.length s < String.length (fold_right String.append "x"%string l)).
  { induction l as [|t l IH]; cbn [In fold_right]; [intros _ []|intros s [<-|Hs]; rewrite string_length_app].
    - specialize (Hpos l); lia.
    - specialize (IH s Hs); lia. }
  exists (fold_right String.append "x"%string l); intros Hin; specialize (H _ Hin); lia.
Qed.
