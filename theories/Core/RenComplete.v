(** * The normaliser is complete for renamings

    [CComplete] proves the normaliser complete for comprehension models,
    where an adjustment atom may stand for any endomorphism.  For
    renamings ([Renaming.v]) the atoms stand only for renamings, so that
    theorem says nothing about them.  Here: two renaming expressions on
    concrete labels that are equal however their atoms are read as
    renamings have the same normal form ([ren_complete]).

    The fragment ([afrag]): concrete labels (the bound label and named
    labels, no label atoms), no index atoms, no term atoms, and entries
    whose value is a variable, possibly shifted ([TVarE], [TShiftE]; not
    a look-up through an adjustment, [TLookE]).  The atoms stand for raw
    adjustments of a family with no terms ([T -> False]), that is raw
    renamings, unscoped.

    The proof is a separation lemma.  Given two distinct normal words,
    it builds renamings for the atoms under which the two words differ
    at some variable ([probe_eq], contrapositively).  The renamings send
    what an atom reads to labels fresh for the words, keeping track of
    the atoms passed; a fresh variable sent back to a variable of the
    words probes the steps after an atom:
    - a fresh variable tagged [Done d] passes every step of the words,
      and each atom [n] it meets puts [n] in front of [d];
    - a fresh variable tagged [Pend (n :: p)] is sent by the atom [n] to
      [Pend p], or, when [p] is empty, to the variable of the words it
      carries; it probes the steps after the atoms [n :: p];
    - a variable of the words, at an atom [n], becomes a fresh variable
      tagged [Done [n]].
    A fresh variable is one fresh label [zs] with the tag, the label and
    the index coded in its index (Cantor pairing).  Raw adjustments are
    finite, so the renamings act only below bounds computed from the two
    words ([Inst]).

    The fresh variable tagged [Done []] gives the words' atoms.  The
    variable tagged [Pend] with the first [j] atoms reads what the words
    do after their [j]-th atom.  Normal words on concrete labels look up
    a variable either to a variable or to a variable read through a
    suffix of the word starting at an atom ([good]); the latter comes
    out tagged with the atoms of that suffix.  So, from the last atom
    backwards, each stretch between atoms has the same look-ups in both
    words, and a stretch with no atom is determined by its look-ups
    ([seg_ext]).

    [ren_complete_decision] restates it for the decision [names] uses
    ([HConcrete.hn_eq_t]), and [ren_complete_noterm] for the family of
    [Renaming.v].  Atoms read as scoped renamings only (a weaker
    hypothesis: the renamings built here move bound variables beyond an
    atom's scope) are in [RenScoped.v].  Not covered: label atoms, index
    atoms, term atoms, and [TLookE] entries. *)

From Stdlib Require Import List Bool Arith Lia String Cantor.
From ShiftedNames.Core Require Import Label Var Adjustment Laws Normalise CNorm Comp CSound CComplete HConcrete HRefine KnownOrder.
From ShiftedNames.Core Require Renaming.
Import ListNotations.

(** ** Concrete labels *)

Definition conc (h : lexp) : bool := match h with LAtom _ => false | _ => true end.

Definition cden (h : lexp) : option label := match h with LCon s => Some s | _ => None end.

Lemma lden_conc lenv h : conc h = true -> lden lenv h = cden h.
Proof. destruct h; cbn; congruence. Qed.

Lemma cden_inj g h : conc g = true -> conc h = true -> cden g = cden h -> g = h.
Proof. destruct g, h; cbn; congruence. Qed.

Section Order.

Variable F : order.

Lemma before_conc a b : conc a = true -> conc b = true -> before F a b = olabel_ltb (cden a) (cden b).
Proof.
  destruct a as [|s|], b as [|t|]; try discriminate; intros _ _; unfold before; try reflexivity.
  cbn [lcmp cden olabel_ltb]; rewrite lab_cmp_spec.
  destruct (is_less_than_label s t); [reflexivity|].
  destruct (is_less_than_label t s); reflexivity.
Qed.

Lemma before_irr a : conc a = true -> before F a a = false.
Proof.
  intros Ha; rewrite before_conc by exact Ha; destruct (olabel_ltb _ _) eqn:E; [|reflexivity].
  exfalso; exact (olabel_lt_irrefl _ E).
Qed.

Lemma before_tr a b c : conc a = true -> conc b = true -> conc c = true ->
  before F a b = true -> before F b c = true -> before F a c = true.
Proof. intros Ha Hb Hc; rewrite !before_conc by assumption; apply olabel_lt_trans. Qed.

Lemma before_tot a b : conc a = true -> conc b = true -> a <> b -> before F a b = true \/ before F b a = true.
Proof.
  intros Ha Hb N; rewrite !before_conc by assumption.
  destruct (olabel_trichotomy (cden a) (cden b)) as [L|[E|L]]; auto.
  exfalso; apply N, cden_inj; assumption.
Qed.

Lemma kd_conc a b : conc a = true -> conc b = true -> kd F a b = negb (lexp_eqb a b).
Proof.
  destruct a as [|s|], b as [|t|]; try discriminate; intros _ _; unfold kd; try reflexivity.
  cbn [lcmp lexp_eqb]; rewrite lab_cmp_spec; destruct (String.eqb_spec s t) as [->|Ne].
  - destruct (is_less_than_label t t) eqn:E; [exfalso; exact (label_lt_irrefl t E)|reflexivity].
  - destruct (is_less_than_label s t) eqn:E1; [reflexivity|].
    destruct (is_less_than_label t s) eqn:E2; [reflexivity|exfalso; exact (Ne (is_less_than_label_total _ _ E1 E2))].
Qed.

(** ** Look-ups on concrete labels

    A look-up of a concrete label passes every step on another concrete
    label, so it never keeps a step: it gives a value of an entry, the
    variable at the end, or the variable read through the rest of the
    word from an atom. *)

Lemma look_nil h i : lookup F h None i [] = VVar h None i.
Proof. reflexivity. Qed.

Lemma look_SA h i n w : lookup F h None i (SA n :: w) = VLook h None i (SA n :: w).
Proof. reflexivity. Qed.

Lemma look_SW h g i w : conc h = true -> conc g = true ->
  lookup F h None i (SW g :: w) = if lexp_eqb g h then lookup F h None (S i) w else lookup F h None i w.
Proof.
  intros Hh Hg; unfold lookup; cbn [follow]; unfold passes; rewrite kd_conc by assumption; cbn [forallb].
  rewrite (lexp_eqb_sym h g); destruct (lexp_eqb g h); reflexivity.
Qed.

Lemma look_SE h g v i w : conc h = true -> conc g = true ->
  lookup F h None i (SE g v :: w) =
  if lexp_eqb g h then match i with 0 => v | S i' => lookup F h None i' w end else lookup F h None i w.
Proof.
  intros Hh Hg; unfold lookup; cbn [follow]; unfold passes; rewrite kd_conc by assumption; cbn [forallb].
  rewrite (lexp_eqb_sym h g); destruct (lexp_eqb g h); cbn; [destruct i|]; reflexivity.
Qed.

End Order.

(** ** Normal words of renaming expressions

    [good w]: the labels of [w] are concrete, there are no term values
    and no index atoms, and the value of an entry is a variable or a
    variable read through a suffix of the rest of the word that starts
    at an atom ([asuf]). *)

Definition isatom (s : cstep) : bool := match s with SA _ => true | _ => false end.

Definition afree (q : cword) : Prop := Forall (fun s => isatom s = false) q.

Definition asuf (P w : cword) : Prop := (exists n P', P = SA n :: P') /\ exists q, w = q ++ P.

Definition vgood (v : cval) (w : cword) : Prop :=
  match v with
  | VVar h o _ => conc h = true /\ o = None
  | VLook h o _ P => conc h = true /\ o = None /\ asuf P w
  | VTerm _ _ => False
  end.

Fixpoint good (w : cword) : Prop :=
  match w with
  | [] => True
  | SA _ :: w' => good w'
  | SW h :: w' => conc h = true /\ good w'
  | SE h v :: w' => conc h = true /\ vgood v w' /\ good w'
  end.

Lemma asuf_cons P s w : asuf P w -> asuf P (s :: w).
Proof. intros [A [q E]]; split; [exact A|exists (s :: q); rewrite E; reflexivity]. Qed.

Lemma asuf_app P q w : asuf P w -> asuf P (q ++ w).
Proof. intros [A [q' E]]; split; [exact A|exists (q ++ q'); rewrite E, app_assoc; reflexivity]. Qed.

Lemma asuf_cons_na P s w : isatom s = false -> asuf P (s :: w) <-> asuf P w.
Proof.
  intros Ns; split; [|apply asuf_cons].
  intros [[n [P' ->]] [[|s' q] E]]; cbn in E.
  - injection E as -> _; discriminate.
  - injection E as _ E; split; [eauto|exists q; exact E].
Qed.

Lemma asuf_app_af P q w : afree q -> asuf P (q ++ w) <-> asuf P w.
Proof.
  intros Hq; induction Hq as [|s q Ns Hq IH]; [reflexivity|].
  cbn [app]; rewrite asuf_cons_na by exact Ns; exact IH.
Qed.

Lemma vgood_app_af v q w : afree q -> vgood v (q ++ w) <-> vgood v w.
Proof.
  intros Hq; destruct v as [h o i|u p|h o i P]; cbn; try tauto.
  rewrite asuf_app_af by exact Hq; tauto.
Qed.

Lemma vgood_app v q w : vgood v w -> vgood v (q ++ w).
Proof. destruct v as [h o i|u p|h o i P]; cbn; try tauto; intros [A [B C]]; split; [|split]; auto; apply asuf_app, C. Qed.

Lemma vgood_cons v s w : vgood v w -> vgood v (s :: w).
Proof. apply (vgood_app v [s]). Qed.

Lemma good_app_r q w : good (q ++ w) -> good w.
Proof.
  induction q as [|s q IH]; [auto|]; destruct s as [h v|h|n]; cbn [app good]; intros H; apply IH; tauto.
Qed.

(** Changing what follows steps with no atom, keeping the suffixes from
    atoms. *)
Lemma good_replace q r r' : afree q -> (forall P, asuf P r <-> asuf P r') -> good r' ->
  good (q ++ r) -> good (q ++ r').
Proof.
  intros Hq Hr Hr'; induction Hq as [|s q Ns Hq IH]; [auto|].
  destruct s as [h v|h|n]; cbn [app good]; [|tauto|discriminate].
  intros [Hh [Hv Hg]]; split; [exact Hh|split; [|exact (IH Hg)]].
  apply vgood_app_af; [exact Hq|]; apply vgood_app_af in Hv; [|exact Hq].
  destruct v as [g o i|u p|g o i P]; cbn in Hv |- *; try tauto.
  rewrite <- Hr; exact Hv.
Qed.

Section Good.

Variable F : order.

Lemma sbefore_afree h p : Forall (sbefore F h) p -> afree p.
Proof.
  intros H; eapply Forall_impl; [|exact H]; intros s [l [E _]]; destruct s; cbn in E |- *; congruence.
Qed.

Lemma lookup_good h i K : conc h = true -> good K -> vgood (lookup F h None i K) K.
Proof.
  intros Hh; revert i; induction K as [|s K IH]; intros i HK.
  - cbn; auto.
  - destruct s as [g v|g|n]; cbn [good] in HK.
    + destruct HK as [Hg [Hv HK]]; rewrite look_SE by assumption.
      destruct (lexp_eqb g h); [destruct i as [|i]|]; apply vgood_cons; [exact Hv|apply IH, HK|apply IH, HK].
    + destruct HK as [Hg HK]; rewrite look_SW by assumption.
      destruct (lexp_eqb g h); apply vgood_cons, IH, HK.
    + rewrite look_SA; cbn; split; [exact Hh|split; [reflexivity|]].
      split; [eauto|exists []; reflexivity].
Qed.

Lemma pushW_good h K : conc h = true -> good K ->
  good (pushW F h K) /\ forall P, asuf P (pushW F h K) <-> asuf P K.
Proof.
  intros Hh HK; unfold pushW; destruct (stop F h K) as [p r] eqn:E.
  destruct (stop_spec F h K p r E) as [-> Hp]; apply sbefore_afree in Hp.
  assert (G : forall r', (forall P, asuf P r <-> asuf P r') -> good r' -> good (p ++ r') /\ forall P, asuf P (p ++ r') <-> asuf P (p ++ r)).
  { intros r' Hr Hr'; split; [exact (good_replace p r r' Hp Hr Hr' HK)|].
    intros P; rewrite !asuf_app_af by exact Hp; symmetry; apply Hr. }
  pose proof (good_app_r p r HK) as Hr.
  assert (W : (forall P, asuf P r <-> asuf P (SW h :: r)) /\ good (SW h :: r))
    by (split; [intros P; symmetry; apply asuf_cons_na; reflexivity|cbn [good]; auto]).
  destruct r as [|[g v|g|n] r']; try exact (G _ (proj1 W) (proj2 W)).
  destruct (lexp_eqb g h); [|exact (G _ (proj1 W) (proj2 W))].
  apply G; [intros P; apply asuf_cons_na; reflexivity|cbn [good] in Hr; tauto].
Qed.

Lemma pushE_good h v K : conc h = true -> good K -> vgood v K ->
  good (pushE F h v K) /\ forall P, asuf P (pushE F h v K) <-> asuf P K.
Proof.
  intros Hh HK Hv; unfold pushE; destruct (stop F h K) as [p r] eqn:E.
  destruct (stop_spec F h K p r E) as [-> Hp]; apply sbefore_afree in Hp.
  assert (G : forall r', (forall P, asuf P r <-> asuf P r') -> good r' -> good (p ++ r') /\ forall P, asuf P (p ++ r') <-> asuf P (p ++ r)).
  { intros r' Hr Hr'; split; [exact (good_replace p r r' Hp Hr Hr' HK)|].
    intros P; rewrite !asuf_app_af by exact Hp; symmetry; apply Hr. }
  pose proof (good_app_r p r HK) as Hr.
  apply vgood_app_af in Hv; [|exact Hp].
  assert (W : (forall P, asuf P r <-> asuf P (SE h v :: r)) /\ good (SE h v :: r))
    by (split; [intros P; symmetry; apply asuf_cons_na; reflexivity|cbn [good]; auto]).
  destruct r as [|[g v'|g|n] r']; try exact (G _ (proj1 W) (proj2 W)).
  destruct (lexp_eqb g h && val_eqb v (lookup F h None 0 r')); [|exact (G _ (proj1 W) (proj2 W))].
  apply G; [intros P; apply asuf_cons_na; reflexivity|cbn [good] in Hr; tauto].
Qed.

(** *** The fragment *)

Fixpoint tfrag (t : texp) : bool :=
  match t with
  | TVarE h None _ => conc h
  | TShiftE h t => conc h && tfrag t
  | _ => false
  end.

Fixpoint afrag (a : aexp) : bool :=
  match a with
  | AId | AAtom _ => true
  | ACompose a b => afrag a && afrag b
  | AOuter h a | ALift h a => conc h && afrag a
  | AInner h t a => conc h && tfrag t && afrag a
  end.

Lemma norm_good_all :
  (forall a, afrag a = true -> forall K, good K -> good (norm F a K) /\ forall P, asuf P K -> asuf P (norm F a K))
  /\ (forall t, tfrag t = true -> forall K, good K -> vgood (tval F t K) K).
Proof.
  apply exp_mind; cbn [afrag tfrag norm tval]; intros; rewrite ?andb_true_iff in *.
  - auto.
  - cbn [good]; split; [exact H0|intros P HP; apply asuf_cons, HP].
  - destruct H1 as [Ha Hb]; destruct (H Ha K H2) as [G1 S1]; destruct (H0 Hb _ G1) as [G2 S2]; auto.
  - destruct H0 as [Hh Ha]; destruct (pushW_good h K Hh H1) as [G1 S1].
    destruct (H Ha _ G1) as [G2 S2]; split; [exact G2|intros P HP; apply S2, S1, HP].
  - destruct H1 as [[Hh Ht] Ha]; destruct (H0 Ha K H2) as [G1 S1].
    assert (Hv : vgood (tval F t K) (norm F a K)).
    { pose proof (H Ht K H2) as V; destruct (tval F t K) as [g o i|u p|g o i P]; cbn in V |- *; try tauto.
      destruct V as [A [B C]]; auto. }
    destruct (pushE_good h _ _ Hh G1 Hv) as [G2 S2]; split; [exact G2|intros P HP; apply S2, S1, HP].
  - destruct H0 as [Hh Ha]; destruct (pushW_good h K Hh H1) as [G1 S1].
    destruct (H Ha _ G1) as [G2 S2].
    assert (Hv : vgood (lookup F h None 0 K) (norm F a (pushW F h K))).
    { pose proof (lookup_good h 0 K Hh H1) as V; destruct (lookup F h None 0 K) as [g o i|u p|g o i P]; cbn in V |- *; try tauto.
      destruct V as [A [B C]]; split; [exact A|split; [exact B|apply S2, S1, C]]. }
    destruct (pushE_good h _ _ Hh G2 Hv) as [G3 S3]; split; [exact G3|intros P HP; apply S3, S2, S1, HP].
  - destruct o; [discriminate|]; apply lookup_good; assumption.
  - discriminate.
  - destruct H0 as [Hh Ht]; destruct (pushW_good h K Hh H1) as [G1 S1].
    pose proof (H Ht _ G1) as V; destruct (tval F t (pushW F h K)) as [g o i|u p|g o i P]; cbn in V |- *; try tauto.
    destruct V as [A [B C]]; split; [exact A|split; [exact B|apply S1, C]].
  - discriminate.
Qed.

Lemma norm_good a : afrag a = true -> good (norm F a []).
Proof. intros H; apply (proj1 norm_good_all a H []); exact I. Qed.

End Good.

(** ** Words read as renamings

    In the model of the library's adjustments ([HConcrete.kmodel]), over
    a family with no terms, a word read at the identity is a renaming:
    [Fw w v] is where it sends the variable [v], and [Vv x] the variable
    the value [x] stands for. *)

Section Sem.

Context {T : Type} (Tempty : T -> False).
Variables (lenv : list label) (aenv : list (radj T)).

Local Abbreviation KM := (kmodel lenv [] aenv []).

Definition rr (r : rresult T) : rvar := match r with inl u => u | inr (t, _) => match Tempty t with end end.

Definition tg (t : rtarget T) : rvar := match t with RRename u => u | RBind t _ => match Tempty t with end end.

Definition Fw (w : cword) (v : rvar) : rvar := rr (rapply (@wden KM w ridentity) v).

Definition Vv (x : cval) : rvar := tg (@vden KM x ridentity).

Lemma rr_inl (r : rresult T) : r = inl (rr r).
Proof. destruct r as [u|[t ρ]]; [reflexivity|destruct (Tempty t)]. Qed.

Lemma Fw_nil v : Fw [] v = v.
Proof. unfold Fw; cbn [wden]; rewrite rapply_identity; reflexivity. Qed.

Lemma Fw_SW h w v : Fw (SW h :: w) v = Fw w (shift_rvar (mk_rvar (lden lenv h) 0) v).
Proof. unfold Fw; cbn [wden sden cpop KM kmodel]; unfold kpop; rewrite rapply_compose, Laws.rapply_shift; reflexivity. Qed.

Lemma Fw_SE h x w v : Fw (SE h x :: w) v =
  if rvar_eqb v (mk_rvar (lden lenv h) 0) then Vv x else Fw w (unshift_rvar (mk_rvar (lden lenv h) 0) v).
Proof.
  unfold Fw, Vv; cbn [wden sden cpush KM kmodel]; unfold kpush; rewrite rapply_push_inner.
  destruct (rvar_eqb _ _); [|reflexivity].
  destruct (@vden KM x ridentity) as [u|t ρ]; [reflexivity|destruct (Tempty t)].
Qed.

Lemma Fw_SA n w v : Fw (SA n :: w) v = Fw w (rr (rapply (aden aenv n) v)).
Proof.
  unfold Fw; cbn [wden sden catom KM kmodel]; rewrite rapply_compose.
  rewrite (rr_inl (rapply (aden aenv n) v)) at 1; reflexivity.
Qed.

Lemma Vv_var h i : Vv (VVar h None i) = mk_rvar (lden lenv h) i.
Proof.
  unfold Vv; rewrite vden_var, kname; cbn [Normalise.iden]; unfold rapply_target; rewrite rapply_identity; reflexivity.
Qed.

Lemma Vv_look h i P : Vv (VLook h None i P) = Fw P (mk_rvar (lden lenv h) i).
Proof.
  unfold Vv, Fw; rewrite vden_look, kname; cbn [Normalise.iden]; unfold rapply_target.
  destruct (rapply _ _) as [u|[t ρ]]; [reflexivity|destruct (Tempty t)].
Qed.

Lemma label_eqb_c g h : conc g = true -> conc h = true -> label_eqb (cden g) (cden h) = lexp_eqb g h.
Proof.
  intros Hg Hh; destruct (lexp_eqb g h) eqn:E.
  - apply lexp_eqb_eq in E; subst; apply label_eqb_refl.
  - apply label_eqb_neq; intros C; apply lexp_eqb_false in E; apply E, cden_inj; assumption.
Qed.

Lemma shift_c g h i : conc g = true -> conc h = true ->
  shift_rvar (mk_rvar (cden g) 0) (mk_rvar (cden h) i) = mk_rvar (cden h) (if lexp_eqb g h then S i else i).
Proof. intros Hg Hh; unfold shift_rvar; cbn [v_label v_index]; rewrite label_eqb_c by assumption; destruct (lexp_eqb g h); reflexivity. Qed.

Lemma eqb_c g h i : conc g = true -> conc h = true ->
  rvar_eqb (mk_rvar (cden h) i) (mk_rvar (cden g) 0) = lexp_eqb g h && Nat.eqb i 0.
Proof. intros Hg Hh; unfold rvar_eqb; cbn [v_label v_index]; rewrite label_eqb_c, lexp_eqb_sym by assumption; reflexivity. Qed.

Lemma unshift_c g h i : conc g = true -> conc h = true ->
  unshift_rvar (mk_rvar (cden g) 0) (mk_rvar (cden h) (S i)) = mk_rvar (cden h) (if lexp_eqb g h then i else S i).
Proof.
  intros Hg Hh; unfold unshift_rvar; cbn [v_label v_index]; rewrite label_eqb_c by assumption.
  destruct (lexp_eqb g h); cbn; [rewrite Nat.sub_0_r|]; reflexivity.
Qed.

Lemma unshift_c0 g h : conc g = true -> conc h = true -> lexp_eqb g h = false ->
  unshift_rvar (mk_rvar (cden g) 0) (mk_rvar (cden h) 0) = mk_rvar (cden h) 0.
Proof. intros Hg Hh E; unfold unshift_rvar; cbn [v_label v_index]; rewrite label_eqb_c, E by assumption; reflexivity. Qed.

(** A variable of a concrete label goes where its look-up says. *)
Lemma Fw_lookup F h i w : conc h = true -> good w -> Fw w (mk_rvar (cden h) i) = Vv (lookup F h None i w).
Proof.
  intros Hh; revert i; induction w as [|s w IH]; intros i Hw.
  - rewrite Fw_nil, look_nil, Vv_var, lden_conc by exact Hh; reflexivity.
  - destruct s as [g x|g|n]; cbn [good] in Hw.
    + destruct Hw as [Hg [_ Hw]]; rewrite Fw_SE, look_SE by assumption; rewrite !lden_conc by assumption.
      rewrite eqb_c by assumption; destruct (lexp_eqb g h) eqn:E; destruct i as [|i]; cbn [andb Nat.eqb]; try reflexivity.
      * rewrite unshift_c, E by assumption; apply IH, Hw.
      * rewrite unshift_c0 by assumption; apply IH, Hw.
      * rewrite unshift_c, E by assumption; apply IH, Hw.
    + destruct Hw as [Hg Hw]; rewrite Fw_SW, look_SW by assumption; rewrite lden_conc, shift_c by assumption.
      destruct (lexp_eqb g h); apply IH, Hw.
    + rewrite Fw_SA, look_SA, Vv_look, lden_conc by exact Hh; rewrite Fw_SA; reflexivity.
Qed.

End Sem.

(** ** A stretch with no atom is determined by its look-ups

    [s1 ++ T] and [s2 ++ T], normal, with [s1] and [s2] free of atoms
    and [T] empty or starting at an atom: if every variable of the labels
    [Gl] looks up the same in both (up to an index bound), then
    [s1 = s2] ([seg_ext]).  An entry on [h] is taken off by a weakening
    on [h] ([pushW]), which the look-up of [h₀] restores
    ([pushE_pushW]); with no entries left, the weakenings are counted by
    the look-ups, and a sorted list of weakenings is determined by the
    counts. *)

Fixpoint ent (s : cword) : nat :=
  match s with [] => 0 | SE _ _ :: s => S (ent s) | _ :: s => ent s end.

Fixpoint cnt (h : lexp) (s : cword) : nat :=
  match s with [] => 0 | SW g :: s => (if lexp_eqb g h then 1 else 0) + cnt h s | _ :: s => cnt h s end.

Fixpoint first_ent (s : cword) : option lexp :=
  match s with [] => None | SE h _ :: _ => Some h | _ :: s => first_ent s end.

Definition tailok (T : cword) : Prop := T = [] \/ exists n T', T = SA n :: T'.

Section Seg.

Variable F : order.
Hypothesis Hirr : forall a, lt_known F a a = false.
Hypothesis Htrans : forall a b c, lt_known F a b = true -> lt_known F b c = true -> lt_known F a c = true.
Variable Gl : list lexp.
Hypothesis GC : Forall (fun g => conc g = true) Gl.
Variable T : cword.
Hypothesis HT : tailok T.

Definition inG (s : cword) : Prop := Forall (fun t => exists g, slabel t = Some g /\ In g Gl) s.

Lemma inG_conc g : In g Gl -> conc g = true.
Proof. intros I; exact (proj1 (Forall_forall _ _) GC g I). Qed.

Lemma inG_app p q : inG (p ++ q) <-> inG p /\ inG q.
Proof. apply Forall_app. Qed.

Lemma nfb_tail t w : nfb F (t :: w) = true -> nfb F w = true.
Proof. cbn [nfb]; intros H; apply andb_true_iff in H; tauto. Qed.

Lemma nfb_sorted t t' r g g' : nfb F (t :: t' :: r) = true -> slabel t = Some g -> slabel t' = Some g' -> before F g' g = false.
Proof.
  cbn [nfb]; intros H Et Et'; apply andb_true_iff in H as [H _]; unfold okpair in H.
  apply andb_true_iff in H as [H _]; unfold sorted_pair in H; rewrite Et, Et' in H; apply negb_true_iff, H.
Qed.

(** After a step on [g], no step on a label sorting before [g]. *)
Lemma sort1 h q : forall t g, nfb F (t :: q ++ T) = true -> inG q -> slabel t = Some g -> conc g = true -> conc h = true ->
  before F h g = true -> Forall (fun s => slabel s <> Some h) q.
Proof.
  induction q as [|t' q IH]; intros t g Hn Hq Et Hg Hh B; constructor.
  - inversion Hq as [|? ? [g' [Et' Ig']] Hq']; subst.
    pose proof (nfb_sorted t t' (q ++ T) g g' Hn Et Et') as S.
    rewrite Et'; intros E; injection E as ->; rewrite B in S; discriminate.
  - inversion Hq as [|? ? [g' [Et' Ig']] Hq']; subst.
    pose proof (nfb_sorted t t' (q ++ T) g g' Hn Et Et') as S.
    pose proof (inG_conc g' Ig') as Hg'.
    apply (IH t' g'); try assumption; [exact (nfb_tail _ _ Hn)|].
    destruct (lexp_eqb g g') eqn:E; [apply lexp_eqb_eq in E; subst; exact B|apply lexp_eqb_false in E].
    destruct (before_tot F g g' Hg Hg' E) as [B'|B']; [exact (before_tr F h g g' Hh Hg Hg' B B')|].
    rewrite B' in S; discriminate.
Qed.

(** After a weakening on [h], no entry on [h]. *)
Lemma block h q : nfb F (SW h :: q ++ T) = true -> inG q -> conc h = true -> forall v, ~ In (SE h v) q.
Proof.
  induction q as [|t q IH]; intros Hn Hq Hh v I; [destruct I|].
  inversion Hq as [|? ? [g [Et Ig]] Hq']; subst.
  pose proof (inG_conc g Ig) as Hg.
  assert (Away : g <> h -> False).
  { intros N.
    pose proof (nfb_sorted (SW h) t (q ++ T) h g Hn eq_refl Et) as S.
    destruct (before_tot F g h Hg Hh N) as [B|B]; [rewrite B in S; discriminate|].
    pose proof (sort1 h q t g (nfb_tail _ _ Hn) Hq' Et Hg Hh B) as Q.
    destruct I as [Ei|I]; [subst t; cbn in Et; injection Et as ->; apply N; reflexivity|].
    apply (proj1 (Forall_forall _ _) Q _ I); reflexivity. }
  destruct t as [g' v'|g'|n]; cbn in Et; try discriminate; injection Et as ->.
  - destruct (lexp_eqb g h) eqn:E; [|apply Away; apply lexp_eqb_false, E].
    apply lexp_eqb_eq in E; subst.
    cbn [nfb okpair app] in Hn; rewrite lexp_eqb_refl in Hn; destruct (sorted_pair F _ _); discriminate.
  - destruct (lexp_eqb g h) eqn:E; [|apply Away; apply lexp_eqb_false, E].
    apply lexp_eqb_eq in E; subst.
    destruct I as [I|I]; [discriminate|exact (IH (nfb_tail _ _ Hn) Hq' Hh v I)].
Qed.

(** The first entry on [h] follows only steps sorting before [h]. *)
Lemma first_h h v s : nfb F (s ++ T) = true -> inG s -> conc h = true -> In (SE h v) s ->
  exists p v' r', s = p ++ SE h v' :: r' /\ Forall (sbefore F h) p.
Proof.
  induction s as [|t s IH]; intros Hn Hs Hh I; [destruct I|].
  inversion Hs as [|? ? [g [Et Ig]] Hs']; subst; pose proof (inG_conc g Ig) as Hg.
  assert (Here : t = SE h v \/ In (SE h v) s) by (destruct I; auto).
  destruct t as [g' v'|g'|n]; cbn in Et; try discriminate; injection Et as ->.
  - destruct (lexp_eqb g h) eqn:E.
    { apply lexp_eqb_eq in E; subst; exists [], v', s; split; [reflexivity|constructor]. }
    destruct Here as [Q|Q]; [injection Q as -> _; rewrite lexp_eqb_refl in E; discriminate|].
    destruct (before F g h) eqn:B.
    + destruct (IH (nfb_tail _ _ Hn) Hs' Hh Q) as [p [v'' [r' [-> Hp]]]].
      exists (SE g v' :: p), v'', r'; split; [reflexivity|constructor; [exists g; auto|exact Hp]].
    + apply lexp_eqb_false in E; destruct (before_tot F g h Hg Hh E) as [B'|B']; [rewrite B' in B; discriminate|].
      pose proof (sort1 h s (SE g v') g Hn Hs' eq_refl Hg Hh B') as S.
      exfalso; exact (proj1 (Forall_forall _ _) S _ Q eq_refl).
  - destruct Here as [Q|Q]; [discriminate|].
    destruct (before F g h) eqn:B.
    + destruct (IH (nfb_tail _ _ Hn) Hs' Hh Q) as [p [v'' [r' [-> Hp]]]].
      exists (SW g :: p), v'', r'; split; [reflexivity|constructor; [exists g; auto|exact Hp]].
    + destruct (lexp_eqb g h) eqn:E.
      * apply lexp_eqb_eq in E; subst; exfalso; exact (block h s Hn Hs' Hh v Q).
      * apply lexp_eqb_false in E; destruct (before_tot F g h Hg Hh E) as [B'|B']; [rewrite B' in B; discriminate|].
        pose proof (sort1 h s (SW g) g Hn Hs' eq_refl Hg Hh B') as S.
        exfalso; exact (proj1 (Forall_forall _ _) S _ Q eq_refl).
Qed.

Lemma stop_seg h s : inG s -> exists p r0, s = p ++ r0 /\ stop F h (s ++ T) = (p, r0 ++ T).
Proof.
  induction s as [|t s IH]; intros Hs.
  - exists [], []; split; [reflexivity|]; destruct HT as [->|[n [T' ->]]]; reflexivity.
  - inversion Hs as [|? ? [g [Et _]] Hs']; subst.
    destruct (IH Hs') as [p [r0 [Es E]]].
    destruct t as [g' v'|g'|n]; cbn in Et; try discriminate; injection Et as ->; cbn [app stop]; rewrite E.
    + destruct (before F g h); [exists (SE g v' :: p), r0; rewrite Es; split; reflexivity|].
      exists [], (SE g v' :: s); split; reflexivity.
    + destruct (before F g h); [exists (SW g :: p), r0; rewrite Es; split; reflexivity|].
      exists [], (SW g :: s); split; reflexivity.
Qed.

(** A weakening on [h] in front of [s ++ T]: a stretch with no more
    entries; one fewer when [s] has an entry on [h]. *)
Lemma pushW_seg h s : In h Gl -> inG s -> exists s', pushW F h (s ++ T) = s' ++ T /\ inG s' /\ ent s' <= ent s.
Proof.
  intros Ih Hs; destruct (stop_seg h s Hs) as [p [r0 [-> E]]]; apply inG_app in Hs as [Hp Hr].
  unfold pushW; rewrite E.
  assert (Ent : forall q r, ent (q ++ r) = ent q + ent r)
    by (intros q r; induction q as [|[] q IHq]; cbn [app ent]; rewrite ?IHq; reflexivity).
  assert (W : exists s', p ++ SW h :: r0 ++ T = s' ++ T /\ inG s' /\ ent s' <= ent (p ++ r0)).
  { exists (p ++ SW h :: r0); split; [rewrite <- app_assoc; reflexivity|split].
    - apply inG_app; split; [exact Hp|constructor; [exists h; auto|exact Hr]].
    - rewrite !Ent; cbn [ent]; lia. }
  destruct r0 as [|[g v|g|n] r1]; cbn [app].
  - destruct HT as [->|[n [T' ->]]]; exact W.
  - destruct (lexp_eqb g h); [|exact W].
    exists (p ++ r1); split; [rewrite <- app_assoc; reflexivity|split].
    + inversion Hr; apply inG_app; auto.
    + rewrite !Ent; cbn [ent]; lia.
  - exact W.
  - inversion Hr as [|? ? [g' [Eg _]]]; discriminate.
Qed.

Lemma pushW_strict h v s : nfb F (s ++ T) = true -> inG s -> conc h = true -> In (SE h v) s ->
  exists p v' r', s = p ++ SE h v' :: r' /\ pushW F h (s ++ T) = (p ++ r') ++ T.
Proof.
  intros Hn Hs Hh I; destruct (first_h h v s Hn Hs Hh I) as [p [v' [r' [-> Hp]]]].
  exists p, v', r'; split; [reflexivity|].
  rewrite <- app_assoc; cbn [app]; rewrite pushW_at by (exact Hp || (cbn; apply before_irr, Hh)).
  cbn [yW]; rewrite lexp_eqb_refl, app_assoc; reflexivity.
Qed.

Lemma first_ent_some s h : first_ent s = Some h -> exists v, In (SE h v) s.
Proof.
  induction s as [|[g v|g|n] s IH]; cbn; try discriminate; [intros E; injection E as ->; eauto| |];
    intros E; destruct (IH E) as [v' I]; eauto.
Qed.

Lemma first_ent_none s : first_ent s = None -> ent s = 0.
Proof. induction s as [|[g v|g|n] s IH]; cbn; auto; discriminate. Qed.

Lemma ent_pos h v s : In (SE h v) s -> 1 <= ent s.
Proof. induction s as [|[g v'|g|n] s IH]; cbn; intros I; try destruct I as [I|I]; try discriminate; try lia; auto. Qed.

(** *** Weakenings only *)

Lemma look_weak h i s : conc h = true -> inG s -> ent s = 0 -> lookup F h None i (s ++ T) = lookup F h None (i + cnt h s) T.
Proof.
  intros Hh; revert i; induction s as [|t s IH]; intros i Hs He; [cbn; rewrite Nat.add_0_r; reflexivity|].
  inversion Hs as [|? ? [g [Et Ig]] Hs']; subst.
  destruct t as [g' v'|g'|n]; cbn in Et, He; try discriminate; injection Et as ->.
  cbn [app cnt]; rewrite look_SW by (exact Hh || exact (inG_conc g Ig)).
  destruct (lexp_eqb g h); rewrite IH by assumption; f_equal; cbn; lia.
Qed.

Lemma look_weak0 h s : conc h = true -> inG s -> ent s = 0 -> lookup F h None 0 (s ++ T) = lookup F h None (cnt h s) T.
Proof. intros; rewrite look_weak by assumption; reflexivity. Qed.

Lemma look_inj h a b : lookup F h None a T = lookup F h None b T -> a = b.
Proof. destruct HT as [->|[n [T' ->]]]; cbn; intros E; injection E; auto. Qed.

Lemma cnt_none h q : Forall (fun s => slabel s <> Some h) q -> cnt h q = 0.
Proof.
  induction 1 as [|t q N _ IH]; [reflexivity|]; destruct t as [g v|g|n]; cbn [cnt]; [exact IH| |exact IH].
  destruct (lexp_eqb g h) eqn:E; [apply lexp_eqb_eq in E; subst; exfalso; apply N; reflexivity|exact IH].
Qed.

Lemma weak_eq s1 : forall s2, inG s1 -> inG s2 -> ent s1 = 0 -> ent s2 = 0 -> nfb F (s1 ++ T) = true -> nfb F (s2 ++ T) = true ->
  (forall h, In h Gl -> cnt h s1 = cnt h s2) -> s1 = s2.
Proof.
  induction s1 as [|t s1 IH]; intros s2 H1 H2 E1 E2 N1 N2 C.
  - destruct s2 as [|t s2]; [reflexivity|exfalso].
    inversion H2 as [|? ? [b [Eb Ib]] _]; subst.
    destruct t as [g v|g|n]; cbn in Eb, E2; try discriminate; injection Eb as ->.
    pose proof (C b Ib) as Cb; cbn [cnt] in Cb; rewrite lexp_eqb_refl in Cb; discriminate.
  - inversion H1 as [|? ? [a [Ea Ia]] H1']; subst.
    destruct t as [g v|g|n]; cbn in Ea, E1; try discriminate; injection Ea as ->.
    destruct s2 as [|t s2].
    { exfalso; pose proof (C a Ia) as Ca; cbn [cnt] in Ca; rewrite lexp_eqb_refl in Ca; discriminate. }
    inversion H2 as [|? ? [b [Eb Ib]] H2']; subst.
    destruct t as [g v|g|n]; cbn in Eb, E2; try discriminate; injection Eb as ->.
    pose proof (inG_conc a Ia) as Ha; pose proof (inG_conc b Ib) as Hb.
    destruct (lexp_eqb a b) eqn:E.
    + apply lexp_eqb_eq in E; subst; f_equal.
      apply IH; auto; [exact (nfb_tail _ _ N1)|exact (nfb_tail _ _ N2)|].
      intros h Ih; pose proof (C h Ih) as Ch; cbn [cnt] in Ch; lia.
    + exfalso; apply lexp_eqb_false in E; destruct (before_tot F a b Ha Hb E) as [B|B].
      * pose proof (cnt_none a s2 (sort1 a s2 (SW b) b N2 H2' eq_refl Hb Ha B)) as Z.
        pose proof (C a Ia) as Ca; cbn [cnt] in Ca; rewrite lexp_eqb_refl, Z in Ca.
        rewrite (proj2 (lexp_eqb_false b a)) in Ca by (intros ->; apply E; reflexivity); discriminate.
      * pose proof (cnt_none b s1 (sort1 b s1 (SW a) a N1 H1' eq_refl Ha Hb B)) as Z.
        pose proof (C b Ib) as Cb; cbn [cnt] in Cb; rewrite lexp_eqb_refl, Z in Cb.
        rewrite (proj2 (lexp_eqb_false a b)) in Cb by exact E; discriminate.
Qed.

(** *** The stretch from its look-ups *)

Definition agree (n : nat) (x1 x2 : cword) : Prop :=
  forall h, In h Gl -> forall i, i <= n -> lookup F h None i x1 = lookup F h None i x2.

Definition seg_hyp (n : nat) : Prop :=
  forall s1 s2, ent s1 + ent s2 <= n -> inG s1 -> inG s2 -> nfb F (s1 ++ T) = true -> nfb F (s2 ++ T) = true ->
    agree n (s1 ++ T) (s2 ++ T) -> s1 = s2.

Lemma seg_step n h s1 s2 : seg_hyp n -> ent s1 + ent s2 <= S n -> first_ent s1 = Some h -> inG s1 -> inG s2 ->
  nfb F (s1 ++ T) = true -> nfb F (s2 ++ T) = true -> agree (S n) (s1 ++ T) (s2 ++ T) -> s1 = s2.
Proof.
  intros IH Hn E H1 H2 N1 N2 A.
  destruct (first_ent_some s1 h E) as [v I].
  assert (Ih : In h Gl) by (apply (proj1 (Forall_forall _ _) H1) in I as [g [Et Ig]]; cbn in Et; injection Et as ->; exact Ig).
  pose proof (inG_conc h Ih) as Hh.
  destruct (pushW_strict h v s1 N1 H1 Hh I) as [p [v' [r' [Es1 P1]]]].
  destruct (pushW_seg h s2 Ih H2) as [s2' [P2 [H2' L2]]].
  assert (Hs1' : inG (p ++ r')) by (rewrite Es1 in H1; apply inG_app in H1 as [Hp Hr]; inversion Hr; apply inG_app; auto).
  assert (Ent : ent s1 = S (ent (p ++ r'))).
  { rewrite Es1; clear; induction p as [|[] p IHp]; cbn [app ent]; auto. }
  assert (Same : p ++ r' = s2').
  { apply IH; [lia|exact Hs1'|exact H2'| | |].
    - rewrite <- P1; apply pushW_nf; assumption.
    - rewrite <- P2; apply pushW_nf; assumption.
    - intros g Ig i Li; rewrite <- P1, <- P2; pose proof (inG_conc g Ig) as Hg.
      destruct (lexp_eqb g h) eqn:Eg.
      + apply lexp_eqb_eq in Eg; subst; rewrite !lookup_pushW_same; apply A; [exact Ig|lia].
      + assert (K : kd F g h = true) by (rewrite kd_conc, Eg by assumption; reflexivity).
        rewrite !lookup_pushW_other by exact K; apply A; [exact Ig|lia]. }
  assert (W : pushW F h (s1 ++ T) = pushW F h (s2 ++ T)) by (rewrite P1, P2, Same; reflexivity).
  apply (app_inv_tail T).
  rewrite <- (pushE_pushW F h (s1 ++ T) N1), <- (pushE_pushW F h (s2 ++ T) N2), W, (A h Ih 0) by lia; reflexivity.
Qed.

Theorem seg_ext n : seg_hyp n.
Proof.
  induction n as [|n IH]; intros s1 s2 Hn H1 H2 N1 N2 A.
  - destruct (first_ent s1) as [h|] eqn:E1.
    { exfalso; destruct (first_ent_some s1 h E1) as [v I]; pose proof (ent_pos h v s1 I); lia. }
    destruct (first_ent s2) as [h|] eqn:E2.
    { exfalso; destruct (first_ent_some s2 h E2) as [v I]; pose proof (ent_pos h v s2 I); lia. }
    apply weak_eq; auto using first_ent_none.
    intros h Ih; apply (look_inj h); rewrite <- !look_weak0 by (auto using first_ent_none, inG_conc); apply A; auto.
  - destruct (first_ent s1) as [h|] eqn:E1; [exact (seg_step n h s1 s2 IH Hn E1 H1 H2 N1 N2 A)|].
    destruct (first_ent s2) as [h|] eqn:E2.
    { symmetry; apply (seg_step n h s2 s1 IH); auto; [lia|intros g Ig i Li; symmetry; apply A; auto]. }
    apply weak_eq; auto using first_ent_none.
    intros h Ih; apply (look_inj h); rewrite <- !look_weak0 by (auto using first_ent_none, inG_conc); apply A; auto; lia.
Qed.

End Seg.

(** ** Codes

    A tag (a kind, [0] for [Pend] and [1] for [Done], and a list of
    atoms), the position of a label and an index, coded as one number by
    Cantor pairing. *)

Lemma to_nat_mono x y x' y' : x <= x' -> y <= y' -> to_nat (x, y) <= to_nat (x', y').
Proof.
  intros H1 H2; pose proof (to_nat_spec x y); pose proof (to_nat_spec x' y').
  assert ((y + x) * S (y + x) <= (y' + x') * S (y' + x')) by (apply Nat.mul_le_mono; lia).
  lia.
Qed.

Lemma to_nat_ge_r x y : y <= to_nat (x, y).
Proof. pose proof (to_nat_non_decreasing x y); lia. Qed.

Lemma to_nat_ge_l x y : x <= to_nat (x, y).
Proof. pose proof (to_nat_non_decreasing x y); lia. Qed.

Fixpoint lcode (l : list nat) : nat := match l with [] => 0 | a :: l => S (to_nat (a, lcode l)) end.

Fixpoint ldec (fuel c : nat) : option (list nat) :=
  match fuel with
  | 0 => None
  | S f => match c with
           | 0 => Some []
           | S c' => let (a, r) := of_nat c' in match ldec f r with Some l => Some (a :: l) | None => None end
           end
  end.

Lemma ldec_lcode l : forall f, lcode l < f -> ldec f (lcode l) = Some l.
Proof.
  induction l as [|a l IH]; intros [|f] Hf; cbn [lcode ldec] in Hf |- *; try lia; [reflexivity|].
  rewrite cancel_of_to, IH; [reflexivity|]; pose proof (to_nat_ge_r a (lcode l)); lia.
Qed.

Definition code (k : nat) (l : list nat) (g i : nat) : nat := to_nat (to_nat (k, lcode l), to_nat (g, i)).

Definition dec (c : nat) : nat * option (list nat) * nat * nat :=
  let (x, y) := of_nat c in
  let (k, lc) := of_nat x in
  let (g, i) := of_nat y in
  (k, ldec (S c) lc, g, i).

Lemma dec_code k l g i : dec (code k l g i) = (k, Some l, g, i).
Proof.
  unfold dec, code; rewrite !cancel_of_to, ldec_lcode; [reflexivity|].
  pose proof (to_nat_ge_r k (lcode l)); pose proof (to_nat_ge_l (to_nat (k, lcode l)) (to_nat (g, i))); lia.
Qed.

Lemma code_inj k l g i k' l' g' i' : code k l g i = code k' l' g' i' -> k = k' /\ l = l' /\ g = g' /\ i = i'.
Proof. intros E; pose proof (f_equal dec E) as D; rewrite !dec_code in D; injection D; auto. Qed.

(** Bounds: lists of length at most [K] with elements at most [A]. *)
Fixpoint LB (A k : nat) : nat := match k with 0 => 0 | S k => S (to_nat (A, LB A k)) end.

Lemma LB_mono A k k' : k <= k' -> LB A k <= LB A k'.
Proof.
  intros H; induction H as [|k' H IH]; [lia|]; cbn [LB].
  pose proof (to_nat_ge_r A (LB A k')); lia.
Qed.

Lemma lcode_le A l : Forall (fun a => a <= A) l -> lcode l <= LB A (List.length l).
Proof.
  induction 1 as [|a l Ha _ IH]; cbn; [lia|]; apply le_n_S, to_nat_mono; assumption.
Qed.

Definition cbound (A K NG B : nat) : nat := S (to_nat (to_nat (1, LB A K), to_nat (NG, B))).

Lemma code_lt A K NG B k l g i : k <= 1 -> List.length l <= K -> Forall (fun a => a <= A) l -> g <= NG -> i <= B ->
  code k l g i < cbound A K NG B.
Proof.
  intros Hk Hl HA Hg Hi; unfold code, cbound; apply le_n_S, to_nat_mono; apply to_nat_mono; try assumption.
  etransitivity; [apply lcode_le, HA|apply LB_mono, Hl].
Qed.

(** ** Labels as lists, and positions *)

Definition unl (l : option label) : lexp := match l with None => LNone | Some s => LCon s end.

Lemma cden_unl l : cden (unl l) = l.
Proof. destruct l; reflexivity. Qed.

Lemma conc_unl l : conc (unl l) = true.
Proof. destruct l; reflexivity. Qed.

Fixpoint lpos (l : option label) (G : list (option label)) : option nat :=
  match G with [] => None | m :: G => if label_eqb m l then Some 0 else option_map S (lpos l G) end.

Lemma lpos_some l G g : lpos l G = Some g -> nth g G None = l /\ g < List.length G.
Proof.
  revert g; induction G as [|m G IH]; intros g; cbn; [discriminate|].
  destruct (label_eqb_spec m l) as [->|_]; [intros E; injection E as <-; split; [reflexivity|lia]|].
  destruct (lpos l G) as [g'|]; cbn; [|discriminate]; intros E; injection E as <-.
  destruct (IH g' eq_refl); split; [assumption|lia].
Qed.

Lemma lpos_in l G : In l G -> exists g, lpos l G = Some g.
Proof.
  induction G as [|m G IH]; cbn; [tauto|]; intros I.
  destruct (label_eqb_spec m l) as [->|N]; [eauto|].
  destruct I as [->|I]; [contradiction|]; destruct (IH I) as [g ->]; cbn; eauto.
Qed.

Lemma lpos_none l G : lpos l G = None -> existsb (fun m => label_eqb m l) G = false.
Proof.
  induction G as [|m G IH]; cbn; [reflexivity|]; destruct (label_eqb m l); [discriminate|].
  destruct (lpos l G); cbn; [discriminate|auto].
Qed.

Lemma existsb_in l G : In l G -> existsb (fun m => label_eqb m l) G = true.
Proof.
  induction G as [|m G IH]; cbn; [tauto|]; intros [->|I]; [rewrite label_eqb_refl; reflexivity|].
  rewrite IH by exact I; apply orb_true_r.
Qed.

Lemma existsb_not_in l G : ~ In l G -> existsb (fun m => label_eqb m l) G = false.
Proof.
  induction G as [|m G IH]; cbn; [reflexivity|]; intros N.
  destruct (label_eqb_spec m l) as [->|_]; [exfalso; auto|]; apply IH; auto.
Qed.

(** ** Atoms of a word, and what follows its [j]-th atom *)

Fixpoint atoms (w : cword) : list nat :=
  match w with [] => [] | SA n :: w => n :: atoms w | _ :: w => atoms w end.

Fixpoint after (j : nat) (w : cword) : cword :=
  match w with
  | [] => []
  | s :: w' => match j with 0 => w | S j' => match s with SA _ => after j' w' | _ => after j w' end end
  end.

Lemma after_0 w : after 0 w = w.
Proof. destruct w; reflexivity. Qed.

Lemma after_suffix j w : exists q, w = q ++ after j w.
Proof.
  revert j; induction w as [|s w IH]; intros j; [exists []; reflexivity|].
  destruct j as [|j]; [exists []; reflexivity|]; cbn [after].
  destruct s as [g x|g|n]; [destruct (IH (S j)) as [q E]; exists (SE g x :: q)|destruct (IH (S j)) as [q E]; exists (SW g :: q)
    |destruct (IH j) as [q E]; exists (SA n :: q)]; cbn; f_equal; exact E.
Qed.

Lemma atoms_after j w : atoms (after j w) = skipn j (atoms w).
Proof.
  revert j; induction w as [|s w IH]; intros j; [destruct j; reflexivity|].
  destruct j as [|j]; [reflexivity|]; destruct s; cbn [after atoms skipn]; apply IH.
Qed.

Lemma after_after a b w : after a (after b w) = after (a + b) w.
Proof.
  revert b; induction w as [|s w IH]; intros b; [destruct a, b; reflexivity|].
  destruct b as [|b]; [rewrite Nat.add_0_r; reflexivity|].
  rewrite Nat.add_succ_r; destruct s; cbn [after]; [rewrite <- Nat.add_succ_r; apply IH|rewrite <- Nat.add_succ_r; apply IH|apply IH].
Qed.

(** The suffixes from an atom. *)
Lemma asuf_at P w : asuf P w -> exists m, m < List.length (atoms w) /\ P = SA (nth m (atoms w) 0) :: after (S m) w.
Proof.
  intros [[n [P' ->]] [q ->]]; induction q as [|s q IH].
  - exists 0; cbn; split; [lia|rewrite after_0; reflexivity].
  - destruct IH as [m [Lm E]]; destruct s as [g x|g|n'].
    + exists m; cbn [app atoms after]; split; [exact Lm|exact E].
    + exists m; cbn [app atoms after]; split; [exact Lm|exact E].
    + exists (S m); cbn [app atoms after List.length nth]; split; [lia|exact E].
Qed.

(** What follows the [j]-th atom: a stretch with no atom, then the
    [j+1]-th atom and what follows it, if any. *)
Lemma after_split j w : exists s, afree s /\
  after j w = s ++ match nth_error (atoms w) j with Some n => SA n :: after (S j) w | None => [] end.
Proof.
  revert j; induction w as [|t w IH]; intros j.
  - exists []; split; [constructor|]; destruct j; reflexivity.
  - destruct t as [g x|g|n].
    + destruct j as [|j].
      * destruct (IH 0) as [s [Hs E]]; rewrite after_0 in E; exists (SE g x :: s); split; [constructor; auto|].
        cbn [atoms after]; rewrite ?after_0; cbn; f_equal; exact E.
      * destruct (IH (S j)) as [s [Hs E]]; exists s; split; [exact Hs|exact E].
    + destruct j as [|j].
      * destruct (IH 0) as [s [Hs E]]; rewrite after_0 in E; exists (SW g :: s); split; [constructor; auto|].
        cbn [atoms after]; rewrite ?after_0; cbn; f_equal; exact E.
      * destruct (IH (S j)) as [s [Hs E]]; exists s; split; [exact Hs|exact E].
    + destruct j as [|j].
      * exists []; split; [constructor|]; cbn [atoms after nth_error]; rewrite ?after_0; reflexivity.
      * destruct (IH j) as [s [Hs E]]; exists s; split; [exact Hs|exact E].
Qed.

(** ** The renamings for the atoms *)

Lemma unshift_other l v : v_label v <> l -> unshift_rvar (mk_rvar l 0) v = v.
Proof.
  destruct v as [l' j]; intros N; unfold unshift_rvar; cbn [v_label v_index].
  destruct (label_eqb_spec l l') as [->|_]; [contradiction|reflexivity].
Qed.

Lemma shift_other' l v : v_label v <> l -> shift_rvar (mk_rvar l 0) v = v.
Proof. destruct v as [l' j]; apply shift_other. Qed.

Lemma eqb_other l v : v_label v <> l -> rvar_eqb v (mk_rvar l 0) = false.
Proof. intros N; destruct (rvar_eqb_spec v (mk_rvar l 0)) as [->|_]; [contradiction N; reflexivity|reflexivity]. Qed.

(** An entry for each index below [M] of the label [L], then [M]
    weakenings: [L]'s variables below [M] go where [f] says, the others
    stay. *)
Definition mkent (L : lexp) (t : rvar) : cstep := SE L (VVar (unl (v_label t)) None (v_index t)).

Definition rblock (L : lexp) (M : nat) (f : nat -> rvar) : cword := map (fun c => mkent L (f c)) (seq 0 M) ++ repeat (SW L) M.

Section Blocks.

Context {T : Type} (Tempty : T -> False).
Variables (lenv : list label) (aenv : list (radj T)).

Local Abbreviation Fw := (Fw Tempty lenv aenv).

Lemma Fw_other_SE L x w v : conc L = true -> v_label v <> cden L -> Fw (SE L x :: w) v = Fw w v.
Proof. intros HL N; rewrite Fw_SE, lden_conc, eqb_other, unshift_other by assumption; reflexivity. Qed.

Lemma Fw_other_SW L w v : conc L = true -> v_label v <> cden L -> Fw (SW L :: w) v = Fw w v.
Proof. intros HL N; rewrite Fw_SW, lden_conc, shift_other' by assumption; reflexivity. Qed.

Lemma Fw_ents L f X : conc L = true -> forall M s i,
  Fw (map (fun c => mkent L (f c)) (seq s M) ++ X) (mk_rvar (cden L) i) =
  if i <? M then f (s + i) else Fw X (mk_rvar (cden L) (i - M)).
Proof.
  intros HL M; induction M as [|M IH]; intros s i; [cbn; rewrite Nat.sub_0_r; reflexivity|].
  cbn [seq map app]; unfold mkent at 1; rewrite Fw_SE, lden_conc by exact HL.
  destruct i as [|i].
  - unfold rvar_eqb; cbn [v_label v_index]; rewrite label_eqb_refl; cbn [andb Nat.eqb].
    rewrite Vv_var, lden_conc, cden_unl by apply conc_unl; rewrite Nat.add_0_r; destruct (f s); reflexivity.
  - unfold rvar_eqb; cbn [v_label v_index]; rewrite label_eqb_refl; cbn [andb Nat.eqb].
    unfold unshift_rvar; cbn [v_label v_index]; rewrite label_eqb_refl; cbn [andb Nat.ltb Nat.leb Nat.sub]; rewrite ?Nat.sub_0_r.
    rewrite IH; cbn [Nat.ltb Nat.leb]; rewrite Nat.add_succ_r; reflexivity.
Qed.

Lemma Fw_ents_other L f X M s v : conc L = true -> v_label v <> cden L ->
  Fw (map (fun c => mkent L (f c)) (seq s M) ++ X) v = Fw X v.
Proof.
  intros HL N; revert s; induction M as [|M IH]; intros s; [reflexivity|].
  cbn [seq map app]; unfold mkent at 1; rewrite Fw_other_SE by assumption; apply IH.
Qed.

Lemma Fw_weaks L X M : conc L = true -> forall i, Fw (repeat (SW L) M ++ X) (mk_rvar (cden L) i) = Fw X (mk_rvar (cden L) (i + M)).
Proof.
  intros HL; induction M as [|M IH]; intros i; [rewrite Nat.add_0_r; reflexivity|].
  cbn [repeat app]; rewrite Fw_SW, lden_conc by exact HL.
  unfold shift_rvar; cbn [v_label v_index]; rewrite label_eqb_refl; cbn [andb Nat.leb].
  rewrite IH, Nat.add_succ_r; reflexivity.
Qed.

Lemma Fw_weaks_other L X M v : conc L = true -> v_label v <> cden L -> Fw (repeat (SW L) M ++ X) v = Fw X v.
Proof. intros HL N; induction M as [|M IH]; [reflexivity|]; cbn [repeat app]; rewrite Fw_other_SW by assumption; exact IH. Qed.

Lemma Fw_block L M f X v : conc L = true ->
  Fw (rblock L M f ++ X) v = if label_eqb (v_label v) (cden L) && (v_index v <? M) then f (v_index v) else Fw X v.
Proof.
  intros HL; unfold rblock; rewrite <- app_assoc; destruct v as [l i]; cbn [v_label v_index].
  destruct (label_eqb_spec l (cden L)) as [->|N]; cbn [andb].
  - rewrite Fw_ents by exact HL; destruct (i <? M) eqn:Li; [reflexivity|].
    rewrite Fw_weaks by exact HL; apply Nat.ltb_ge in Li; f_equal; f_equal; lia.
  - rewrite Fw_ents_other, Fw_weaks_other by (exact HL || exact N); reflexivity.
Qed.

End Blocks.

Section Inst.

Context {T : Type} (Tempty : T -> False).
Variable lenv : list label.
Variables (G : list (option label)) (zs : label) (A K B : nat).
Hypothesis Hzs : ~ In (Some zs) G.

Definition Cb : nat := cbound A K (List.length G) B.

(** The renaming for the atom [n]. *)
Definition rho (n : nat) (v : rvar) : rvar :=
  match v with
  | mk_rvar l c =>
      if label_eqb l (Some zs) then
        if c <? Cb then
          match dec c with
          | (1, Some d, g, i) => mk_rvar (Some zs) (code 1 (n :: d) g i)
          | (0, Some (m :: p), g, i) =>
              if Nat.eqb m n then match p with [] => mk_rvar (nth g G None) i | _ => mk_rvar (Some zs) (code 0 p g i) end
              else v
          | _ => v
          end
        else v
      else match lpos l G with Some g => if c <? B then mk_rvar (Some zs) (code 1 [n] g c) else v | None => v end
  end.

Definition uw (n : nat) : cword :=
  rblock (LCon zs) Cb (fun c => rho n (mk_rvar (Some zs) c))
  ++ List.concat (map (fun l => rblock (unl l) B (fun i => rho n (mk_rvar l i))) G).

Lemma Fw_gblocks aenv n G' v :
  Fw Tempty lenv aenv (List.concat (map (fun l => rblock (unl l) B (fun i => rho n (mk_rvar l i))) G')) v =
  if existsb (fun m => label_eqb m (v_label v)) G' && (v_index v <? B) then rho n v else v.
Proof.
  induction G' as [|l G' IH]; [cbn [map List.concat existsb andb]; apply (Fw_nil Tempty)|].
  cbn [map List.concat]; rewrite Fw_block by apply conc_unl; rewrite cden_unl, IH; cbn [existsb].
  destruct v as [l' i]; cbn [v_label v_index].
  destruct (label_eqb_spec l' l) as [->|N]; [rewrite label_eqb_refl; cbn [orb andb]; destruct (i <? B); rewrite ?andb_false_r; reflexivity|].
  rewrite (proj2 (label_eqb_neq l l')) by congruence; reflexivity.
Qed.

Lemma Fw_uw aenv n v : Fw Tempty lenv aenv (uw n) v = rho n v.
Proof.
  unfold uw; rewrite Fw_block by reflexivity; rewrite Fw_gblocks; cbn [cden].
  destruct v as [l c]; cbn [v_label v_index].
  destruct (label_eqb_spec l (Some zs)) as [->|N].
  - rewrite ?label_eqb_refl; cbn [andb]; destruct (c <? Cb) eqn:Lc; [reflexivity|].
    rewrite existsb_not_in by exact Hzs; unfold rho; cbv beta iota; rewrite ?label_eqb_refl, Lc; reflexivity.
  - rewrite ?(proj2 (label_eqb_neq _ _) N); cbn [andb].
    destruct (existsb _ G && (c <? B)) eqn:E; [reflexivity|].
    unfold rho; cbv beta iota; rewrite ?(proj2 (label_eqb_neq _ _) N).
    destruct (lpos l G) as [g|] eqn:P; [|reflexivity].
    destruct (c <? B) eqn:Lc; [|reflexivity].
    exfalso; rewrite andb_true_r in E.
    destruct (lpos_some l G g P) as [Eg Lg]; rewrite <- Eg in E.
    assert (I : In (nth g G None) G) by (apply nth_In; exact Lg).
    rewrite existsb_in in E by exact I; discriminate.
Qed.

Lemma nth_map_seq {X} (f : nat -> X) d n m : n < m -> nth n (map f (seq 0 m)) d = f n.
Proof.
  intros L; rewrite (nth_indep _ _ (f 0)) by (rewrite length_map, length_seq; exact L).
  rewrite map_nth, seq_nth by exact L; reflexivity.
Qed.

Definition aenv_inst : list (radj T) := map (fun n => @wden (kmodel lenv [] [] []) (uw n) ridentity) (seq 0 A).

Lemma aden_inst n v : n < A -> rr Tempty (rapply (aden aenv_inst n) v) = rho n v.
Proof.
  intros Ln; unfold aden, aenv_inst.
  rewrite nth_map_seq by exact Ln; exact (Fw_uw [] n v).
Qed.

End Inst.

(** ** Probing two words *)

Definition vidx (x : cval) : nat := match x with VVar _ _ i | VLook _ _ i _ => i | VTerm _ _ => 0 end.

Fixpoint maxidx (w : cword) : nat :=
  match w with [] => 0 | SE _ x :: w => Nat.max (vidx x) (maxidx w) | _ :: w => maxidx w end.

Lemma maxidx_app q w : maxidx w <= maxidx (q ++ w).
Proof. induction q as [|[] q IH]; cbn [app maxidx]; lia. Qed.

Lemma after_after_succ m j w : after (S m) (after j w) = after (S m + j) w.
Proof. apply after_after. Qed.

Lemma after_big j w : List.length (atoms w) < j -> after j w = [].
Proof.
  revert j; induction w as [|s w IH]; intros j L; [reflexivity|].
  destruct j as [|j]; [cbn in L; lia|]; destruct s; cbn [atoms List.length] in L; cbn [after]; apply IH; cbn; lia.
Qed.

Section Probe.

Context {T : Type} (Tempty : T -> False).
Variable lenv : list label.
Variables (Gl : list lexp) (zs : label) (A K B : nat).
Hypothesis GC : Forall (fun g => conc g = true) Gl.
Hypothesis Hzs : ~ In (Some zs) (map cden Gl).

Local Abbreviation G := (map cden Gl).
Local Abbreviation NG := (List.length (map cden Gl)).
Local Abbreviation aenv := (@aenv_inst T lenv (map cden Gl) zs A K B).
Local Abbreviation Fw' := (Fw Tempty lenv aenv).
Local Abbreviation rho := (rho (map cden Gl) zs A K B).
Local Abbreviation Cb := (Cb (map cden Gl) A K B).

Definition vlab (x : cval) : Prop := match x with VVar h _ _ | VLook h _ _ _ => In h Gl | VTerm _ _ => False end.

Definition stepok (s : cstep) : Prop :=
  match s with SE h x => In h Gl /\ vlab x | SW h => In h Gl | SA n => n < A end.

Definition wok (w : cword) : Prop := Forall stepok w.

Lemma Gconc h : In h Gl -> conc h = true.
Proof. intros I; exact (proj1 (Forall_forall _ _) GC h I). Qed.

Lemma zfresh h : In h Gl -> cden h <> Some zs.
Proof. intros I E; apply Hzs; rewrite <- E; apply in_map, I. Qed.

Lemma wok_app q w : wok (q ++ w) -> wok w.
Proof. apply Forall_app. Qed.

Lemma Fw_SA_inst n w v : n < A -> Fw' (SA n :: w) v = Fw' w (rho n v).
Proof. intros L; rewrite Fw_SA, (aden_inst Tempty lenv _ zs A K B Hzs) by exact L; reflexivity. Qed.

Lemma pass_z s w c : stepok s -> isatom s = false -> Fw' (s :: w) (mk_rvar (Some zs) c) = Fw' w (mk_rvar (Some zs) c).
Proof.
  destruct s as [h x|h|n]; cbn [stepok isatom]; intros Hs Na; try discriminate.
  - destruct Hs as [I _]; apply Fw_other_SE; [apply Gconc, I|cbn; intros E; apply (zfresh h I); symmetry; exact E].
  - apply Fw_other_SW; [apply Gconc, Hs|cbn; intros E; apply (zfresh h Hs); symmetry; exact E].
Qed.

Lemma rho_done n d g i : code 1 d g i < Cb -> rho n (mk_rvar (Some zs) (code 1 d g i)) = mk_rvar (Some zs) (code 1 (n :: d) g i).
Proof.
  intros L; unfold RenComplete.rho; cbv beta iota; rewrite label_eqb_refl.
  rewrite (proj2 (Nat.ltb_lt _ _) L), dec_code; reflexivity.
Qed.

Lemma rho_pend n p g i : code 0 (n :: p) g i < Cb ->
  rho n (mk_rvar (Some zs) (code 0 (n :: p) g i)) = match p with [] => mk_rvar (nth g G None) i | _ => mk_rvar (Some zs) (code 0 p g i) end.
Proof.
  intros L; unfold RenComplete.rho; cbv beta iota; rewrite label_eqb_refl.
  rewrite (proj2 (Nat.ltb_lt _ _) L), dec_code, Nat.eqb_refl; reflexivity.
Qed.

Lemma rho_goal n h g i : In h Gl -> lpos (cden h) G = Some g -> i < B ->
  rho n (mk_rvar (cden h) i) = mk_rvar (Some zs) (code 1 [n] g i).
Proof.
  intros I P L; unfold RenComplete.rho; cbv beta iota.
  rewrite (proj2 (label_eqb_neq _ _) (zfresh h I)), P, (proj2 (Nat.ltb_lt _ _) L); reflexivity.
Qed.

(** A fresh variable tagged [Done] passes the steps, and collects the
    atoms. *)
Lemma done_pass D : forall d g i, wok D -> List.length d + List.length (atoms D) <= K -> Forall (fun a => a <= A) d -> g <= NG -> i <= B ->
  Fw' D (mk_rvar (Some zs) (code 1 d g i)) = mk_rvar (Some zs) (code 1 (rev (atoms D) ++ d) g i).
Proof.
  induction D as [|s D IH]; intros d g i HD Hl Hd Hg Hi; [apply Fw_nil|].
  inversion HD as [|? ? Hs HD']; subst.
  destruct s as [h x|h|n].
  - rewrite pass_z by (exact Hs || reflexivity); apply IH; auto.
  - rewrite pass_z by (exact Hs || reflexivity); apply IH; auto.
  - cbn [stepok] in Hs; cbn [atoms List.length rev] in Hl |- *.
    rewrite Fw_SA_inst, rho_done by (exact Hs || (apply code_lt; auto; lia)).
    rewrite IH; [rewrite <- app_assoc; reflexivity|exact HD'|cbn; lia|constructor; [lia|exact Hd]|exact Hg|exact Hi].
Qed.

(** A fresh variable tagged [Pend p], [p] the first atoms of [w], reads
    what [w] does after them. *)
Lemma pend_pass w : forall p g i, wok w -> p <> [] -> (exists r, atoms w = p ++ r) -> List.length p <= K -> g < NG -> i <= B ->
  Fw' w (mk_rvar (Some zs) (code 0 p g i)) = Fw' (after (List.length p) w) (mk_rvar (nth g G None) i).
Proof.
  induction w as [|s w IH]; intros p g i Hw Hp [r Er] Hl Hg Hi.
  - destruct p; [contradiction|discriminate].
  - inversion Hw as [|? ? Hs Hw']; subst.
    destruct p as [|n' p']; [contradiction|].
    destruct s as [h x|h|n].
    + rewrite pass_z by (exact Hs || reflexivity); cbn [List.length after]; rewrite <- (IH (n' :: p')); auto; eauto.
    + rewrite pass_z by (exact Hs || reflexivity); cbn [List.length after]; rewrite <- (IH (n' :: p')); auto; eauto.
    + cbn [atoms app] in Er; injection Er as <- Er; cbn [stepok] in Hs.
      assert (HA : Forall (fun a => a <= A) (n :: p')).
      { constructor; [lia|]. clear -Hw' Er; apply Forall_forall; intros a Ia.
        assert (Iw : In a (atoms w)) by (rewrite Er; apply in_or_app; auto).
        clear -Hw' Iw; induction w as [|[] w IHw]; cbn in Iw; inversion Hw'; subst; try tauto.
        destruct Iw as [<-|Iw]; [cbn in *; lia|auto]. }
      rewrite Fw_SA_inst, rho_pend by (exact Hs || (apply code_lt; auto; lia)).
      destruct p' as [|n'' p''].
      * cbn [List.length after]; rewrite after_0; reflexivity.
      * rewrite IH; [reflexivity|exact Hw'|discriminate|eauto|cbn in Hl |- *; lia|exact Hg|exact Hi].
Qed.

(** What a value is sent to. *)
Definition dv (x : cval) : rvar :=
  match x with
  | VVar h _ i => mk_rvar (cden h) i
  | VLook h _ i P => match lpos (cden h) G with Some g => mk_rvar (Some zs) (code 1 (rev (atoms P)) g i) | None => mk_rvar None 0 end
  | VTerm _ _ => mk_rvar None 0
  end.

Lemma asuf_wok P D : asuf P D -> wok D -> wok P.
Proof. intros [_ [q ->]]; apply wok_app. Qed.

Lemma Vv_dv x D : vgood x D -> wok D -> vlab x -> vidx x < B -> List.length (atoms D) <= K -> Vv Tempty lenv aenv x = dv x.
Proof.
  intros Hx HD Hl Hi HK; destruct x as [h o i|u p|h o i P]; cbn [vgood vlab vidx] in *; try tauto.
  - destruct Hx as [Hh ->]; rewrite Vv_var, lden_conc by exact Hh; reflexivity.
  - destruct Hx as [Hh [-> HP]]; rewrite Vv_look, lden_conc by exact Hh; cbn [dv].
    destruct (lpos_in (cden h) G (in_map _ _ _ Hl)) as [g P']; rewrite P'.
    pose proof (asuf_wok P D HP HD) as WP.
    destruct HP as [[n [P'' ->]] [q ->]].
    inversion WP as [|? ? Hn WP']; subst; cbn [stepok] in Hn.
    rewrite Fw_SA_inst, (rho_goal n h g i Hl P' Hi) by exact Hn.
    assert (Latoms : List.length (atoms (q ++ SA n :: P'')) = List.length (atoms q) + S (List.length (atoms P''))).
    { clear; induction q as [|[] q IH]; cbn [app atoms List.length]; lia. }
    destruct (lpos_some _ _ _ P') as [_ Lg].
    rewrite done_pass; [cbn [atoms rev]; reflexivity|exact WP'|cbn; lia|constructor; [lia|constructor]|lia|lia].
Qed.

(** Labels and indices of look-ups. *)
Lemma lookup_lab_idx F h i D : In h Gl -> wok D ->
  vlab (lookup F h None i D) /\ vidx (lookup F h None i D) <= i + List.length D + maxidx D.
Proof.
  intros Ih; pose proof (Gconc h Ih) as Hh; revert i; induction D as [|s D IH]; intros i HD.
  - cbn; split; [exact Ih|lia].
  - inversion HD as [|? ? Hs HD']; subst.
    destruct s as [g x|g|n]; cbn [stepok] in Hs.
    + destruct Hs as [Ig Hx]; rewrite look_SE by (exact Hh || exact (Gconc g Ig)); cbn [List.length maxidx].
      destruct (lexp_eqb g h); [destruct i as [|i]|].
      * split; [exact Hx|lia].
      * destruct (IH i HD') as [A1 A2]; split; [exact A1|lia].
      * destruct (IH i HD') as [A1 A2]; split; [exact A1|lia].
    + rewrite look_SW by (exact Hh || exact (Gconc g Hs)); cbn [List.length maxidx].
      destruct (lexp_eqb g h); [destruct (IH (S i) HD') as [A1 A2]|destruct (IH i HD') as [A1 A2]]; split; auto; lia.
    + rewrite look_SA; cbn; split; [exact Ih|lia].
Qed.

(** *** Two words with the same meaning are equal *)

Variable F : order.
Hypothesis Hirr : forall a, lt_known F a a = false.
Hypothesis Htrans : forall a b c, lt_known F a b = true -> lt_known F b c = true -> lt_known F a c = true.

Variables w1 w2 : cword.
Hypotheses (N1 : nfb F w1 = true) (N2 : nfb F w2 = true) (G1 : good w1) (G2 : good w2) (W1 : wok w1) (W2 : wok w2).
Hypotheses (K1 : List.length (atoms w1) <= K) (K2 : List.length (atoms w2) <= K).
Hypothesis HB : 2 * (List.length w1 + List.length w2) + maxidx w1 + maxidx w2 < B.
Hypothesis Same : forall v, Fw' w1 v = Fw' w2 v.

Lemma same_atoms : atoms w1 = atoms w2.
Proof.
  pose proof (Same (mk_rvar (Some zs) (code 1 [] 0 0))) as E.
  rewrite !done_pass in E by (auto; cbn; lia).
  injection E as E; apply code_inj in E as [_ [E _]]; rewrite !app_nil_r in E.
  rewrite <- (rev_involutive (atoms w1)), E, rev_involutive; reflexivity.
Qed.

Section Step.

Variable j : nat.
Hypothesis IH : forall m, j < m -> after m w1 = after m w2.

Lemma suffix_props w : nfb F w = true -> good w -> wok w ->
  nfb F (after j w) = true /\ good (after j w) /\ wok (after j w) /\ maxidx (after j w) <= maxidx w /\ List.length (after j w) <= List.length w.
Proof.
  intros Hn Hg Hw; destruct (after_suffix j w) as [q Eq].
  rewrite Eq in Hn, Hg, Hw; split; [exact (nfb_app_r F _ _ Hn)|split; [exact (good_app_r _ _ Hg)|split; [exact (wok_app _ _ Hw)|]]].
  rewrite Eq at 2 4; split; [apply maxidx_app|rewrite length_app; lia].
Qed.

(** The payloads read in what follows the [j]-th atom are the same. *)
Lemma dv_inj x1 x2 : vgood x1 (after j w1) -> vgood x2 (after j w2) -> vlab x1 -> vlab x2 -> dv x1 = dv x2 -> x1 = x2.
Proof.
  pose proof same_atoms as Esa.
  intros V1 V2 L1 L2 E.
  destruct x1 as [h1 o1 i1|u1 p1|h1 o1 i1 P1], x2 as [h2 o2 i2|u2 p2|h2 o2 i2 P2]; cbn [vgood vlab dv] in *; try tauto.
  - destruct V1 as [_ ->], V2 as [_ ->]; injection E as E ->; rewrite (cden_inj h1 h2 (Gconc h1 L1) (Gconc h2 L2) E); reflexivity.
  - destruct (lpos_in (cden h2) G (in_map _ _ _ L2)) as [g P]; rewrite P in E.
    injection E as E _; exfalso; exact (zfresh h1 L1 E).
  - destruct (lpos_in (cden h1) G (in_map _ _ _ L1)) as [g P]; rewrite P in E.
    injection E as E _; exfalso; exact (zfresh h2 L2 (eq_sym E)).
  - destruct V1 as [_ [-> A1]], V2 as [_ [-> A2]].
    destruct (lpos_in (cden h1) G (in_map _ _ _ L1)) as [g1 P1g], (lpos_in (cden h2) G (in_map _ _ _ L2)) as [g2 P2g].
    rewrite P1g, P2g in E; injection E as E; apply code_inj in E as [_ [El [Eg Ei]]]; subst g2 i2.
    destruct (lpos_some _ _ _ P1g) as [Eh1 _], (lpos_some _ _ _ P2g) as [Eh2 _].
    assert (Eh : h1 = h2) by (apply cden_inj; try apply Gconc; auto; congruence); subst h2.
    apply asuf_at in A1 as [m1 [Lm1 ->]], A2 as [m2 [Lm2 ->]].
    rewrite !atoms_after in *; rewrite !after_after in *; rewrite <- Esa in *.
    assert (Lr : List.length (atoms (after (S m1 + j) w1)) = List.length (atoms (after (S m2 + j) w2))).
    { cbn [atoms rev] in El; apply (f_equal (@List.length nat)) in El; rewrite !length_app, !length_rev in El; cbn [List.length] in El; lia. }
    rewrite !atoms_after, <- Esa, !length_skipn in Lr; rewrite length_skipn in Lm1, Lm2.
    assert (Em : m1 = m2) by lia; subst m2.
    rewrite (IH (S m1 + j)) by lia; reflexivity.
Qed.

Lemma step : after j w1 = after j w2.
Proof.
  pose proof same_atoms as Esa.
  destruct (Nat.lt_ge_cases (List.length (atoms w1)) j) as [Big|Small].
  { rewrite !after_big by (rewrite <- ?Esa; exact Big); reflexivity. }
  destruct (suffix_props w1 N1 G1 W1) as [Nd1 [Gd1 [Wd1 [M1 L1]]]].
  destruct (suffix_props w2 N2 G2 W2) as [Nd2 [Gd2 [Wd2 [M2 L2]]]].
  destruct (after_split j w1) as [s1 [Af1 E1]], (after_split j w2) as [s2 [Af2 E2]].
  set (X := match nth_error (atoms w1) j with Some n => SA n :: after (S j) w1 | None => [] end).
  assert (E2' : after j w2 = s2 ++ X).
  { rewrite E2; unfold X; rewrite <- Esa; destruct (nth_error (atoms w1) j); [rewrite (IH (S j)) by lia|]; reflexivity. }
  fold X in E1.
  assert (HX : tailok X) by (unfold X; destruct (nth_error _ _); [right; eauto|left; reflexivity]).
  assert (I1 : inG Gl s1).
  { rewrite E1 in Wd1; apply Forall_app in Wd1 as [Ws _]; apply Forall_forall; intros t It.
    pose proof (proj1 (Forall_forall _ _) Ws t It) as St; pose proof (proj1 (Forall_forall _ _) Af1 t It) as At.
    destruct t as [g x|g|n]; cbn in St, At; [exists g; split; [reflexivity|tauto]|exists g; auto|discriminate]. }
  assert (I2 : inG Gl s2).
  { rewrite E2' in Wd2; apply Forall_app in Wd2 as [Ws _]; apply Forall_forall; intros t It.
    pose proof (proj1 (Forall_forall _ _) Ws t It) as St; pose proof (proj1 (Forall_forall _ _) Af2 t It) as At.
    destruct t as [g x|g|n]; cbn in St, At; [exists g; split; [reflexivity|tauto]|exists g; auto|discriminate]. }
  assert (Ent : forall s q, ent s <= List.length (s ++ q)) by (intros s q; rewrite length_app; induction s as [|[] s IHs]; cbn; lia).
  rewrite E1, E2'; f_equal.
  apply (seg_ext F Hirr Htrans Gl GC X HX (List.length w1 + List.length w2)); auto.
  - pose proof (Ent s1 X); pose proof (Ent s2 X); rewrite <- E1 in *; rewrite <- E2' in *; lia.
  - rewrite <- E1; exact Nd1.
  - rewrite <- E2'; exact Nd2.
  - intros h Ih i Li; rewrite <- E1, <- E2'.
    destruct (lpos_in (cden h) G (in_map _ _ _ Ih)) as [g P]; destruct (lpos_some _ _ _ P) as [Eg Lg].
    (* the probe for what follows the [j]-th atom *)
    assert (Probe : forall w, wok w -> atoms w = atoms w1 -> List.length (atoms w) <= K ->
      Fw' w (match j with 0 => mk_rvar (cden h) i | _ => mk_rvar (Some zs) (code 0 (firstn j (atoms w1)) g i) end)
      = Fw' (after j w) (mk_rvar (cden h) i)).
    { intros w Hw Ea Kw; destruct j as [|j']; [rewrite after_0; reflexivity|].
      rewrite pend_pass; [rewrite length_firstn, Nat.min_l, Eg by lia; reflexivity|exact Hw|
        destruct (atoms w1); cbn in Small; [lia|discriminate]|exists (skipn (S j') (atoms w1)); rewrite Ea, firstn_skipn; reflexivity|
        rewrite length_firstn; lia|exact Lg|lia]. }
    pose proof (Same (match j with 0 => mk_rvar (cden h) i | _ => mk_rvar (Some zs) (code 0 (firstn j (atoms w1)) g i) end)) as S0.
    rewrite (Probe w1 W1 eq_refl K1), (Probe w2 W2 (eq_sym Esa) K2) in S0.
    rewrite !(Fw_lookup Tempty lenv aenv F) in S0 by (exact (Gconc h Ih) || assumption).
    destruct (lookup_lab_idx F h i (after j w1) Ih Wd1) as [La1 Li1].
    destruct (lookup_lab_idx F h i (after j w2) Ih Wd2) as [La2 Li2].
    rewrite (Vv_dv _ (after j w1)), (Vv_dv _ (after j w2)) in S0; try assumption; try (apply lookup_good; [exact (Gconc h Ih)|assumption]);
      try lia; try (rewrite atoms_after, length_skipn; lia).
    apply dv_inj; try assumption; apply lookup_good; (exact (Gconc h Ih) || assumption).
Qed.

End Step.

Theorem probe_eq : w1 = w2.
Proof.
  assert (All : forall d j, List.length (atoms w1) <= j + d -> after j w1 = after j w2).
  { induction d as [|d IHd]; intros j L; apply step; intros m Lm.
    - rewrite !after_big by (rewrite <- ?same_atoms; lia); reflexivity.
    - destruct (Nat.lt_ge_cases (List.length (atoms w1)) m) as [Big|Sm].
      + rewrite !after_big by (rewrite <- ?same_atoms; lia); reflexivity.
      + apply IHd; lia. }
  rewrite <- (after_0 w1), <- (after_0 w2); apply (All (List.length (atoms w1)) 0); lia.
Qed.

End Probe.

(** ** The theorem *)

(** Labels of a word: of its steps and of the values of its entries. *)
Definition vl (x : cval) : list lexp := match x with VVar h _ _ | VLook h _ _ _ => [h] | VTerm _ _ => [] end.

Fixpoint labs (w : cword) : list lexp :=
  match w with
  | [] => []
  | SE h x :: w => h :: vl x ++ labs w
  | SW h :: w => h :: labs w
  | SA _ :: w => labs w
  end.

Fixpoint amax (w : cword) : nat :=
  match w with [] => 0 | SA n :: w => Nat.max n (amax w) | _ :: w => amax w end.

Lemma labs_conc w : good w -> Forall (fun g => conc g = true) (labs w).
Proof.
  induction w as [|[h x|h|n] w IH]; cbn [good labs]; intros Hw.
  - constructor.
  - destruct Hw as [Hh [Hx Hw]]; constructor; [exact Hh|apply Forall_app; split; [|exact (IH Hw)]].
    destruct x; cbn in Hx |- *; try tauto; (apply Forall_cons; [apply Hx|apply Forall_nil]).
  - destruct Hw as [Hh Hw]; constructor; auto.
  - auto.
Qed.

Lemma wok_of Gl A w : good w -> incl (labs w) Gl -> amax w < A -> wok Gl A w.
Proof.
  induction w as [|[h x|h|n] w IH]; cbn [good labs amax]; intros Hw I L; constructor.
  - cbn [stepok]; split; [apply I; left; reflexivity|].
    destruct Hw as [_ [Hx _]]; destruct x; cbn in Hx |- *; try tauto; apply I; right; left; reflexivity.
  - apply IH; [tauto|intros a Ia; apply I; right; apply in_or_app; right; exact Ia|lia].
  - cbn [stepok]; apply I; left; reflexivity.
  - apply IH; [tauto|intros a Ia; apply I; right; exact Ia|lia].
  - cbn [stepok]; lia.
  - apply IH; [exact Hw|exact I|lia].
Qed.

(** A label longer than every concrete label of a list. *)
Fixpoint biglab (Gl : list lexp) : label :=
  match Gl with
  | [] => "a"%string
  | LCon s :: Gl => String.append s (biglab Gl)
  | _ :: Gl => biglab Gl
  end.

Lemma slen_append s t : String.length (String.append s t) = String.length s + String.length t.
Proof. induction s as [|c s IH]; cbn; [reflexivity|rewrite IH; reflexivity]. Qed.

Lemma biglab_pos Gl : 0 < String.length (biglab Gl).
Proof. induction Gl as [|[] Gl IH]; cbn [biglab]; rewrite ?slen_append; cbn; lia. Qed.

Lemma biglab_long Gl s : In (LCon s) Gl -> String.length s < String.length (biglab Gl).
Proof.
  induction Gl as [|g Gl IH]; intros I; [destruct I|].
  destruct I as [Eg|I]; [subst g; cbn [biglab]; rewrite slen_append; pose proof (biglab_pos Gl); lia|].
  specialize (IH I); destruct g; cbn [biglab]; rewrite ?slen_append; lia.
Qed.

Lemma biglab_fresh Gl : ~ In (Some (biglab Gl)) (map cden Gl).
Proof.
  intros I; apply in_map_iff in I as [g [E I]]; destruct g; cbn [cden] in E; try discriminate.
  injection E as E; apply biglab_long in I; rewrite E in I; lia.
Qed.

Section Main.

Context {T : Type} (Tempty : T -> False).
Variables (lenv : list label) (l : list (lexp * lexp)).
Hypothesis Hl : lfacts_ok lenv l.

Local Abbreviation F := (order_of l).

Let Hirr := order_of_irrefl l lenv Hl.
Let Htrans := order_of_trans l lenv Hl.

Lemma afrag_aok_all : (forall a, afrag a = true -> aok 0 a = true) /\ (forall t, tfrag t = true -> tok 0 t = true).
Proof.
  apply exp_mind; cbn [afrag tfrag aok tok]; intros;
    repeat match goal with H : _ && _ = true |- _ => apply andb_true_iff in H as [? ?] end;
    rewrite ?andb_true_iff; try discriminate; auto.
Qed.

Lemma norm_nfb e : nfb F (norm F e []) = true.
Proof.
  pose proof (proj1 (tm_norm_all F Hirr Htrans) e (exist (fun w => nfb F w = true) [] eq_refl)) as E.
  cbn [proj1_sig] in E; rewrite <- E; exact (proj2_sig (@ca (tmodel F Hirr Htrans) e (exist (fun w => nfb F w = true) [] eq_refl))).
Qed.

(** The word of an expression, read as a renaming, is what the
    expression means. *)
Lemma word_meaning aenv e v : afrag e = true ->
  Fw Tempty lenv aenv (norm F e []) v = rr Tempty (rapply (aeden lenv [] aenv [] e) v).
Proof.
  intros He; unfold Fw.
  rewrite (norm_meaning (kmodel lenv [] aenv []) F (kcons lenv [] aenv [] F (order_of_ok lenv l Hl))).
  destruct (kden lenv [] aenv [] 0 (le_n _)) as [Ka _].
  rewrite (Ka e (proj1 afrag_aok_all e He)), rcompose_identity_l; reflexivity.
Qed.

(** Two expressions of the fragment equal however their atoms are read
    as renamings have the same normal form. *)
Theorem ren_complete e1 e2 : afrag e1 = true -> afrag e2 = true ->
  (forall aenv : list (radj T), aeden lenv [] aenv [] e1 = aeden lenv [] aenv [] e2) ->
  norm F e1 [] = norm F e2 [].
Proof.
  intros H1 H2 E.
  pose proof (norm_good F e1 H1) as G1; pose proof (norm_good F e2 H2) as G2.
  set (w1 := norm F e1 []) in *; set (w2 := norm F e2 []) in *.
  set (Gl := labs w1 ++ labs w2).
  assert (GC : Forall (fun g => conc g = true) Gl) by (apply Forall_app; split; apply labs_conc; assumption).
  apply (probe_eq Tempty lenv Gl (biglab Gl) (S (amax w1 + amax w2)) (List.length (atoms w1) + List.length (atoms w2))
    (S (2 * (List.length w1 + List.length w2) + maxidx w1 + maxidx w2)) GC (biglab_fresh Gl) F Hirr Htrans);
    try apply norm_nfb; try assumption; try lia.
  - apply wok_of; [exact G1|intros a Ia; apply in_or_app; left; exact Ia|lia].
  - apply wok_of; [exact G2|intros a Ia; apply in_or_app; right; exact Ia|lia].
  - intros v; unfold w1, w2; rewrite !word_meaning by assumption; rewrite E; reflexivity.
Qed.

(** So the decision of [names] proves every such equation. *)
Corollary ren_complete_decision e1 e2 : afrag e1 = true -> afrag e2 = true ->
  (forall aenv : list (radj T), aeden lenv [] aenv [] e1 = aeden lenv [] aenv [] e2) ->
  hn_eq_t F 0 e1 e2 = true.
Proof.
  intros H1 H2 E; unfold hn_eq_t; rewrite (proj1 afrag_aok_all e1 H1), (proj1 afrag_aok_all e2 H2); cbn [andb].
  rewrite (hn_eq_cn F Hirr Htrans); apply cn_eq_iff, ren_complete; assumption.
Qed.

End Main.

(** For the renamings of [Renaming.v]: [names] reads an atom
    [r : renaming N M] as [adj_raw r], a raw adjustment of the family
    [{K & noterm K}], which has no terms. *)
Definition noterm_empty (u : {K & RenamingBase.noterm K}) : False := match projT2 u with end.

Corollary ren_complete_noterm lenv l e1 e2 : lfacts_ok lenv l -> afrag e1 = true -> afrag e2 = true ->
  (forall aenv : list (radj {K & RenamingBase.noterm K}), aeden lenv [] aenv [] e1 = aeden lenv [] aenv [] e2) ->
  hn_eq_t (order_of l) 0 e1 e2 = true.
Proof. intros Hl; exact (ren_complete_decision noterm_empty lenv l Hl e1 e2). Qed.
