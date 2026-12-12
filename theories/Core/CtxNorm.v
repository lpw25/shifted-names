(** * Normalising context expressions

    Unordered contexts built from atoms, [∅], [Γ & x ~ A] and [Γ & x], and look-ups
    in them ([vat], and so [vget] and [has]), are normalised by
    computation.  Labels are decided by the goal's facts, as for
    adjustments ([LabelDec]); entries on labels decided distinct commute
    ([ctx_cons_comm]), so the normal form keeps them sorted, and a look-up
    goes past them.

    - A context's normal form is its base (an atom, or [∅]) and its
      entries, sorted by label (by the order the facts give), those on
      one label kept in their order.  [cnorm_sound]: it means the same.
      [cnorm_complete]: two contexts whose labels are all decided are equal
      for every value of their atoms exactly when their normal forms are
      the same.
    - A variable's normal form is a run of shifts [vshift_free y] on a
      variable [x^i] or an atom; a shift by a label decided against [x]
      goes into the index.
    - A look-up removes the entries the variable's shifts skip (each
      shift by [y] skips one entry on [y]), then follows [x^i] down the
      entries: the value, nothing ([∅]), or a look-up stuck at an
      undecided label or at the base.  [clook_sound]; [clook_complete]:
      for variables [x^i] and decided labels, two look-ups are equal for
      every value of the atoms exactly when their results are the same.

    Maps of contexts ([cmap], [ctx_subst ρ Γ]) change the type of the values,
    so they are pushed into the entries before (by the tactic, with
    [cmap_cons] and the like), not here. *)

From Stdlib Require Import List String Bool NArith Arith Lia.
From ShiftedNames.Core Require Import Strict Label Var Indexed VMap Normalise LabelDec Context.
Import ListNotations.

(** ** Facts about variables and look-ups *)

Section Vars.

Context {M : nat}.

Lemma vshift_free_comm y z (w : var M) : vshift_free y (vshift_free z w) = vshift_free z (vshift_free y w).
Proof.
  apply var_eq; destruct w as [[[x|] i] Hw]; unfold vshift_free, shift_rvar; cbn [var_raw v_label v_index label_eqb]; [|reflexivity].
  destruct (String.eqb_spec z x) as [<-|Hz], (String.eqb_spec y z) as [<-|Hy]; cbn [andb Nat.leb v_label v_index label_eqb];
    rewrite ?String.eqb_refl; try reflexivity.
  - rewrite (proj2 (String.eqb_neq _ _) Hy); reflexivity.
  - destruct (String.eqb_spec y x) as [<-|Hx]; cbn [andb Nat.leb v_label v_index label_eqb];
      [rewrite (proj2 (String.eqb_neq _ _) Hz); reflexivity|rewrite (proj2 (String.eqb_neq _ _) Hz); reflexivity].
  - destruct (String.eqb_spec y x) as [<-|Hx]; cbn [andb Nat.leb v_label v_index label_eqb];
      rewrite ?String.eqb_refl, ?(proj2 (String.eqb_neq _ _) Hz); reflexivity.
Qed.

Lemma vshift_free_same x i : vshift_free (M := M) x (fvar x i) = fvar x (S i).
Proof. apply var_eq; unfold vshift_free, shift_rvar; cbn; rewrite String.eqb_refl; reflexivity. Qed.

Lemma vshift_free_other y x i : y <> x -> vshift_free (M := M) y (fvar x i) = fvar x i.
Proof. intros H; apply var_eq; unfold vshift_free, shift_rvar; cbn; rewrite (proj2 (String.eqb_neq _ _) H); reflexivity. Qed.

Context {D : Type} `{VDefault D} `{!VDefaultOk D}.

Lemma vat_vcons_shift (m : vmap D) y a (w : var M) : vat (vcons m y a) (vshift_free y w) = vat m w.
Proof.
  destruct w as [[[x|] i] Hw]; unfold vat, vshift_free, shift_rvar; cbn [var_raw v_label v_index label_eqb]; [|reflexivity].
  destruct (String.eqb_spec y x) as [<-|Hx]; cbn [andb Nat.leb v_label v_index]; rewrite vget_vcons.
  - rewrite String.eqb_refl; reflexivity.
  - rewrite (proj2 (String.eqb_neq _ _) Hx); reflexivity.
Qed.

Lemma vat_vcons_here (m : vmap D) x a : vat (vcons m x a) (fvar (M := M) x 0) = a.
Proof. unfold vat; cbn [var_raw fvar]; rewrite vget_vcons, String.eqb_refl; reflexivity. Qed.

Lemma vat_vcons_there (m : vmap D) x a i : vat (vcons m x a) (fvar (M := M) x (S i)) = vat m (fvar (M := M) x i).
Proof. unfold vat; cbn [var_raw fvar]; rewrite vget_vcons, String.eqb_refl; reflexivity. Qed.

Lemma vat_vcons_other (m : vmap D) y a x i : y <> x -> vat (vcons m y a) (fvar (M := M) x i) = vat m (fvar (M := M) x i).
Proof. intros Hne; unfold vat; cbn [var_raw fvar]; rewrite vget_vcons, (proj2 (String.eqb_neq _ _) Hne); reflexivity. Qed.

Lemma vat_vempty (w : var M) : vat (vempty (D := D)) w = vdef.
Proof. destruct w as [[[x|] i] Hw]; unfold vat; cbn [var_raw]; [apply vget_empty|reflexivity]. Qed.

End Vars.

(** ** Syntax and normal forms *)

(** Variables: [x^i], an atom, a shift. *)
Inductive kexp : Type := KF (x : lexp) (i : N) | KA (n : N) | KS (y : lexp) (v : kexp).

(** Contexts: an atom, [∅], an entry (its value an atom). *)
Inductive cexp : Type := CAtom (n : N) | CEmpty | CCons (c : cexp) (x : lexp) (a : N).

Inductive kcore : Type := KFc (x : lexp) (i : nat) | KAc (n : N).

(** A variable: shifts on a core. *)
Definition knf : Type := (list lexp * kcore)%type.

(** A context: its base ([None] for [∅]) and its entries, outermost
    first. *)
Definition cnf : Type := (option N * list (lexp * N))%type.

Inductive lres : Type := RSome (a : N) | RNone | RStuck (c : cnf) (v : knf).

Section Norm.

Variable F : order.

Fixpoint knorm (v : kexp) : knf :=
  match v with
  | KF x i => ([], KFc x (N.to_nat i))
  | KA n => ([], KAc n)
  | KS y v =>
      let (κ, k) := knorm v in
      match k with
      | KFc x i => match ldec F y x with Some true => (κ, KFc x (S i)) | Some false => (κ, k) | None => (y :: κ, k) end
      | KAc _ => (y :: κ, k)
      end
  end.

(** [a] known to be less than [b]. *)
Definition lord (a b : lexp) : bool :=
  match ldec F a b, lcmp F a b with Some false, Some Lt => true | _, _ => false end.

(** The new outermost entry, moved inwards past labels known greater:
    with every label decided, the entries end sorted, the greatest
    outermost. *)
Fixpoint cins (x : lexp) (a : N) (l : list (lexp * N)) : list (lexp * N) :=
  match l with
  | [] => [(x, a)]
  | (y, b) :: l' => if lord x y then (y, b) :: cins x a l' else (x, a) :: l
  end.

Fixpoint cnorm (c : cexp) : cnf :=
  match c with
  | CAtom n => (Some n, [])
  | CEmpty => (None, [])
  | CCons c x a => let (b, l) := cnorm c in (b, cins x a l)
  end.

(** The first entry on [y], all before it decided distinct from [y]: its
    value and the other entries. *)
Fixpoint cdrop (y : lexp) (l : list (lexp * N)) : option (N * list (lexp * N)) :=
  match l with
  | [] => None
  | (z, b) :: l' =>
      match ldec F y z with
      | Some true => Some (b, l')
      | Some false => match cdrop y l' with Some (a, r) => Some (a, (z, b) :: r) | None => None end
      | None => None
      end
  end.

(** Each shift by [y] skips an entry on [y], where one can be found. *)
Fixpoint kdrop (κ : list lexp) (l : list (lexp * N)) : list lexp * list (lexp * N) :=
  match κ with
  | [] => ([], l)
  | y :: κ' =>
      let (κr, l1) := kdrop κ' l in
      match cdrop y l1 with Some (_, l2) => (κr, l2) | None => (y :: κr, l1) end
  end.

(** [x^i] followed down the entries. *)
Fixpoint flook (x : lexp) (i : nat) (b : option N) (l : list (lexp * N)) : lres :=
  match l with
  | [] => match b with None => RNone | Some n => RStuck (Some n, []) ([], KFc x i) end
  | (y, a) :: l' =>
      match ldec F x y with
      | Some true => match i with 0 => RSome a | S j => flook x j b l' end
      | Some false => flook x i b l'
      | None => RStuck (b, l) ([], KFc x i)
      end
  end.

Definition clook (C : cnf) (v : knf) : lres :=
  let (b, l) := C in
  let (κ, k) := v in
  let (κ', l') := kdrop κ l in
  match κ', k with
  | [], KFc x i => flook x i b l'
  | _, _ => match b, l' with None, [] => RNone | _, _ => RStuck (b, l') (κ', k) end
  end.

End Norm.

(** ** Meaning *)

Section Den.

Context {V : Type} {M : nat}.
Variables (le : list label) (ve : list (option V)) (ce : list (ctx V)) (xe : list (var M)).

Local Abbreviation lab := (LabelDec.lab le).

Definition val (a : N) : option V := nth (N.to_nat a) ve None.

Fixpoint kden (v : kexp) : var M :=
  match v with
  | KF x i => fvar (lab x) (N.to_nat i)
  | KA n => nth (N.to_nat n) xe vdummy
  | KS y v => vshift_free (lab y) (kden v)
  end.

Definition kcden (k : kcore) : var M :=
  match k with KFc x i => fvar (lab x) i | KAc n => nth (N.to_nat n) xe vdummy end.

Fixpoint shifts (κ : list lexp) (w : var M) : var M :=
  match κ with [] => w | y :: κ' => vshift_free (lab y) (shifts κ' w) end.

Definition knden (v : knf) : var M := shifts (fst v) (kcden (snd v)).

Fixpoint cden (c : cexp) : ctx V :=
  match c with
  | CAtom n => nth (N.to_nat n) ce vempty
  | CEmpty => vempty
  | CCons c x a => vcons (cden c) (lab x) (val a)
  end.

Definition bden (b : option N) : ctx V := match b with None => vempty | Some n => nth (N.to_nat n) ce vempty end.

Fixpoint eden (b : option N) (l : list (lexp * N)) : ctx V :=
  match l with [] => bden b | (x, a) :: l' => vcons (eden b l') (lab x) (val a) end.

Definition cnden (C : cnf) : ctx V := eden (fst C) (snd C).

Definition lden' (r : lres) : option V :=
  match r with RSome a => val a | RNone => None | RStuck C v => vat (cnden C) (knden v) end.

Variable F : order.
Hypothesis HF : facts_ok le F.

Local Abbreviation ldec_eq := (LabelDec.ldec_eq le F HF).
Local Abbreviation ldec_neq := (LabelDec.ldec_neq le F HF).

Lemma shifts_comm κ y w : shifts κ (vshift_free y w) = vshift_free y (shifts κ w).
Proof. induction κ as [|z κ IH]; cbn [shifts]; [reflexivity|rewrite IH; apply vshift_free_comm]. Qed.

Theorem knorm_sound v : knden (knorm F v) = kden v.
Proof.
  induction v as [x i|n|y v IH]; [reflexivity|reflexivity|].
  cbn [knorm kden]; destruct (knorm F v) as [κ k]; unfold knden in *; cbn [fst snd] in *.
  destruct k as [x i|n]; [|cbn [fst snd shifts]; rewrite IH; reflexivity].
  destruct (ldec F y x) as [[]|] eqn:E; cbn [fst snd shifts kcden] in *; rewrite <- IH.
  - rewrite <- shifts_comm, (ldec_eq _ _ E), vshift_free_same; reflexivity.
  - rewrite <- shifts_comm, vshift_free_other by exact (ldec_neq _ _ E); reflexivity.
  - reflexivity.
Qed.

Lemma cins_sound x a b l : eden b (cins F x a l) = vcons (eden b l) (lab x) (val a).
Proof.
  induction l as [|[y c] l IH]; [reflexivity|]; cbn [cins].
  destruct (lord F x y) eqn:Eo; [|reflexivity].
  assert (E : ldec F x y = Some false) by (unfold lord in Eo; destruct (ldec F x y) as [[]|]; try discriminate; reflexivity).
  cbn [eden]; rewrite IH; apply vcons_comm, (ldec_neq _ _ E).
Qed.

Theorem cnorm_sound c : cnden (cnorm F c) = cden c.
Proof.
  induction c as [n| |c IH x a]; [reflexivity|reflexivity|].
  cbn [cnorm cden]; destruct (cnorm F c) as [b l]; unfold cnden in *; cbn [fst snd] in *.
  rewrite cins_sound, IH; reflexivity.
Qed.

Lemma cdrop_sound y b l a l' : cdrop F y l = Some (a, l') -> eden b l = vcons (eden b l') (lab y) (val a).
Proof.
  revert l'; induction l as [|[z c] l IH]; intros l' H; cbn [cdrop] in H; [discriminate|].
  destruct (ldec F y z) as [[]|] eqn:E; [| |discriminate].
  - injection H as <- <-; cbn [eden]; rewrite (ldec_eq _ _ E); reflexivity.
  - destruct (cdrop F y l) as [[a' r]|] eqn:E2; [|discriminate]; injection H as <- <-; cbn [eden].
    rewrite (IH r eq_refl); apply vcons_comm, (ldec_neq _ _ E).
Qed.

Lemma kdrop_sound κ b l κr l' : kdrop F κ l = (κr, l') -> forall w, vat (eden b l) (shifts κ w) = vat (eden b l') (shifts κr w).
Proof.
  revert κr l'; induction κ as [|y κ IH]; intros κr l' H w; cbn [kdrop] in H.
  - injection H as <- <-; reflexivity.
  - destruct (kdrop F κ l) as [κ1 l1] eqn:E1.
    cbn [shifts]; rewrite <- shifts_comm, (IH κ1 l1 eq_refl), shifts_comm.
    destruct (cdrop F y l1) as [[a l2]|] eqn:E2; injection H as <- <-; [|reflexivity].
    rewrite (cdrop_sound _ _ _ _ _ E2), vat_vcons_shift; reflexivity.
Qed.

Lemma flook_sound x i b l : lden' (flook F x i b l) = vat (eden b l) (fvar (M := M) (lab x) i).
Proof.
  revert i; induction l as [|[y a] l IH]; intros i; cbn [flook].
  - destruct b as [n|]; [reflexivity|cbn [lden' eden bden]; symmetry; exact (vat_vempty (D := option V) _)].
  - destruct (ldec F x y) as [[]|] eqn:E; cbn [eden].
    + rewrite <- (ldec_eq _ _ E); destruct i as [|j]; [rewrite vat_vcons_here; reflexivity|].
      rewrite vat_vcons_there; apply IH.
    + rewrite vat_vcons_other by exact (not_eq_sym (ldec_neq _ _ E)); apply IH.
    + reflexivity.
Qed.

Theorem clook_sound C v : lden' (clook F C v) = vat (cnden C) (knden v).
Proof.
  destruct C as [b l], v as [κ k]; unfold clook, cnden, knden; cbn [fst snd].
  destruct (kdrop F κ l) as [κ' l'] eqn:E; rewrite (kdrop_sound _ _ _ _ _ E).
  destruct κ' as [|y κ'], k as [x i|n]; cbn [shifts].
  - apply flook_sound.
  - destruct b, l'; try reflexivity; cbn [lden' eden bden]; symmetry; exact (vat_vempty (D := option V) _).
  - destruct b, l'; try reflexivity; cbn [lden' eden bden]; symmetry; exact (vat_vempty (D := option V) _).
  - destruct b, l'; try reflexivity; cbn [lden' eden bden]; symmetry; exact (vat_vempty (D := option V) _).
Qed.

(** The tactic's lemmas. *)
Lemma cnorm_eq c C : cnorm F c = C -> cden c = cnden C.
Proof. intros <-; symmetry; apply cnorm_sound. Qed.

Lemma clook_eq c v r : clook F (cnorm F c) (knorm F v) = r -> vat (cden c) (kden v) = lden' r.
Proof. intros <-; rewrite clook_sound, cnorm_sound, knorm_sound; reflexivity. Qed.

End Den.

(** ** Completeness *)

Fixpoint clabels (c : cexp) : list lexp :=
  match c with CAtom _ | CEmpty => [] | CCons c x _ => x :: clabels c end.

Fixpoint cvals (c : cexp) : list N :=
  match c with CAtom _ | CEmpty => [] | CCons c _ a => a :: cvals c end.

Fixpoint catoms (c : cexp) : list N :=
  match c with CAtom n => [n] | CEmpty => [] | CCons c _ _ => catoms c end.

Lemma nlt_trans s t u : ~ label_lt s t -> ~ label_lt t u -> ~ label_lt s u.
Proof.
  unfold label_lt, label_ltb; intros H1 H2 H3.
  destruct (is_less_than_label u t) eqn:E.
  - exact (H1 (is_less_than_label_transitive _ _ _ H3 E)).
  - assert (t = u) as <- by (apply is_less_than_label_total; [destruct (is_less_than_label t u); [contradiction|reflexivity]|exact E]).
    exact (H1 H3).
Qed.

Definition lexp_eq_dec (a b : lexp) : {a = b} + {a <> b}.
Proof. destruct (lexp_eqb a b) eqn:E; [left; apply lexp_eqb_eq, E|right; intros H; apply lexp_eqb_eq in H; congruence]. Defined.

Section Complete.

Variables (le : list label) (F : order).
Hypothesis HF : facts_ok le F.

Local Abbreviation lab := (LabelDec.lab le).

(** Sorted: each entry's label at least those after it. *)
Fixpoint sorted (l : list (lexp * N)) : Prop :=
  match l with [] => True | p :: l' => Forall (fun q => ~ label_lt (lab (fst p)) (lab (fst q))) l' /\ sorted l' end.

Lemma lden_lab a : a <> LNone -> lden le a = Some (lab a).
Proof. destruct a; [contradiction|reflexivity|reflexivity]. Qed.

Lemma ldec_some_none a b c : ldec F a b = Some c -> a <> LNone /\ b <> LNone.
Proof. unfold ldec; destruct a, b; try discriminate; split; discriminate. Qed.

Lemma lord_lt a b : lord F a b = true -> label_lt (lab a) (lab b).
Proof.
  unfold lord; destruct (ldec F a b) as [[]|] eqn:E1; try discriminate.
  destruct (lcmp F a b) as [[]|] eqn:E2; try discriminate; intros _.
  destruct (ldec_some_none _ _ _ E1) as [Ha Hb].
  apply (lcmp_sound le F HF) in E2; cbn in E2; rewrite (lden_lab a Ha), (lden_lab b Hb) in E2; exact E2.
Qed.

Lemma lord_false a b : is_some (ldec F a b) = true -> lord F a b = false -> ~ label_lt (lab a) (lab b).
Proof.
  intros Hs Ho; destruct (ldec F a b) as [[]|] eqn:E1; [| |discriminate].
  - apply (ldec_true le F HF) in E1; subst; apply label_lt_irrefl.
  - destruct (ldec_some_none _ _ _ E1) as [Ha Hb].
    unfold lord in Ho; rewrite E1 in Ho.
    assert (Hc : lcmp F a b = Some Gt).
    { unfold ldec in E1; destruct a, b; try contradiction; destruct (lcmp F _ _) as [[]|]; try discriminate; reflexivity. }
    apply (lcmp_sound le F HF) in Hc; cbn in Hc; rewrite (lden_lab a Ha), (lden_lab b Hb) in Hc.
    apply label_lt_asym, Hc.
Qed.

Lemma cins_in x a l p : In p (cins F x a l) <-> In p ((x, a) :: l).
Proof.
  induction l as [|[y b] l IH]; cbn [cins]; [cbn; tauto|].
  destruct (lord F x y); [|reflexivity]; cbn; rewrite IH; cbn [In]; tauto.
Qed.

Lemma cnorm_in c p : In p (snd (cnorm F c)) -> In (fst p) (clabels c) /\ In (snd p) (cvals c).
Proof.
  induction c as [n| |c IH x a]; cbn [cnorm clabels cvals]; [intros []|intros []|].
  destruct (cnorm F c) as [b l]; cbn [snd] in *; rewrite cins_in; intros [<-|H]; [cbn; auto|].
  destruct (IH H); cbn; auto.
Qed.

Lemma cnorm_base c n : fst (cnorm F c) = Some n -> In n (catoms c).
Proof.
  induction c as [m| |c IH x a]; cbn [cnorm catoms fst]; [intros H; injection H as <-; left; reflexivity|discriminate|].
  destruct (cnorm F c) as [b l]; exact IH.
Qed.

Lemma cins_sorted x a l :
  (forall y, In y (map fst l) -> is_some (ldec F x y) = true) -> sorted l -> sorted (cins F x a l).
Proof.
  induction l as [|[y b] l IH]; intros Hd Hs; cbn [cins]; [cbn; auto|].
  destruct Hs as [Hy Hs].
  destruct (lord F x y) eqn:E.
  - split; [|apply IH; [intros z Hz; apply Hd; right; exact Hz|exact Hs]].
    rewrite Forall_forall; intros q Hq; apply cins_in in Hq as [<-|Hq]; cbn [fst].
    + apply label_lt_asym, lord_lt, E.
    + rewrite Forall_forall in Hy; exact (Hy q Hq).
  - pose proof (lord_false x y (Hd y (or_introl eq_refl)) E) as Hxy.
    split; [|split; assumption].
    constructor; [exact Hxy|]; rewrite Forall_forall in *; intros q Hq; exact (nlt_trans _ _ _ Hxy (Hy q Hq)).
Qed.

Lemma lab_eqb_decided_eq L a b : decided F L = true -> In a L -> In b L -> lab a = lab b -> a = b.
Proof.
  intros Hd Ha Hb E; apply lexp_eqb_eq; rewrite <- (lab_eqb_decided le F HF L a b Hd Ha Hb), E; apply String.eqb_refl.
Qed.

Lemma decided_in L a b : decided F L = true -> In a L -> In b L -> is_some (ldec F a b) = true.
Proof.
  intros Hd Ha Hb; unfold decided in Hd; rewrite forallb_forall in Hd; specialize (Hd a Ha).
  rewrite forallb_forall in Hd; exact (Hd b Hb).
Qed.

Lemma cnorm_sorted c L : decided F L = true -> List.incl (clabels c) L -> sorted (snd (cnorm F c)).
Proof.
  intros Hd; induction c as [n| |c IH x a]; intros Hi; cbn [cnorm]; [exact I|exact I|].
  pose proof (cnorm_in c) as Hin; destruct (cnorm F c) as [b l]; cbn [snd] in *.
  apply cins_sorted; [|apply IH; intros y Hy; apply Hi; right; exact Hy].
  intros y Hy; apply in_map_iff in Hy as [[y' a'] [<- Hy]].
  apply (decided_in L); [exact Hd|apply Hi; left; reflexivity|apply Hi; right; apply (Hin _ Hy)].
Qed.

(** The entries on one label, outermost first. *)
Definition ents (x : lexp) (l : list (lexp * N)) : list N := map snd (filter (fun p => lexp_eqb (fst p) x) l).

Lemma ents_nil x l : ~ In x (map fst l) -> ents x l = [].
Proof.
  induction l as [|[y a] l IH]; intros Hx; [reflexivity|]; unfold ents in *; cbn [filter fst].
  destruct (lexp_eqb y x) eqn:E; [apply lexp_eqb_eq in E; subst; exfalso; apply Hx; left; reflexivity|].
  apply IH; intros H; apply Hx; right; exact H.
Qed.

Lemma sorted_ents L l1 l2 : decided F L = true -> List.incl (map fst l1) L -> List.incl (map fst l2) L ->
  sorted l1 -> sorted l2 -> (forall x, ents x l1 = ents x l2) -> l1 = l2.
Proof.
  intros Hd; revert l2; induction l1 as [|[x a] l1 IH]; intros [|[y b] l2] I1 I2 H1 H2 He.
  - reflexivity.
  - specialize (He y); unfold ents in He; cbn [filter fst] in He; rewrite (proj2 (lexp_eqb_eq y y) eq_refl) in He; discriminate.
  - specialize (He x); unfold ents in He; cbn [filter fst] in He; rewrite (proj2 (lexp_eqb_eq x x) eq_refl) in He; discriminate.
  - destruct H1 as [Hx H1], H2 as [Hy H2].
    (* the first labels are the greatest of each list, so the same *)
    assert (Hm : forall z l w c, Forall (fun q => ~ label_lt (lab z) (lab (fst q))) l -> label_lt (lab z) (lab w) ->
                 ents w ((z, c) :: l) = []).
    { intros z l w c Hf Hlt; unfold ents; cbn [filter fst].
      destruct (lexp_eqb z w) eqn:E; [apply lexp_eqb_eq in E; subst; exfalso; exact (label_lt_irrefl _ Hlt)|].
      apply ents_nil; intros Hin; apply in_map_iff in Hin as [[w' c'] [Ew Hin]]; cbn [fst] in Ew; subst w'.
      rewrite Forall_forall in Hf; exact (Hf _ Hin Hlt). }
    assert (Exy : x = y).
    { assert (Hxl : In x L) by (apply I1; left; reflexivity).
      assert (Hyl : In y L) by (apply I2; left; reflexivity).
      destruct (String.eqb_spec (lab x) (lab y)) as [E|E]; [exact (lab_eqb_decided_eq L x y Hd Hxl Hyl E)|].
      unfold label_lt, label_ltb in Hm.
      destruct (is_less_than_label (lab x) (lab y)) eqn:Lxy.
      - pose proof (He y) as Hey; rewrite (Hm x l1 y a Hx Lxy) in Hey; unfold ents in Hey; cbn [filter fst] in Hey;
          rewrite (proj2 (lexp_eqb_eq y y) eq_refl) in Hey; discriminate.
      - destruct (is_less_than_label (lab y) (lab x)) eqn:Lyx; [|exfalso; exact (E (is_less_than_label_total _ _ Lxy Lyx))].
        pose proof (He x) as Hex; rewrite (Hm y l2 x b Hy Lyx) in Hex; unfold ents in Hex; cbn [filter fst] in Hex;
          rewrite (proj2 (lexp_eqb_eq x x) eq_refl) in Hex; discriminate. }
    subst y.
    pose proof (He x) as Hex; unfold ents in Hex; cbn [filter fst] in Hex; rewrite (proj2 (lexp_eqb_eq x x) eq_refl) in Hex.
    cbn [map snd] in Hex; injection Hex as <- Hex.
    f_equal; apply IH; [intros w Hw; apply I1; right; exact Hw|intros w Hw; apply I2; right; exact Hw|exact H1|exact H2|].
    intros w; specialize (He w); unfold ents in *; cbn [filter fst] in He.
    destruct (lexp_eqb x w) eqn:E; [|exact He].
    apply lexp_eqb_eq in E; subst; exact Hex.
Qed.

(** *** A model telling normal forms apart

    Values are their atoms' numbers; the context atom [n] has one entry,
    [n], at a label [z] no entry uses. *)

Definition mV : Type := (nat + N)%type.

Lemma nth_map_seq {A} (f : nat -> A) d K n : n < K -> nth n (map f (seq 0 K)) d = f n.
Proof.
  intros H; rewrite (nth_indep _ d (f 0)) by (rewrite length_map, length_seq; exact H).
  rewrite map_nth, seq_nth by exact H; reflexivity.
Qed.

Section Model.

Variables (K : nat) (z : label).

Definition mve : list (option mV) := map (fun k => Some (inl k)) (seq 0 K).
Definition mce : list (ctx mV) := map (fun n => vcons vempty z (Some (inr (N.of_nat n)))) (seq 0 K).

Lemma mval a : N.to_nat a < K -> val mve a = Some (inl (N.to_nat a)).
Proof.
  intros H; unfold val, mve; rewrite nth_map_seq by exact H; reflexivity.
Qed.

Lemma mbase n : N.to_nat n < K -> nth (N.to_nat n) mce vempty = vcons vempty z (Some (inr n)).
Proof.
  intros H; unfold mce; rewrite nth_map_seq by exact H; rewrite N2Nat.id; reflexivity.
Qed.

Lemma vget_eden_z b l i : (forall p, In p l -> lab (fst p) <> z) -> vget (eden le mve mce b l) z i = vget (bden mce b) z i.
Proof.
  induction l as [|[y a] l IH]; intros Hl; [reflexivity|]; cbn [eden].
  rewrite vget_vcons, (proj2 (String.eqb_neq _ _) (Hl (y, a) (or_introl eq_refl) : lab y <> z)).
  apply IH; intros p Hp; apply Hl; right; exact Hp.
Qed.

Lemma vget_eden_lab L b l x i :
  decided F L = true -> List.incl (map fst l) L -> In x L -> lab x <> z ->
  (forall n, b = Some n -> N.to_nat n < K) ->
  vget (eden le mve mce b l) (lab x) i = nth i (map (val mve) (ents x l)) None.
Proof.
  intros Hd Hl Hx Hz Hb; revert i; induction l as [|[y a] l IH]; intros i; cbn [eden].
  - unfold ents; cbn; destruct b as [n|]; cbn [bden].
    + rewrite (mbase n (Hb n eq_refl)), vget_vcons, (proj2 (String.eqb_neq _ _) (not_eq_sym Hz)), vget_empty;
        destruct i; reflexivity.
    + rewrite vget_empty; destruct i; reflexivity.
  - rewrite vget_vcons; unfold ents; cbn [filter fst].
    rewrite (lab_eqb_decided le F HF L y x Hd (Hl y (or_introl eq_refl)) Hx).
    destruct (lexp_eqb y x) eqn:E.
    + apply lexp_eqb_eq in E; subst y; cbn [map snd]; destruct i as [|i]; [reflexivity|].
      cbn [nth]; apply IH; intros w Hw; apply Hl; right; exact Hw.
    + apply IH; intros w Hw; apply Hl; right; exact Hw.
Qed.

End Model.

Fixpoint nmax (l : list N) : nat := match l with [] => 0 | a :: l' => Nat.max (N.to_nat a) (nmax l') end.

Lemma nmax_le a l : In a l -> N.to_nat a <= nmax l.
Proof. induction l as [|b l IH]; cbn; [intros []|intros [<-|H]; [lia|specialize (IH H); lia]]. Qed.

Lemma nth_somes {A} (l1 l2 : list (option A)) :
  Forall (fun o => o <> None) l1 -> Forall (fun o => o <> None) l2 ->
  (forall i, nth i l1 None = nth i l2 None) -> l1 = l2.
Proof.
  revert l2; induction l1 as [|o l1 IH]; intros [|o' l2] H1 H2 H.
  - reflexivity.
  - specialize (H 0); inversion H2; cbn in H; congruence.
  - specialize (H 0); inversion H1; cbn in H; congruence.
  - inversion H1; inversion H2; f_equal; [exact (H 0)|apply IH; auto; intros i; exact (H (S i))].
Qed.

(** Two contexts whose labels are decided are equal for every value of
    their atoms (in every type of values) exactly when their normal forms
    are the same. *)
Theorem cnorm_complete c1 c2 :
  decided F (clabels c1 ++ clabels c2) = true ->
  (forall (V : Type) (ve : list (option V)) (ce : list (ctx V)), cden le ve ce c1 = cden le ve ce c2) ->
  cnorm F c1 = cnorm F c2.
Proof.
  intros Hd Heq.
  set (L := clabels c1 ++ clabels c2) in *.
  destruct (fresh_label (map lab L)) as [z Hz].
  set (K := S (nmax (cvals c1 ++ cvals c2 ++ catoms c1 ++ catoms c2))).
  specialize (Heq mV (mve K) (mce K z)).
  rewrite <- !(cnorm_sound le (mve K) (mce K z) F HF) in Heq.
  pose proof (cnorm_in c1) as I1; pose proof (cnorm_in c2) as I2.
  pose proof (cnorm_base c1) as B1; pose proof (cnorm_base c2) as B2.
  pose proof (cnorm_sorted c1 L Hd (fun y H => in_or_app _ _ _ (or_introl H))) as S1.
  pose proof (cnorm_sorted c2 L Hd (fun y H => in_or_app _ _ _ (or_intror H))) as S2.
  destruct (cnorm F c1) as [b1 l1], (cnorm F c2) as [b2 l2]; unfold cnden in Heq; cbn [fst snd] in *.
  assert (HK : forall a, In a (cvals c1 ++ cvals c2 ++ catoms c1 ++ catoms c2) -> N.to_nat a < K)
    by (intros a Ha; apply nmax_le in Ha; unfold K; lia).
  assert (Hb1 : forall n, b1 = Some n -> N.to_nat n < K).
  { intros n En; apply HK; rewrite !in_app_iff; rewrite En in B1; right; right; left; exact (B1 n eq_refl). }
  assert (Hb2 : forall n, b2 = Some n -> N.to_nat n < K).
  { intros n En; apply HK; rewrite !in_app_iff; rewrite En in B2; right; right; right; exact (B2 n eq_refl). }
  assert (Lz : forall l (c : cexp), (forall p, In p l -> In (fst p) (clabels c) /\ In (snd p) (cvals c)) ->
                 List.incl (clabels c) L -> forall p, In p l -> lab (fst p) <> z).
  { intros l c Hin Hc p Hp E; apply Hz; rewrite <- E; apply in_map, Hc, (Hin p Hp). }
  assert (I1L : List.incl (clabels c1) L) by (intros y H; apply in_or_app; left; exact H).
  assert (I2L : List.incl (clabels c2) L) by (intros y H; apply in_or_app; right; exact H).
  (* the bases, read at [z] *)
  assert (Eb : b1 = b2).
  { pose proof (f_equal (fun m => vget m z 0) Heq) as Hz0; cbn beta in Hz0.
    rewrite (vget_eden_z K z b1 l1 0 (Lz l1 c1 I1 I1L)), (vget_eden_z K z b2 l2 0 (Lz l2 c2 I2 I2L)) in Hz0.
    destruct b1 as [n1|], b2 as [n2|]; cbn [bden] in Hz0;
      rewrite ?(mbase K z n1 (Hb1 n1 eq_refl)), ?(mbase K z n2 (Hb2 n2 eq_refl)), ?vget_vcons, ?String.eqb_refl, ?vget_empty in Hz0;
      cbn in Hz0; congruence. }
  subst b2; f_equal.
  (* the entries, read label by label *)
  assert (Hl1 : List.incl (map fst l1) L) by (intros y Hy; apply in_map_iff in Hy as [p [<- Hp]]; apply I1L, (I1 p Hp)).
  assert (Hl2 : List.incl (map fst l2) L) by (intros y Hy; apply in_map_iff in Hy as [p [<- Hp]]; apply I2L, (I2 p Hp)).
  apply (sorted_ents L); [exact Hd|exact Hl1|exact Hl2|exact S1|exact S2|]; intros x.
  destruct (in_dec lexp_eq_dec x L) as [Hx|Hx].
  2:{ rewrite !ents_nil; [reflexivity| |];
      intros Hin; apply in_map_iff in Hin as [p [<- Hp]]; apply Hx;
      [apply I2L, (I2 p Hp)|apply I1L, (I1 p Hp)]. }
  assert (Hxz : lab x <> z) by (intros E; apply Hz; rewrite <- E; apply in_map, Hx).
  pose proof (fun i => f_equal (fun m => vget m (lab x) i) Heq) as Hi; cbn beta in Hi.
  setoid_rewrite (vget_eden_lab K z L b1 l1 x _ Hd Hl1 Hx Hxz Hb1) in Hi.
  setoid_rewrite (vget_eden_lab K z L b1 l2 x _ Hd Hl2 Hx Hxz Hb1) in Hi.
  (* the values are their atoms' numbers *)
  assert (V1 : forall a, In a (ents x l1) -> N.to_nat a < K).
  { intros a Ha; unfold ents in Ha; apply in_map_iff in Ha as [p [<- Hp]]; apply filter_In in Hp as [Hp _].
    apply HK, in_or_app; left; apply (I1 p Hp). }
  assert (V2 : forall a, In a (ents x l2) -> N.to_nat a < K).
  { intros a Ha; unfold ents in Ha; apply in_map_iff in Ha as [p [<- Hp]]; apply filter_In in Hp as [Hp _].
    apply HK, in_or_app; right; apply in_or_app; left; apply (I2 p Hp). }
  assert (Em : map (val (mve K)) (ents x l1) = map (val (mve K)) (ents x l2)).
  { apply nth_somes; [| |exact Hi]; apply Forall_forall; intros o Ho; apply in_map_iff in Ho as [a [<- Ha]].
    - rewrite (mval K a (V1 a Ha)); discriminate.
    - rewrite (mval K a (V2 a Ha)); discriminate. }
  clear -Em V1 V2; revert Em V1 V2; generalize (ents x l1), (ents x l2); intros e1.
  induction e1 as [|a e1 IH]; intros [|a' e2] Em V1 V2; try discriminate; [reflexivity|].
  cbn [map] in Em; injection Em as Ea Em.
  rewrite (mval K a (V1 a (or_introl eq_refl))), (mval K a' (V2 a' (or_introl eq_refl))) in Ea.
  injection Ea as Ea; apply N2Nat.inj in Ea; subst a'; f_equal.
  apply IH; [exact Em|intros b Hb; apply V1; right; exact Hb|intros b Hb; apply V2; right; exact Hb].
Qed.

(** *** Look-ups

    At [x^i], with decided labels, a look-up gives a value of an entry,
    nothing (the base is [∅]), or a look-up at [x^j] in the base atom. *)

Lemma flook_cases L x i b l :
  decided F L = true -> In x L -> List.incl (map fst l) L ->
  (exists a, flook F x i b l = RSome a /\ In a (map snd l)) \/
  (flook F x i b l = RNone /\ b = None) \/
  (exists n j, flook F x i b l = RStuck (Some n, []) ([], KFc x j) /\ b = Some n /\ j <= i).
Proof.
  intros Hd Hx; revert i; induction l as [|[y a] l IH]; intros i Hl; cbn [flook].
  - destruct b as [n|]; [right; right; exists n, i; auto|right; left; auto].
  - assert (Hl' : List.incl (map fst l) L) by (intros w Hw; apply Hl; right; exact Hw).
    pose proof (decided_in L x y Hd Hx (Hl y (or_introl eq_refl))) as Hxy.
    destruct (ldec F x y) as [[]|]; [| |discriminate].
    + destruct i as [|j]; [left; exists a; split; [reflexivity|left; reflexivity]|].
      destruct (IH j Hl') as [[a' [E H]]|[[E H]|[n [k [E [H Hk]]]]]]; rewrite E.
      * left; exists a'; split; [reflexivity|right; exact H].
      * right; left; auto.
      * right; right; exists n, k; split; [reflexivity|split; [exact H|lia]].
    + destruct (IH i Hl') as [[a' [E H]]|[[E H]|[n [k [E [H Hk]]]]]]; rewrite E.
      * left; exists a'; split; [reflexivity|right; exact H].
      * right; left; auto.
      * right; right; exists n, k; auto.
Qed.

Definition mW : Type := (nat + (N * (label * nat)))%type.

Section LModel.

Variables (K J : nat) (labs : list label).

Definition mve2 : list (option mW) := map (fun k => Some (inl k)) (seq 0 K).

Definition mbuild (n : N) : ctx mW :=
  fold_right (fun s m => vput m s (map (fun j => Some (inr (n, (s, j)))) (seq 0 J))) vempty labs.

Definition mce2 : list (ctx mW) := map (fun n => mbuild (N.of_nat n)) (seq 0 K).

Lemma mval2 a : N.to_nat a < K -> val mve2 a = Some (inl (N.to_nat a)).
Proof. intros H; unfold val, mve2; rewrite nth_map_seq by exact H; reflexivity. Qed.

Lemma vget_mbuild n s j : In s labs -> j < J -> vget (mbuild n) s j = Some (inr (n, (s, j))).
Proof.
  unfold mbuild; induction labs as [|s' l IH]; intros Hs Hj; [destruct Hs|]; cbn [fold_right].
  rewrite vget_vput; destruct (String.eqb_spec s' s) as [<-|Hne].
  - rewrite nth_map_seq by exact Hj; reflexivity.
  - apply IH; [destruct Hs as [<-|Hs]; [contradiction|exact Hs]|exact Hj].
Qed.

Lemma mbase2 n : N.to_nat n < K -> nth (N.to_nat n) mce2 vempty = mbuild n.
Proof. intros H; unfold mce2; rewrite nth_map_seq by exact H; rewrite N2Nat.id; reflexivity. Qed.

End LModel.

(** Two look-ups at variables [x^i], their labels decided, are equal for
    every value of the atoms exactly when their results are the same. *)
Theorem clook_complete c1 c2 x1 x2 (i1 i2 : N) :
  decided F (x1 :: x2 :: clabels c1 ++ clabels c2) = true ->
  (forall (V : Type) (ve : list (option V)) (ce : list (ctx V)),
     vat (cden le ve ce c1) (fvar (M := 0) (lab x1) (N.to_nat i1)) = vat (cden le ve ce c2) (fvar (M := 0) (lab x2) (N.to_nat i2))) ->
  clook F (cnorm F c1) (knorm F (KF x1 i1)) = clook F (cnorm F c2) (knorm F (KF x2 i2)).
Proof.
  intros Hd Heq.
  set (L := x1 :: x2 :: clabels c1 ++ clabels c2) in *.
  set (K := S (nmax (cvals c1 ++ cvals c2 ++ catoms c1 ++ catoms c2))).
  set (J := S (Nat.max (N.to_nat i1) (N.to_nat i2))).
  specialize (Heq mW (mve2 K) (mce2 K J (map lab L))).
  pose proof (clook_eq le (mve2 K) (mce2 K J (map lab L)) ([] : list (var 0)) F HF c1 (KF x1 i1) _ eq_refl) as C1.
  cbn [kden] in C1; rewrite C1 in Heq; clear C1.
  pose proof (clook_eq le (mve2 K) (mce2 K J (map lab L)) ([] : list (var 0)) F HF c2 (KF x2 i2) _ eq_refl) as C2.
  cbn [kden] in C2; rewrite C2 in Heq; clear C2.
  pose proof (cnorm_in c1) as I1; pose proof (cnorm_in c2) as I2.
  pose proof (cnorm_base c1) as B1; pose proof (cnorm_base c2) as B2.
  destruct (cnorm F c1) as [b1 l1], (cnorm F c2) as [b2 l2]; cbn [knorm clook kdrop fst snd] in *.
  assert (HK : forall a, In a (cvals c1 ++ cvals c2 ++ catoms c1 ++ catoms c2) -> N.to_nat a < K)
    by (intros a Ha; apply nmax_le in Ha; unfold K; lia).
  assert (Hx1 : In x1 L) by (left; reflexivity).
  assert (Hx2 : In x2 L) by (right; left; reflexivity).
  assert (Hl1 : List.incl (map fst l1) L)
    by (intros y Hy; apply in_map_iff in Hy as [p [<- Hp]]; right; right; apply in_or_app; left; apply (I1 p Hp)).
  assert (Hl2 : List.incl (map fst l2) L)
    by (intros y Hy; apply in_map_iff in Hy as [p [<- Hp]]; right; right; apply in_or_app; right; apply (I2 p Hp)).
  (* each result's value in the model *)
  assert (Hv : forall (x : lexp) (i : N) b l (c : cexp), In x L -> List.incl (map fst l) L ->
             (forall p, In p l -> In (snd p) (cvals c)) -> (forall n, b = Some n -> In n (catoms c)) ->
             (forall a, In a (cvals c) \/ In a (catoms c) -> N.to_nat a < K) -> N.to_nat i < J ->
             (exists a, flook F x (N.to_nat i) b l = RSome a /\
                lden' le (mve2 K) (mce2 K J (map lab L)) ([] : list (var 0)) (RSome a) = Some (inl (N.to_nat a))) \/
             (flook F x (N.to_nat i) b l = RNone) \/
             (exists n j, flook F x (N.to_nat i) b l = RStuck (Some n, []) ([], KFc x j) /\
                lden' le (mve2 K) (mce2 K J (map lab L)) ([] : list (var 0)) (RStuck (Some n, []) ([], KFc x j))
                = Some (inr (n, (lab x, j))))).
  { intros x i b l c Hx Hl Hc Hb HKc Hi.
    destruct (flook_cases L x (N.to_nat i) b l Hd Hx Hl) as [[a [E Ha]]|[[E _]|[n [j [E [Eb Hj]]]]]]; rewrite E.
    - left; exists a; split; [reflexivity|]; cbn [lden']; apply mval2, HKc; left.
      apply in_map_iff in Ha as [p [<- Hp]]; apply (Hc p Hp).
    - right; left; reflexivity.
    - right; right; exists n, j; split; [reflexivity|]; cbn [lden' cnden eden fst snd bden knden shifts kcden].
      rewrite mbase2 by (apply HKc; right; apply Hb, Eb).
      unfold vat; cbn [var_raw fvar]; apply vget_mbuild; [apply in_map, Hx|lia]. }
  assert (Hi1 : N.to_nat i1 < J) by (unfold J; lia).
  assert (Hi2 : N.to_nat i2 < J) by (unfold J; lia).
  assert (HK1 : forall a, In a (cvals c1) \/ In a (catoms c1) -> N.to_nat a < K)
    by (intros a [Ha|Ha]; apply HK; rewrite !in_app_iff; tauto).
  assert (HK2 : forall a, In a (cvals c2) \/ In a (catoms c2) -> N.to_nat a < K)
    by (intros a [Ha|Ha]; apply HK; rewrite !in_app_iff; tauto).
  destruct (Hv x1 i1 b1 l1 c1 Hx1 Hl1 (fun p Hp => proj2 (I1 p Hp)) (fun n En => B1 n En) HK1 Hi1)
    as [[a1 [E1 V1]]|[E1|[n1 [j1 [E1 V1]]]]];
  destruct (Hv x2 i2 b2 l2 c2 Hx2 Hl2 (fun p Hp => proj2 (I2 p Hp)) (fun n En => B2 n En) HK2 Hi2)
    as [[a2 [E2 V2]]|[E2|[n2 [j2 [E2 V2]]]]];
  rewrite E1, E2 in *; rewrite ?V1, ?V2 in Heq; cbn [lden'] in Heq; try discriminate; try reflexivity.
  - injection Heq as Ea; apply N2Nat.inj in Ea; subst; reflexivity.
  - injection Heq as -> Ex ->.
    rewrite (lab_eqb_decided_eq L x1 x2 Hd Hx1 Hx2 Ex); reflexivity.
Qed.

End Complete.

(** ** The tactic's lemmas *)

Section Tac.

Context {V : Type} {M : nat}.
Variables (le : list label) (ve : list (option V)) (ce : list (ctx V)) (xe : list (var M)) (l : list (lexp * lexp)).
Hypothesis hl : lfacts_ok le l.

Lemma ctx_norm_tac c C : cnorm (order_of l) c = C -> cden le ve ce c = cnden le ve ce C.
Proof. apply (cnorm_eq le ve ce (order_of l) (order_of_ok le l hl)). Qed.

Lemma ctx_look_tac c v r :
  clook (order_of l) (cnorm (order_of l) c) (knorm (order_of l) v) = r -> vat (cden le ve ce c) (kden le xe v) = lden' le ve ce xe r.
Proof. apply (clook_eq le ve ce xe (order_of l) (order_of_ok le l hl)). Qed.

End Tac.

Section Has.

Context {V : Type} {N : nat}.
Implicit Types (Γ : ctx V) (v : var N) (A B : V).

Lemma has_of_vat Γ v B A : vat Γ v = Some B -> B = A -> has Γ v A.
Proof. intros H <-; exact H. Qed.

Lemma has_of_vat_none Γ v A : vat Γ v = None -> False -> has Γ v A.
Proof. intros _ []. Qed.

Lemma has_of_vat_eq Γ Γ' v v' A : vat Γ v = vat Γ' v' -> has Γ' v' A -> has Γ v A.
Proof. unfold has; intros ->; exact (fun H => H). Qed.

Lemma vat_of_has Γ v B A : vat Γ v = Some B -> has Γ v A -> B = A.
Proof. unfold has; intros -> H; injection H as ->; reflexivity. Qed.

Lemma vat_of_has_none Γ v A : vat Γ v = None -> has Γ v A -> False.
Proof. unfold has; intros ->; discriminate. Qed.

Lemma vat_of_has_eq Γ Γ' v v' A : vat Γ v = vat Γ' v' -> has Γ v A -> has Γ' v' A.
Proof. unfold has; intros ->; exact (fun H => H). Qed.

End Has.

(** ** The tactic

    [ctx_pass] works on the context expressions and look-ups of the goal
    where contexts are (arguments of propositions, not inside terms):
    maps are pushed into the entries ([cmap_cons], [ctx_subst_cons], …,
    fused by [cmap_cmap] and [ctx_subst_comp], [cmap_id] dropped); then
    each context is put in normal form and each look-up made, all read
    with one table of labels and one proof of the facts, and rewritten
    together.  [has_goal] and [has_hyp] take a look-up [has Γ v A] at the
    top of the goal or of a hypothesis to [B = A], [False], or a look-up in
    less. *)

From ShiftedNames.Core Require Import Adjustment NamesLaws.
From Ltac2 Require Import Ltac2.
From ShiftedNames.Core Require Names.
Set Default Proof Mode "Classic".

Ltac2 Type ch := { c_cons : constr; c_skip : constr; c_empty : constr; c_map : constr; c_subst : constr; c_vat : constr;
                   c_vget : constr; c_has : constr; c_fvar : constr; c_shift : constr; c_option : constr }.

Ltac2 mk_ch () : ch := {
  c_cons := constr:(@ctx_cons); c_skip := constr:(@ctx_skip); c_empty := constr:(@ctx_empty); c_map := constr:(@cmap); c_subst := constr:(@ctx_subst);
  c_vat := constr:(@vat); c_vget := constr:(@vget); c_has := constr:(@has); c_fvar := constr:(@fvar);
  c_shift := constr:(@vshift_free); c_option := constr:(@option) }.

Ltac2 is_app (f : constr) (h : constr) (a : constr array) (n : int) : bool :=
  if Constr.equal f h then Int.equal (Array.length a) n else false.

(** [ctx v], its instance written out ([ '(ctx $v) ] would leave it to be
    found, as a goal). *)
Ltac2 ctx_ty (v : constr) : constr := '(@vmap (option $v) (@option_vdefault $v)).

Ltac2 rel1 () : constr := Constr.Unsafe.make (Constr.Unsafe.Rel 1).

Ltac2 lam1 (ty : constr) (b : constr) : constr :=
  Constr.Unsafe.make (Constr.Unsafe.Lambda (Constr.Binder.unsafe_make None Constr.Binder.Relevant ty) b).

(** [g a], reduced when [g] is a [fun]. *)
Ltac2 beta (g : constr) (a : constr) : constr :=
  match Constr.Unsafe.kind g with
  | Constr.Unsafe.Lambda _ b => Constr.Unsafe.substnl [a] 0 b
  | _ => Names.app g [a]
  end.

(** [fun A => f A] as [f]. *)
Ltac2 eta (ty : constr) (b : constr) : constr :=
  match Constr.Unsafe.kind b with
  | Constr.Unsafe.App f a =>
      let n := Array.length a in
      let last := Array.get a (Int.sub n 1) in
      let is_rel1 := match Constr.Unsafe.kind last with Constr.Unsafe.Rel 1 => true | _ => false end in
      let g := if Int.equal n 1 then f else Constr.Unsafe.make (Constr.Unsafe.App f (Array.sub a 0 (Int.sub n 1))) in
      if (if is_rel1 then Constr.Unsafe.noccurn 1 g else false) then Constr.Unsafe.liftn (-1) 1 g else lam1 ty b
  | _ => lam1 ty b
  end.

Ltac2 eta_fun (g : constr) : constr :=
  match Constr.Unsafe.kind g with
  | Constr.Unsafe.Lambda bd b => eta (Constr.Binder.type bd) b
  | _ => g
  end.

(** [fun A => g (h A)], reduced. *)
Ltac2 compose_fun (ty : constr) (g : constr) (h : constr) : constr :=
  eta ty (beta (Constr.Unsafe.liftn 1 1 g) (beta (Constr.Unsafe.liftn 1 1 h) (rel1 ()))).

Ltac2 is_id_fun (g : constr) : bool :=
  match Constr.Unsafe.kind g with
  | Constr.Unsafe.Lambda _ b => match Constr.Unsafe.kind b with Constr.Unsafe.Rel 1 => true | _ => false end
  | _ => false
  end.

Ltac2 trans (p : constr option) (q : constr option) : constr option :=
  match p, q with
  | None, _ => q
  | _, None => p
  | Some p, Some q => Some '(eq_trans $p $q)
  end.

(** [p : Γ = Γ'] under [k], the rest of the expression around the hole. *)
Ltac2 congr (k : constr) (p : constr option) : constr option :=
  match p with None => None | Some p => Some '(f_equal $k $p) end.

(** *** Pushing maps into the entries

    [push c] is [(c', p)], [p : c = c'] when they differ. *)
Ltac2 rec push (h : ch) (c : constr) : constr * constr option :=
  let (f, a) := Names.split_app c in
  if is_app f (h.(c_cons)) a 4 then
    let (g', p) := push h (Array.get a 1) in
    match p with
    | None => (c, None)
    | Some _ =>
        let (v, y, x) := (Array.get a 0, Array.get a 2, Array.get a 3) in
        let ty := Constr.type c in
        (Names.app f [v; g'; y; x], congr (lam1 ty (Names.app f [v; rel1 (); y; x])) p)
    end
  else if is_app f (h.(c_skip)) a 3 then
    let (g', p) := push h (Array.get a 1) in
    match p with
    | None => (c, None)
    | Some _ =>
        let (v, y) := (Array.get a 0, Array.get a 2) in
        let ty := Constr.type c in
        (Names.app f [v; g'; y], congr (lam1 ty (Names.app f [v; rel1 (); y])) p)
    end
  else if is_app f (h.(c_map)) a 4 then
    let (v, w, g, gam) := (Array.get a 0, Array.get a 1, Array.get a 2, Array.get a 3) in
    let (g', p) := push h gam in
    let (r, q) := mapc h v w g g' in
    let ty := Constr.type gam in
    (r, trans (congr (lam1 ty (Names.app f [v; w; g; rel1 ()])) p) q)
  else if is_app f (h.(c_subst)) a 7 then
    let gam := Array.get a 6 in
    let (g', p) := push h gam in
    let (r, q) := substc h f a g' in
    let ty := Constr.type gam in
    let k := lam1 ty (Names.app f (List.append (List.firstn 6 (Array.to_list a)) [rel1 ()])) in
    (r, trans (congr k p) q)
  else (c, None)

(** [cmap g c], [c] pushed. *)
with mapc (h : ch) (v : constr) (w : constr) (g : constr) (c : constr) : constr * constr option :=
  let (f, a) := Names.split_app c in
  if is_app f (h.(c_cons)) a 4 then
    let (c0, y, x) := (Array.get a 1, Array.get a 2, Array.get a 3) in
    let (r0, q0) := mapc h v w g c0 in
    let tw := (ctx_ty w) in
    let gx := beta g x in
    (Names.app f [w; r0; y; gx],
     trans (Some '(cmap_cons $g $c0 $y $x)) (congr (lam1 tw (Names.app f [w; rel1 (); y; gx])) q0))
  else if is_app f (h.(c_skip)) a 3 then
    let (c0, y) := (Array.get a 1, Array.get a 2) in
    let (r0, q0) := mapc h v w g c0 in
    let tw := (ctx_ty w) in
    (Names.app f [w; r0; y],
     trans (Some '(cmap_skip $g $c0 $y)) (congr (lam1 tw (Names.app f [w; rel1 (); y])) q0))
  else if is_app f (h.(c_empty)) a 1 then (Names.app f [w], Some '(cmap_empty (V := $v) $g))
  else if is_app f (h.(c_map)) a 4 then
    let (u, h0, d) := (Array.get a 0, Array.get a 2, Array.get a 3) in
    let k := compose_fun u g h0 in
    let p := '(cmap_cmap $h0 $g $d) in
    if is_id_fun k then (d, Some '(eq_trans $p (cmap_id $d)))
    else (Names.app (h.(c_map)) [u; w; k; d], Some p)
  else if is_app f (h.(c_subst)) a 7 then
    let (d, rho) := (Array.get a 6, Array.get a 5) in
    let h0 := '(subst $rho) in
    let un := lazy_match! Constr.type h0 with ?u -> _ => u end in
    let k := compose_fun un g h0 in
    let p := '(cmap_cmap $h0 $g $d) in
    if is_id_fun k then (d, Some '(eq_trans $p (cmap_id $d)))
    else (Names.app (h.(c_map)) [un; w; k; d], Some p)
  else if is_id_fun g then (c, Some '(cmap_id $c))
  else (Names.app (h.(c_map)) [v; w; eta_fun g; c], None)

(** [ctx_subst ρ c], [c] pushed; [f a] the substitution as written. *)
with substc (h : ch) (f0 : constr) (a0 : constr array) (c : constr) : constr * constr option :=
  let rho := Array.get a0 5 in
  let at_ c' := Names.app f0 (List.append (List.firstn 6 (Array.to_list a0)) [c']) in
  let (f, a) := Names.split_app c in
  if is_app f (h.(c_cons)) a 4 then
    let (c1, y, x) := (Array.get a 1, Array.get a 2, Array.get a 3) in
    let (r1, q1) := substc h f0 a0 c1 in
    let sx := '(subst $rho $x) in
    let w := Constr.type sx in
    (Names.app f [w; r1; y; sx],
     trans (Some '(ctx_subst_cons $rho $c1 $y $x)) (congr (lam1 (ctx_ty w) (Names.app f [w; rel1 (); y; sx])) q1))
  else if is_app f (h.(c_skip)) a 3 then
    let (c1, y) := (Array.get a 1, Array.get a 2) in
    let (r1, q1) := substc h f0 a0 c1 in
    let w := Constr.type '(subst $rho) in
    let wn := lazy_match! w with _ -> ?w => w end in
    (Names.app f [wn; r1; y],
     trans (Some '(ctx_subst_skip $rho $c1 $y)) (congr (lam1 (ctx_ty wn) (Names.app f [wn; rel1 (); y])) q1))
  else if is_app f (h.(c_empty)) a 1 then
    let w := Constr.type '(subst $rho) in
    let wn := lazy_match! w with _ -> ?w => w end in
    (Names.app f [wn], Some '(ctx_subst_empty $rho))
  else if is_app f (h.(c_subst)) a 7 then
    let (tau, d) := (Array.get a 5, Array.get a 6) in
    let r := '(ctx_subst (compose $rho $tau) $d) in
    (r, Some '(ctx_subst_comp $rho $tau $d))
  else if is_app f (h.(c_map)) a 4 then
    let (u, h0, d) := (Array.get a 0, Array.get a 2, Array.get a 3) in
    let g := '(subst $rho) in
    let k := compose_fun u g h0 in
    let w := lazy_match! Constr.type g with _ -> ?w => w end in
    (Names.app (h.(c_map)) [u; w; k; d], Some '(cmap_cmap $h0 $g $d))
  else (at_ c, None).

(** *** Reading the goal *)

(** A context expression or look-up of the goal: as written, with its
    context pushed ([pctx], [ppf]), and the tables of its atoms. *)
Ltac2 Type cand := {
  orig : constr; look : int;                    (* 0: a context; 1: [vat]; 2: [vget] *)
  oargs : constr array; vty : constr; pctx : constr; ppf : constr option;
  vt : Names.tbl; ct : Names.tbl; xt : Names.tbl; mutable ce : constr; mutable ke : constr }.

Ltac2 lets_of () : ident FSet.t :=
  List.fold_left (fun acc (id, b, _) => match b with Some _ => FSet.add id acc | None => acc end)
    (FSet.empty FSet.Tags.ident_tag) (Control.hyps ()).

Ltac2 rec reify_c (h : ch) (s : Names.st) (ls : ident FSet.t) (k : cand) (c : constr) : constr :=
  let (f, a) := Names.split_app c in
  if is_app f (h.(c_cons)) a 4 then
    Names.app constr:(CCons) [reify_c h s ls k (Array.get a 1); Names.reify_lab s (Array.get a 2);
                              Names.n_lit (Names.tbl_add ls (k.(vt)) (Names.app constr:(@Some) [Array.get a 0; Array.get a 3]))]
  else if is_app f (h.(c_skip)) a 3 then
    Names.app constr:(CCons) [reify_c h s ls k (Array.get a 1); Names.reify_lab s (Array.get a 2);
                              Names.n_lit (Names.tbl_add ls (k.(vt)) (Names.app constr:(@None) [Array.get a 0]))]
  else if is_app f (h.(c_empty)) a 1 then constr:(CEmpty)
  else Names.app constr:(CAtom) [Names.n_lit (Names.tbl_add ls (k.(ct)) c)].

Ltac2 rec reify_k (h : ch) (s : Names.st) (ls : ident FSet.t) (k : cand) (v : constr) : constr :=
  let (f, a) := Names.split_app v in
  if (if is_app f (h.(c_fvar)) a 3 then Names.is_nat_lit (Array.get a 2) else false) then
    Names.app constr:(KF) [Names.reify_lab s (Array.get a 1); Names.n_lit (Names.int_of_nat (Array.get a 2))]
  else if is_app f (h.(c_shift)) a 3 then
    Names.app constr:(KS) [Names.reify_lab s (Array.get a 1); reify_k h s ls k (Array.get a 2)]
  else Names.app constr:(KA) [Names.n_lit (Names.tbl_add ls (k.(xt)) v)].

(** The number of entries over the base. *)
Ltac2 rec entries (h : ch) (c : constr) : int :=
  let (f, a) := Names.split_app c in
  if is_app f (h.(c_cons)) a 4 then Int.add 1 (entries h (Array.get a 1))
  else if is_app f (h.(c_skip)) a 3 then Int.add 1 (entries h (Array.get a 1)) else 0.

(** *** Reading results back *)

Ltac2 rb_lab (labs : constr array) (x : constr) : constr :=
  let (f, a) := Names.split_app x in
  if Constr.equal f constr:(LCon) then Array.get a 0
  else if Constr.equal f constr:(LAtom) then Array.get labs (Names.int_of_n (Array.get a 0))
  else constr:(EmptyString).

Ltac2 rec list_items (l : constr) : constr list :=
  let (f, a) := Names.split_app l in
  if Constr.equal f constr:(@cons) then Array.get a 1 :: list_items (Array.get a 2) else [].

Ltac2 snd2 (p : constr) : constr * constr := let (_, a) := Names.split_app p in (Array.get a 2, Array.get a 3).

Ltac2 item (t : Names.tbl) (n : constr) : constr := List.nth (List.rev (t.(Names.items))) (Names.int_of_n n).

Ltac2 rb_cnf (h : ch) (labs : constr array) (k : cand) (cn : constr) : constr :=
  let (b, l) := snd2 cn in
  let (bf, ba) := Names.split_app b in
  let base := if Constr.equal bf constr:(@Some) then item (k.(ct)) (Array.get ba 1) else Names.app (h.(c_empty)) [k.(vty)] in
  List.fold_right (fun p acc => let (x, a) := snd2 p in
                     let (vf, va) := Names.split_app (item (k.(vt)) a) in
                     if Constr.equal vf constr:(@Some) then Names.app (h.(c_cons)) [k.(vty); acc; rb_lab labs x; Array.get va 1]
                     else Names.app (h.(c_skip)) [k.(vty); acc; rb_lab labs x]) (list_items l) base.

Ltac2 rb_knf (h : ch) (labs : constr array) (k : cand) (m : constr) (kn : constr) : constr :=
  let (ks, core) := snd2 kn in
  let (cf, ca) := Names.split_app core in
  let base := if Constr.equal cf constr:(KFc) then Names.app (h.(c_fvar)) [m; rb_lab labs (Array.get ca 0); Array.get ca 1]
              else item (k.(xt)) (Array.get ca 0) in
  List.fold_right (fun y acc => Names.app (h.(c_shift)) [m; rb_lab labs y; acc]) (list_items ks) base.

(** A look-up's result; [a] the arguments of the look-up as written. *)
Ltac2 rb_lres (h : ch) (labs : constr array) (k : cand) (r : constr) : constr :=
  let (f, a) := Names.split_app r in
  let oa := k.(oargs) in
  if Constr.equal f constr:(RSome) then item (k.(vt)) (Array.get a 0)
  else if Constr.equal f constr:(RNone) then Names.app constr:(@None) [k.(vty)]
  else
    let (c, kn) := (Array.get a 0, Array.get a 1) in
    let g := rb_cnf h labs k c in
    let (ks, core) := snd2 kn in
    let (cf, ca) := Names.split_app core in
    if (if Int.equal (k.(look)) 2 then (if Constr.equal cf constr:(KFc) then Int.equal (List.length (list_items ks)) 0 else false) else false)
    then Names.app (h.(c_vget)) [Array.get oa 0; Array.get oa 1; g; rb_lab labs (Array.get ca 0); Array.get ca 1]
    else
      let m := if Int.equal (k.(look)) 2 then constr:(0) else Array.get oa 2 in
      Names.app (h.(c_vat)) [Array.get oa 0; Array.get oa 1; m; g; rb_knf h labs k m kn].

(** *** Candidates *)

Ltac2 cast (p : constr) (ty : constr) : constr := Constr.Unsafe.make (Constr.Unsafe.Cast p Constr.Cast.default ty).

Ltac2 eq_ty (ty : constr) (x : constr) (y : constr) : constr := Names.app constr:(@eq) [ty; x; y].

(** The [V] of [ctx V]. *)
Ltac2 val_ty (h : ch) (cty : constr) : constr option :=
  let (_, a) := Names.split_app cty in
  if Int.equal (Array.length a) 0 then None else
  let (f, b) := Names.split_app (Array.get a 0) in
  if is_app f (h.(c_option)) b 1 then Some (Array.get b 0) else None.

Ltac2 new_cand (x : constr) (look : int) (oa : constr array) (vty : constr) (c : constr) (p : constr option) : cand :=
  { orig := x; look := look; oargs := oa; vty := vty; pctx := c; ppf := p;
    vt := Names.new_tbl (); ct := Names.new_tbl (); xt := Names.new_tbl (); ce := constr:(I); ke := constr:(I) }.

Ltac2 rec has_shift (h : ch) (v : constr) : bool :=
  let (f, a) := Names.split_app v in if is_app f (h.(c_shift)) a 3 then true else false.

(** [x] as a candidate: a context with maps to push or entries to sort, or
    a look-up past an entry or a shift. *)
Ltac2 cand_of (h : ch) (x : constr) : cand option :=
  let (f, a) := Names.split_app x in
  if (if is_app f (h.(c_cons)) a 4 then true else if is_app f (h.(c_skip)) a 3 then true
      else if is_app f (h.(c_map)) a 4 then true else is_app f (h.(c_subst)) a 7) then
    let (c, p) := push h x in
    let n := entries h c in
    match p with
    | None => if Int.lt n 2 then None else
              match val_ty h (Constr.type x) with Some v => Some (new_cand x 0 a v c p) | None => None end
    | Some _ => match val_ty h (Constr.type x) with Some v => Some (new_cand x 0 a v c p) | None => None end
    end
  else if (if is_app f (h.(c_vat)) a 5 then true else is_app f (h.(c_vget)) a 5) then
    let look := if Constr.equal f (h.(c_vat)) then 1 else 2 in
    let (df, da) := Names.split_app (Array.get a 0) in
    if is_app df (h.(c_option)) da 1 then
      let g := Array.get a (if Int.equal look 1 then 3 else 2) in
      let (c, p) := push h g in
      let worth := match p with Some _ => true | None =>
                     if Int.lt 0 (entries h c) then true else if Int.equal look 1 then has_shift h (Array.get a 4) else false end in
      if worth then Some (new_cand x look a (Array.get da 0) c p) else None
    else None
  else None.

(** The candidates where contexts are: arguments of propositions, along
    connectives, quantifiers and implications, not inside terms. *)
Ltac2 collect_with (cand_of : constr -> 'a option) (key : 'a -> constr) (g : constr) : 'a list :=
  let acc := { contents := [] } in
  let add k := if List.exist (fun k' => Constr.equal (key k') (key k)) (acc.(contents)) then ()
               else acc.(contents) := k :: acc.(contents) in
  let rec if_prop x :=
    (* a defined or assumed proposition ([crel …], [P Γ]): by its type, when closed *)
    if Constr.Unsafe.is_closed x then (if Constr.equal (Constr.type x) constr:(Prop) then prop x else ()) else ()
  with prop c :=
    match Constr.Unsafe.kind c with
    | Constr.Unsafe.Prod bd b => prop (Constr.Binder.type bd); prop b
    | Constr.Unsafe.Lambda _ b => prop b
    | Constr.Unsafe.App _ a => Array.iter arg a
    | _ => ()
    end
  with arg x :=
    match (if Constr.Unsafe.is_closed x then cand_of x else None) with
    | Some k => add k
    | None =>
        match Constr.Unsafe.kind x with
        | Constr.Unsafe.Prod _ _ => prop x
        | Constr.Unsafe.Lambda _ _ => prop x
        | Constr.Unsafe.App f _ =>
            (match Constr.Unsafe.kind f with
             | Constr.Unsafe.Ind _ _ => prop x
             | Constr.Unsafe.Constant _ _ => if_prop x
             | Constr.Unsafe.Var _ => if_prop x
             | _ => ()
             end)
        | _ => ()
        end
    end in
  prop g;
  List.rev (acc.(contents)).

Ltac2 collect (h : ch) (g : constr) : cand list := collect_with (cand_of h) (fun k => k.(orig)) g.

(** *** Normalising *)

Ltac2 Type tenv := { t_labs : constr array; t_le : constr; t_l : constr; t_hl : constr }.

Ltac2 finish (s : Names.st) : tenv :=
  let fs := Names.collect_facts s in
  let labs := List.rev ((s.(Names.labs)).(Names.items)) in
  let le := Names.list_of constr:(label) labs in
  let lty := constr:((lexp * lexp)%type) in
  let pair := constr:(@pair lexp lexp) in
  let l := Names.list_of lty (List.map (fun (x, y, _) => Names.app pair [x; y]) fs) in
  let pr := '(fun pr : lexp * lexp => let '(x, y) := pr in olabel_lt (lden $le x) (lden $le y)) in
  let hl := Names.forall_proof lty pr (List.map (fun (x, y, _) => Names.app pair [x; y]) fs) (List.map (fun (_, _, id) => Control.hyp id) fs) in
  { t_labs := Array.of_list labs; t_le := le; t_l := l; t_hl := hl }.

Ltac2 reify (h : ch) (s : Names.st) (ls : ident FSet.t) (k : cand) : unit :=
  let n := entries h (k.(pctx)) in
  (if Bool.and (Int.equal (k.(look)) 0) (Int.lt n 2) then () else k.(ce) := reify_c h s ls k (k.(pctx)));
  let oa := k.(oargs) in
  if Int.equal (k.(look)) 1 then k.(ke) := reify_k h s ls k (Array.get oa 4)
  else if Int.equal (k.(look)) 2 then
    k.(ke) := reify_k h s ls k (Names.app (h.(c_fvar)) [constr:(0); Array.get oa 3; Array.get oa 4])
  else ().

Ltac2 items_of (t : Names.tbl) : constr list := List.rev (t.(Names.items)).

(** [(x, y, p)], [p : x = y], when [x] changes. *)
Ltac2 norm_one (h : ch) (e : tenv) (k : cand) : (constr * constr * constr) option :=
  let (le, l, hl, labs) := (e.(t_le), e.(t_l), e.(t_hl), e.(t_labs)) in
  let v := k.(vty) in
  let x := k.(orig) in
  let ve () := Names.list_of '(option $v) (items_of (k.(vt))) in
  let cel () := Names.list_of (ctx_ty v) (items_of (k.(ct))) in
  if Int.equal (k.(look)) 0 then
    let cty := Constr.type x in
    if Int.lt (entries h (k.(pctx))) 2 then
      match k.(ppf) with Some p => Some (x, k.(pctx), cast p (eq_ty cty x (k.(pctx)))) | None => None end
    else
      let c := k.(ce) in
      let call := '(cnorm (order_of $l) $c) in
      let cn := Std.eval_vm None call in
      let rhs := rb_cnf h labs k cn in
      if Constr.equal rhs x then None else
      let pf := Names.vm_eq constr:(cnf) call cn in
      let (ve, cel) := (ve (), cel ()) in
      let p2 := cast '(ctx_norm_tac $le $ve $cel $l $hl $c $cn $pf) (eq_ty cty (k.(pctx)) rhs) in
      match trans (k.(ppf)) (Some p2) with Some p => Some (x, rhs, cast p (eq_ty cty x rhs)) | None => None end
  else
    let oa := k.(oargs) in
    let (d, c, kk) := (Array.get oa 0, k.(ce), k.(ke)) in
    let m := if Int.equal (k.(look)) 1 then Array.get oa 2 else constr:(0) in
    let call := '(clook (order_of $l) (cnorm (order_of $l) $c) (knorm (order_of $l) $kk)) in
    let r := Std.eval_vm None call in
    let rhs := rb_lres h labs k r in
    if Constr.equal rhs x then None else
    let pf := Names.vm_eq constr:(lres) call r in
    let (ve, cel) := (ve (), cel ()) in
    let xel := Names.list_of '(var $m) (items_of (k.(xt))) in
    let at_ g := if Int.equal (k.(look)) 1 then Names.app (h.(c_vat)) [d; Array.get oa 1; m; g; Array.get oa 4]
                 else Names.app (h.(c_vget)) [d; Array.get oa 1; g; Array.get oa 3; Array.get oa 4] in
    let p2 := cast '(ctx_look_tac (M := $m) $le $ve $cel $xel $l $hl $c $kk $r $pf) (eq_ty d (at_ (k.(pctx))) rhs) in
    let cty := Constr.type (k.(pctx)) in
    let p1 := congr (lam1 cty (at_ (rel1 ()))) (k.(ppf)) in
    match trans p1 (Some p2) with Some p => Some (x, rhs, cast p (eq_ty d x rhs)) | None => None end.

(** The pass on the candidates [cs] found: whether there were any. *)
Ltac2 ctx_run (h : ch) (cs : cand list) : bool :=
  match cs with
  | [] => false
  | _ =>
      let s := Names.new_st () in
      let ls := lets_of () in
      List.iter (reify h s ls) cs;
      let e := finish s in
      let eqs := List.fold_right (fun k acc => match norm_one h e k with Some q => q :: acc | None => acc end) cs [] in
      Names.rewrite_many eqs;
      true
  end.

(** The pass: whether the goal had contexts. *)
Ltac2 ctx_pass () : bool :=
  let h := mk_ch () in
  ctx_run h (collect h (Names.goal_now ())).

(** *** Look-ups at the top *)

(** The look-up [vat g x] normalised: its result and proof. *)
Ltac2 look_at (d : constr) (inst : constr) (n : constr) (g : constr) (x : constr) : (constr * constr) option :=
  let h := mk_ch () in
  let t := Names.app (h.(c_vat)) [d; inst; n; g; x] in
  let (df, da) := Names.split_app d in
  if is_app df (h.(c_option)) da 1 then
    let (c, p) := push h g in
    let k := new_cand t 1 [|d; inst; n; g; x|] (Array.get da 0) c p in
    let s := Names.new_st () in
    reify h s (lets_of ()) k;
    let e := finish s in
    match norm_one h e k with Some (_, r, pf) => Some (r, pf) | None => None end
  else None.

Ltac2 has_goal () : unit :=
  lazy_match! goal with
  | [ |- @has ?v ?n ?g ?x ?a ] =>
      let d := '(option $v) in
      let inst := '(@option_vdefault $v) in
      match look_at d inst n g x with
      | Some (r, pf) =>
          let h := mk_ch () in
          let (f, ra) := Names.split_app r in
          if Constr.equal f constr:(@Some) then
            let b := Array.get ra 1 in
            refine '(has_of_vat $g $x $b $a $pf _);
            (* the entry found, [b], is the only answer: an evar in [a] is
               filled from it *)
            (if Constr.equal b a then Control.enter (fun () => exact eq_refl)
             else if Constr.has_evar a then Control.enter (fun () => try (exact eq_refl))
             else ())
          else if Constr.equal f constr:(@None) then refine '(has_of_vat_none $g $x $a $pf _)
          else
            let (_, va) := Names.split_app r in
            if is_app f (h.(c_vat)) va 5 then
              let (g', x') := (Array.get va 3, Array.get va 4) in
              refine '(has_of_vat_eq $g $g' $x $x' $a $pf _)
            else ()
      | None => ()
      end
  | [ |- _ ] => ()
  end.

Ltac2 has_hyp (id : ident) : unit :=
  let hy := Control.hyp id in
  lazy_match! Constr.type hy with
  | @has ?v ?n ?g ?x ?a =>
      let d := '(option $v) in
      let inst := '(@option_vdefault $v) in
      match look_at d inst n g x with
      | Some (r, pf) =>
          let h := mk_ch () in
          let (f, ra) := Names.split_app r in
          let replace q :=
            let id' := Fresh.in_goal id in
            Std.assert (Std.AssertValue id' q);
            Std.clear [id]; Std.rename [(id', id)] in
          if Constr.equal f constr:(@Some) then
            let b := Array.get ra 1 in replace '(vat_of_has $g $x $b $a $pf $hy)
          else if Constr.equal f constr:(@None) then exact (False_ind _ (vat_of_has_none $g $x $a $pf $hy))
          else
            let (_, va) := Names.split_app r in
            if is_app f (h.(c_vat)) va 5 then
              let (g', x') := (Array.get va 3, Array.get va 4) in
              replace '(vat_of_has_eq $g $g' $x $x' $a $pf $hy)
            else ()
      | None => ()
      end
  | _ => ()
  end.
