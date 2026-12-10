(** * Normalising context expressions

    Unordered contexts built from atoms, [∅] and [Γ & x ~ A], and look-ups
    in them ([vat], and so [vget] and [has]), are normalised by
    computation.  Labels are decided by the goal's facts, as for
    adjustments ([LabelDec]); entries on labels decided distinct commute
    ([ctx_cons_comm]), so the normal form keeps them sorted, and a look-up
    goes past them.

    - A context's normal form is its base (an atom, or [∅]) and its
      entries, sorted by label (the syntactic order [lexp_cmp]), those on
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

    Maps of contexts ([cmap], [Γ {{ ρ }}]) change the type of the values,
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

(** The new outermost entry, moved inwards past greater labels decided
    distinct from it: the entries end sorted, the greatest outermost. *)
Fixpoint cins (x : lexp) (a : N) (l : list (lexp * N)) : list (lexp * N) :=
  match l with
  | [] => [(x, a)]
  | (y, b) :: l' =>
      match lexp_cmp x y with
      | Lt => match ldec F x y with Some false => (y, b) :: cins x a l' | _ => (x, a) :: l end
      | _ => (x, a) :: l
      end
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
  destruct (lexp_cmp x y); try reflexivity.
  destruct (ldec F x y) as [[]|] eqn:E; try reflexivity.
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

(** Sorted: each entry's label at least those after it. *)
Fixpoint sorted (l : list (lexp * N)) : Prop :=
  match l with [] => True | p :: l' => Forall (fun q => lexp_cmp (fst p) (fst q) <> Lt) l' /\ sorted l' end.

Lemma cmp_gt a b : lexp_cmp a b = Gt -> lexp_cmp b a = Lt.
Proof. intros H; rewrite lexp_cmp_sym, H; reflexivity. Qed.

Lemma cmp_ge_trans a b c : lexp_cmp a b <> Lt -> lexp_cmp b c <> Lt -> lexp_cmp a c <> Lt.
Proof.
  intros H1 H2 H3.
  destruct (lexp_cmp a b) eqn:E1; [apply lexp_cmp_eq in E1; subst; contradiction|contradiction|].
  destruct (lexp_cmp b c) eqn:E2; [apply lexp_cmp_eq in E2; subst; congruence|contradiction|].
  pose proof (lexp_cmp_trans _ _ _ (cmp_gt _ _ E2) (cmp_gt _ _ E1)) as H.
  rewrite lexp_cmp_sym, H3 in H; discriminate.
Qed.

Definition lexp_eq_dec (a b : lexp) : {a = b} + {a <> b}.
Proof. destruct (lexp_eqb a b) eqn:E; [left; apply lexp_eqb_eq, E|right; intros H; apply lexp_eqb_eq in H; congruence]. Defined.

Section Complete.

Variables (le : list label) (F : order).
Hypothesis HF : facts_ok le F.

Local Abbreviation lab := (LabelDec.lab le).

Lemma cins_in x a l p : In p (cins F x a l) <-> In p ((x, a) :: l).
Proof.
  induction l as [|[y b] l IH]; cbn [cins]; [cbn; tauto|].
  destruct (lexp_cmp x y); [cbn; tauto| |cbn; tauto].
  destruct (ldec F x y) as [[]|]; cbn; [tauto| |tauto]; rewrite IH; cbn [In]; tauto.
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
  assert (Hge : lexp_cmp x y <> Lt -> Forall (fun q => lexp_cmp x (fst q) <> Lt) ((y, b) :: l)).
  { intros Hxy; constructor; [exact Hxy|]; rewrite Forall_forall in *; intros q Hq; exact (cmp_ge_trans _ _ _ Hxy (Hy q Hq)). }
  destruct (lexp_cmp x y) eqn:E.
  - split; [apply Hge; discriminate|cbn; auto].
  - pose proof (Hd y (or_introl eq_refl)) as Hdy.
    destruct (ldec F x y) as [[]|] eqn:E2; [| |discriminate].
    + apply (ldec_true le F HF) in E2; subst; rewrite lexp_cmp_refl in E; discriminate.
    + split; [|apply IH; [intros z Hz; apply Hd; right; exact Hz|exact Hs]].
      * rewrite Forall_forall; intros q Hq; apply cins_in in Hq as [<-|Hq]; cbn [fst].
        -- rewrite lexp_cmp_sym, E; discriminate.
        -- rewrite Forall_forall in Hy; exact (Hy q Hq).
  - split; [apply Hge; discriminate|cbn; auto].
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

Lemma sorted_ents l1 l2 : sorted l1 -> sorted l2 -> (forall x, ents x l1 = ents x l2) -> l1 = l2.
Proof.
  revert l2; induction l1 as [|[x a] l1 IH]; intros [|[y b] l2] H1 H2 He.
  - reflexivity.
  - specialize (He y); unfold ents in He; cbn [filter fst] in He; rewrite (proj2 (lexp_eqb_eq y y) eq_refl) in He; discriminate.
  - specialize (He x); unfold ents in He; cbn [filter fst] in He; rewrite (proj2 (lexp_eqb_eq x x) eq_refl) in He; discriminate.
  - destruct H1 as [Hx H1], H2 as [Hy H2].
    (* the first labels are the greatest of each list, so the same *)
    assert (Hm : forall z l w c, Forall (fun q => lexp_cmp z (fst q) <> Lt) l -> lexp_cmp z w = Lt ->
                 ents w ((z, c) :: l) = []).
    { intros z l w c Hf Hlt; unfold ents; cbn [filter fst].
      destruct (lexp_eqb z w) eqn:E; [apply lexp_eqb_eq in E; subst; rewrite lexp_cmp_refl in Hlt; discriminate|].
      apply ents_nil; intros Hin; apply in_map_iff in Hin as [[w' c'] [Ew Hin]]; cbn [fst] in Ew; subst w'.
      rewrite Forall_forall in Hf; exact (Hf _ Hin Hlt). }
    assert (Exy : x = y).
    { destruct (lexp_cmp x y) eqn:E; [apply lexp_cmp_eq, E| |].
      - pose proof (He y) as Hey; rewrite (Hm x l1 y a Hx E) in Hey; unfold ents in Hey; cbn [filter fst] in Hey;
          rewrite (proj2 (lexp_eqb_eq y y) eq_refl) in Hey; discriminate.
      - pose proof (He x) as Hex; rewrite (Hm y l2 x b Hy (cmp_gt _ _ E)) in Hex; unfold ents in Hex; cbn [filter fst] in Hex;
          rewrite (proj2 (lexp_eqb_eq x x) eq_refl) in Hex; discriminate. }
    subst y.
    pose proof (He x) as Hex; unfold ents in Hex; cbn [filter fst] in Hex; rewrite (proj2 (lexp_eqb_eq x x) eq_refl) in Hex.
    cbn [map snd] in Hex; injection Hex as <- Hex.
    f_equal; apply IH; [exact H1|exact H2|].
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
  apply sorted_ents; [exact S1|exact S2|]; intros x.
  destruct (in_dec lexp_eq_dec x L) as [Hx|Hx].
  2:{ rewrite !ents_nil; [reflexivity| |];
      intros Hin; apply in_map_iff in Hin as [p [<- Hp]]; apply Hx;
      [apply I2L, (I2 p Hp)|apply I1L, (I1 p Hp)]. }
  assert (Hxz : lab x <> z) by (intros E; apply Hz; rewrite <- E; apply in_map, Hx).
  assert (Hl1 : List.incl (map fst l1) L) by (intros y Hy; apply in_map_iff in Hy as [p [<- Hp]]; apply I1L, (I1 p Hp)).
  assert (Hl2 : List.incl (map fst l2) L) by (intros y Hy; apply in_map_iff in Hy as [p [<- Hp]]; apply I2L, (I2 p Hp)).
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
