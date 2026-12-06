(** * Unordered finite maps on variables

    [vmap D] maps every named variable [x⁽ⁱ⁾] to a [D], equal to a default
    [vdef] almost everywhere.  It is the structure under unordered contexts
    ([D := option V], default [None]) and usage vectors ([D] a semiring,
    default [0]).  Only named variables have entries: contexts bind
    labelled variables only.

    Each label holds the sequence of its entries, innermost first, in a
    skew-binary sequence (Skew.v: O(1) cons, O(log n) indexing), stored in
    a trie keyed by labels' keys.  A sequence may hold defaults (a hole at
    [x⁰] after a weakening, say) but never ends in one, and no empty
    sequence is stored.  These conditions are checked by a boolean whose
    proof is in [SProp], so two maps are equal exactly when they agree at
    every variable ([vmap_ext]). *)

From Stdlib Require Import List String Bool StrictProp Arith Lia PArith.
From ShiftedNames.Core Require Import Strict Trie Counts Based Skew Label Var Indexed.
Import ListNotations.

(** ** Defaults *)

Class VDefault (D : Type) : Type := {
  vdef : D;
  vdefb : D -> bool }.

Class VDefaultOk (D : Type) `{VDefault D} : Prop := {
  vdefb_spec : forall x, vdefb x = true <-> x = vdef }.

#[global] Instance option_vdefault {V} : VDefault (option V) :=
  {| vdef := None; vdefb := fun o => match o with None => true | Some _ => false end |}.

#[global] Instance option_vdefault_ok {V} : VDefaultOk (option V).
Proof. constructor; intros [x|]; cbn; split; congruence. Qed.

(** ** Plain elements of skew sequences

    Skew sequences carry count maps for elements that use variables;
    the entries of a map use none, so every count is [cnone] and moving
    between bases does nothing. *)

Section Plain.

Context {D : Type}.

Definition plain_based : Based D :=
  {| uses := fun _ => cnone; shift := fun _ x => x; unshift := fun _ x => x |}.

Lemma plain_based_laws : @BasedLaws D plain_based.
Proof.
  constructor; cbn; intros; rewrite ?cget_cnone; reflexivity.
Qed.

End Plain.

Section VMap.

Context {D : Type} `{VDefault D} `{!VDefaultOk D}.

#[local] Instance plain_based_i : Based D := plain_based.
#[local] Instance plain_based_laws_i : BasedLaws D := plain_based_laws.

Lemma vdefb_def : vdefb vdef = true.
Proof. apply vdefb_spec; reflexivity. Qed.

Lemma vdefb_false x : vdefb x = false <-> x <> vdef.
Proof. rewrite <- vdefb_spec; destruct (vdefb x); split; congruence. Qed.

(** ** Trimmed lists *)

(** A list that does not end in a default. *)
Fixpoint trimmed (l : list D) : bool :=
  match l with
  | [] => true
  | [a] => negb (vdefb a)
  | _ :: l => trimmed l
  end.

(** [l] without its trailing defaults. *)
Definition trim (l : list D) : list D :=
  fold_right (fun a acc => match acc with [] => if vdefb a then [] else [a] | _ => a :: acc end) [] l.

Lemma trimmed_cons a l : trimmed (a :: l) = match l with [] => negb (vdefb a) | _ => trimmed l end.
Proof. destruct l; reflexivity. Qed.

Lemma trim_trimmed l : trimmed (trim l) = true.
Proof.
  induction l as [|a l IH]; [reflexivity|]; cbn [trim fold_right]; fold (trim l).
  destruct (trim l) as [|b l'] eqn:E.
  - destruct (vdefb a) eqn:Ea; [reflexivity|cbn; rewrite Ea; reflexivity].
  - rewrite trimmed_cons; exact IH.
Qed.

Lemma trim_nth l i : nth i (trim l) vdef = nth i l vdef.
Proof.
  revert i; induction l as [|a l IH]; intros i; [reflexivity|]; cbn [trim fold_right]; fold (trim l).
  destruct (trim l) as [|b l'] eqn:E.
  - destruct i as [|i].
    + destruct (vdefb a) eqn:Ea; [apply vdefb_spec in Ea; subst; reflexivity|reflexivity].
    + cbn [nth]; rewrite <- IH; destruct (vdefb a), i; reflexivity.
  - destruct i as [|i]; [reflexivity|cbn [nth]; apply IH].
Qed.

Lemma trim_id l : trimmed l = true -> trim l = l.
Proof.
  induction l as [|a l IH]; [reflexivity|]; rewrite trimmed_cons; cbn [trim fold_right]; fold (trim l).
  destruct l as [|b l].
  - cbn; intros Ha; destruct (vdefb a); [discriminate|reflexivity].
  - intros Hl; rewrite (IH Hl); reflexivity.
Qed.

(** A trimmed list that is not empty has a non-default somewhere. *)
Lemma trimmed_witness l : trimmed l = true -> l <> [] -> exists i, nth i l vdef <> vdef.
Proof.
  induction l as [|a l IH]; [congruence|]; rewrite trimmed_cons; intros Hl _.
  destruct l as [|b l].
  - exists 0; cbn; apply vdefb_false; destruct (vdefb a); [discriminate|reflexivity].
  - destruct (IH Hl ltac:(discriminate)) as [i Hi]; exists (S i); exact Hi.
Qed.

Lemma trimmed_ext l1 l2 :
  trimmed l1 = true -> trimmed l2 = true -> (forall i, nth i l1 vdef = nth i l2 vdef) -> l1 = l2.
Proof.
  revert l2; induction l1 as [|a l1 IH]; intros [|b l2] H1 H2 E.
  - reflexivity.
  - exfalso; destruct (trimmed_witness (b :: l2) H2 ltac:(discriminate)) as [i Hi].
    rewrite <- E in Hi; destruct i; apply Hi; reflexivity.
  - exfalso; destruct (trimmed_witness (a :: l1) H1 ltac:(discriminate)) as [i Hi].
    rewrite E in Hi; destruct i; apply Hi; reflexivity.
  - rewrite trimmed_cons in H1, H2; f_equal; [exact (E 0)|].
    destruct l1 as [|a' l1], l2 as [|b' l2]; try reflexivity.
    + exfalso; destruct (trimmed_witness (b' :: l2) H2 ltac:(discriminate)) as [i Hi].
      specialize (E (S i)); change (nth i [] vdef = nth i (b' :: l2) vdef) in E.
      rewrite <- E in Hi; destruct i; apply Hi; reflexivity.
    + exfalso; destruct (trimmed_witness (a' :: l1) H1 ltac:(discriminate)) as [i Hi].
      specialize (E (S i)); change (nth i (a' :: l1) vdef = nth i [] vdef) in E.
      rewrite E in Hi; destruct i; apply Hi; reflexivity.
    + apply IH; [exact H1|exact H2|intros i; exact (E (S i))].
Qed.

(** ** The representation *)

(** A key holding entries is the key of a named label. *)
Definition named_key (k : positive) : bool :=
  match key_label k with Some (Some s) => Pos.eqb (label_key (Some s)) k | _ => false end.

Definition seq_okb (s : kseq D) : bool :=
  kgoodb s && match klist s with [] => false | l => trimmed l end.

Definition vokb (m : tree (kseq D)) : bool :=
  Trie.forallb (fun k s => named_key k && seq_okb s) m.

Record vmap : Type := mk_vmap { vtree : tree (kseq D); vok : Is_true_s (vokb vtree) }.

Lemma vmap_eq (m1 m2 : vmap) : vtree m1 = vtree m2 -> m1 = m2.
Proof. destruct m1, m2; cbn; intros ->; reflexivity. Qed.

Definition vkey (x : label) : positive := label_key (Some x).

(** The entries of [x], innermost first. *)
Definition ventries (m : vmap) (x : label) : list D :=
  match get (vkey x) (vtree m) with Some s => klist s | None => [] end.

Lemma vok_at (m : vmap) k s : get k (vtree m) = Some s ->
  (exists x, k = vkey x) /\ kgood s /\ klist s <> [] /\ trimmed (klist s) = true.
Proof.
  intros E; pose proof (proj1 (forallb_spec _ _) (Is_true_s_elim (vok m)) k s E) as Hk; cbn in Hk.
  apply andb_true_iff in Hk as [Hk Hs]; unfold named_key in Hk.
  unfold seq_okb in Hs; apply andb_true_iff in Hs as [Hg Hl].
  split; [|split; [apply kgoodb_spec, Hg|]].
  - destruct (key_label k) as [[x|]|]; try discriminate; apply Pos.eqb_eq in Hk; exists x; exact (eq_sym Hk).
  - destruct (klist s); [discriminate|split; [discriminate|exact Hl]].
Qed.

Lemma ventries_trimmed m x : trimmed (ventries m x) = true.
Proof.
  unfold ventries; destruct (get _ _) as [s|] eqn:E; [|reflexivity].
  apply (vok_at m _ _ E).
Qed.

(** ** Look-up *)

(** The value at [x⁽ⁱ⁾], in O(|key| + log n). *)
Definition vget (m : vmap) (x : label) (i : nat) : D :=
  match get (vkey x) (vtree m) with
  | Some s => match knth s i with Some a => a | None => vdef end
  | None => vdef
  end.

Lemma vget_spec m x i : vget m x i = nth i (ventries m x) vdef.
Proof.
  unfold vget, ventries; destruct (get _ _) as [s|] eqn:E; [|destruct i; reflexivity].
  destruct (vok_at m _ _ E) as [_ [Hg _]].
  rewrite (knth_spec s i (kgood_shape s Hg)).
  destruct (nth_error (klist s) i) eqn:En.
  - symmetry; apply nth_error_nth, En.
  - symmetry; apply nth_overflow, nth_error_None, En.
Qed.

(** The value at a variable; a bound variable has none. *)
Definition vat {N} (m : vmap) (v : var N) : D :=
  match var_raw v with mk_rvar (Some x) i => vget m x i | mk_rvar None _ => vdef end.

(** ** Extensionality *)

Theorem vmap_ext (m1 m2 : vmap) : (forall x i, vget m1 x i = vget m2 x i) -> m1 = m2.
Proof.
  intros E; apply vmap_eq, Trie.extensionality; intros k.
  assert (Hx : forall x, ventries m1 x = ventries m2 x).
  { intros x; apply trimmed_ext; [apply ventries_trimmed|apply ventries_trimmed|].
    intros i; rewrite <- !vget_spec; apply E. }
  destruct (get k (vtree m1)) as [s1|] eqn:E1, (get k (vtree m2)) as [s2|] eqn:E2.
  - destruct (vok_at _ _ _ E1) as [[x ->] [G1 _]]; destruct (vok_at _ _ _ E2) as [_ [G2 _]].
    specialize (Hx x); unfold ventries in Hx; rewrite E1, E2 in Hx.
    f_equal; apply kcanonical; assumption.
  - destruct (vok_at _ _ _ E1) as [[x ->] [_ [Hn _]]].
    specialize (Hx x); unfold ventries in Hx; rewrite E1, E2 in Hx; contradiction.
  - destruct (vok_at _ _ _ E2) as [[x ->] [_ [Hn _]]].
    specialize (Hx x); unfold ventries in Hx; rewrite E1, E2 in Hx; symmetry in Hx; contradiction.
  - reflexivity.
Qed.

Lemma vmap_ext_entries (m1 m2 : vmap) : (forall x, ventries m1 x = ventries m2 x) -> m1 = m2.
Proof. intros E; apply vmap_ext; intros x i; rewrite !vget_spec, E; reflexivity. Qed.

(** ** Building *)

Definition vempty : vmap := mk_vmap Empty stt.

Lemma ventries_empty x : ventries vempty x = [].
Proof. reflexivity. Qed.

Lemma vget_empty x i : vget vempty x i = vdef.
Proof. reflexivity. Qed.

(** Replacing the entries of [x] by [l] (trimmed). *)
Definition vput_tree (m : tree (kseq D)) (x : label) (l : list D) : tree (kseq D) :=
  match trim l with [] => remove (vkey x) m | l' => set (vkey x) (kof_list l') m end.

Lemma vput_ok (m : vmap) x l : Is_true_s (vokb (vput_tree (vtree m) x l)).
Proof.
  apply Is_true_s_intro, forallb_spec; intros k s; unfold vput_tree.
  pose proof (trim_trimmed l) as Ht.
  destruct (trim l) as [|a l'] eqn:E.
  - rewrite get_remove; destruct (Pos.eqb k (vkey x)); [discriminate|].
    apply (proj1 (forallb_spec _ _) (Is_true_s_elim (vok m))).
  - rewrite get_set; destruct (Pos.eqb_spec k (vkey x)) as [->|].
    + intros Es; injection Es as <-; destruct (kgood_of_list (a :: l')) as [Hg Hl].
      unfold named_key, vkey; rewrite key_label_spec, Pos.eqb_refl; cbn [andb].
      unfold seq_okb; apply andb_true_iff; split; [apply kgoodb_spec, Hg|]; replace (klist (kcons a (kof_list l'))) with (a :: l') by (symmetry; exact Hl); exact Ht.
    + apply (proj1 (forallb_spec _ _) (Is_true_s_elim (vok m))).
Qed.

Definition vput (m : vmap) (x : label) (l : list D) : vmap := mk_vmap _ (vput_ok m x l).

Lemma ventries_vput m x l y : ventries (vput m x l) y = if String.eqb x y then trim l else ventries m y.
Proof.
  unfold ventries at 1; cbn [vtree vput]; unfold vput_tree.
  assert (Ek : Pos.eqb (vkey y) (vkey x) = String.eqb x y).
  { unfold vkey; rewrite label_key_eqb; cbn; apply String.eqb_sym. }
  destruct (trim l) as [|a l'] eqn:E.
  - rewrite get_remove, Ek; destruct (String.eqb x y); reflexivity.
  - rewrite get_set, Ek; destruct (String.eqb x y); [|reflexivity].
    apply kgood_of_list.
Qed.

Lemma vget_vput m x l y i : vget (vput m x l) y i = if String.eqb x y then nth i l vdef else vget m y i.
Proof.
  rewrite !vget_spec, ventries_vput; destruct (String.eqb x y); [apply trim_nth|reflexivity].
Qed.

(** Extension by an innermost [x ~ a], in O(|key|): the entries of [x]
    move one up. *)
Definition vcons_tree (m : tree (kseq D)) (x : label) (a : D) : tree (kseq D) :=
  match get (vkey x) m with
  | Some s => set (vkey x) (kcons a s) m
  | None => if vdefb a then m else set (vkey x) (kcons a (@KNil D)) m
  end.

Lemma vcons_eq m x a : vcons_tree (vtree m) x a = vput_tree (vtree m) x (a :: ventries m x).
Proof.
  unfold vcons_tree, vput_tree, ventries; destruct (get (vkey x) (vtree m)) as [s|] eqn:E.
  - destruct (vok_at m _ _ E) as [_ [Hg [Hn Ht]]].
    assert (Et : trim (a :: klist s) = a :: klist s) by (apply trim_id; rewrite trimmed_cons;
      destruct (klist s); [contradiction|exact Ht]).
    rewrite Et; f_equal; apply kcanonical; [apply kgood_kcons, Hg|apply kgood_of_list|].
    rewrite (proj2 (kgood_kcons a s Hg)); symmetry; apply kgood_of_list.
  - cbn [trim fold_right]; destruct (vdefb a) eqn:Ea.
    + apply Trie.extensionality; intros k; rewrite get_remove.
      destruct (Pos.eqb_spec k (vkey x)) as [->|]; [exact E|reflexivity].
    + reflexivity.
Qed.

Lemma vcons_ok (m : vmap) x a : Is_true_s (vokb (vcons_tree (vtree m) x a)).
Proof. rewrite vcons_eq; apply vput_ok. Defined.

Definition vcons (m : vmap) (x : label) (a : D) : vmap := mk_vmap _ (vcons_ok m x a).

Lemma vcons_vput m x a : vcons m x a = vput m x (a :: ventries m x).
Proof. apply vmap_eq; apply vcons_eq. Qed.

Lemma vget_vcons m x a y i :
  vget (vcons m x a) y i =
  if String.eqb x y then match i with 0 => a | S i => vget m x i end else vget m y i.
Proof.
  rewrite vcons_vput, vget_vput; destruct (String.eqb_spec x y) as [<-|]; [|reflexivity].
  destruct i; [reflexivity|cbn [nth]; symmetry; apply vget_spec].
Qed.

(** Entries for different labels commute. *)
Theorem vcons_comm m x a y b : x <> y -> vcons (vcons m x a) y b = vcons (vcons m y b) x a.
Proof.
  intros Hne; apply vmap_ext; intros z i.
  rewrite (vget_vcons (vcons m x a) y b), (vget_vcons (vcons m y b) x a).
  destruct i as [|i]; rewrite ?(vget_vcons m x a), ?(vget_vcons m y b);
  repeat match goal with |- context [String.eqb ?p ?q] => destruct (String.eqb_spec p q) end;
    subst; congruence.
Qed.

(** Setting [x⁽ⁱ⁾] to [a], in O(n) for the [n] entries of [x]. *)
Fixpoint lupd (l : list D) (i : nat) (a : D) : list D :=
  match i, l with
  | 0, [] => [a]
  | 0, _ :: l => a :: l
  | S i, [] => vdef :: lupd [] i a
  | S i, b :: l => b :: lupd l i a
  end.

Lemma lupd_nth l i a j : nth j (lupd l i a) vdef = if Nat.eqb j i then a else nth j l vdef.
Proof.
  revert l j; induction i as [|i IH]; intros [|b l] [|j]; cbn [lupd nth Nat.eqb]; try reflexivity;
    try (destruct j; reflexivity); rewrite IH; destruct (Nat.eqb j i), j; reflexivity.
Qed.

Definition vupd (m : vmap) (x : label) (i : nat) (a : D) : vmap := vput m x (lupd (ventries m x) i a).

Lemma vget_vupd m x i a y j :
  vget (vupd m x i a) y j = if String.eqb x y && Nat.eqb j i then a else vget m y j.
Proof.
  unfold vupd; rewrite vget_vput; destruct (String.eqb_spec x y) as [<-|]; cbn [andb]; [|reflexivity].
  rewrite lupd_nth, <- vget_spec; reflexivity.
Qed.

(** ** The support *)

(** The non-defaults of a list, with their positions from [n]. *)
Fixpoint enum (l : list D) (n : nat) : list (nat * D) :=
  match l with
  | [] => []
  | a :: l => if vdefb a then enum l (S n) else (n, a) :: enum l (S n)
  end.

Lemma In_enum l : forall n i a, In (i, a) (enum l n) <-> nth i (repeat vdef n ++ l) vdef = a /\ a <> vdef /\ n <= i.
Proof.
  induction l as [|b l IH]; intros n i a; cbn [enum].
  - rewrite app_nil_r; split; [intros []|intros (E & Ha & _)].
    destruct (Nat.lt_ge_cases i n) as [Hi|Hi].
    + rewrite nth_repeat in E; congruence.
    + rewrite nth_overflow in E by (rewrite repeat_length; exact Hi); congruence.
  - assert (Ep : repeat vdef n ++ b :: l = repeat vdef (S n) ++ l \/ b <> vdef).
    { destruct (vdefb b) eqn:Eb; [left; apply vdefb_spec in Eb; subst b|right; apply vdefb_false, Eb].
      rewrite <- (Nat.add_1_r n), repeat_app, <- app_assoc; reflexivity. }
    destruct (vdefb b) eqn:Eb.
    + destruct Ep as [Ep|Ep]; [|apply vdefb_spec in Eb; contradiction].
      rewrite IH, Ep; split; intros (E & Ha & Hn); repeat split; try assumption; [lia|].
      destruct (Nat.eq_dec i n) as [->|]; [|lia].
      exfalso; apply Ha; rewrite <- E, app_nth1 by (rewrite repeat_length; lia); apply nth_repeat.
    + cbn [In]; rewrite IH; split.
      * intros [Ee|(E & Ha & Hn)].
        -- injection Ee as <- <-; rewrite app_nth2 by (rewrite repeat_length; lia).
           rewrite repeat_length, Nat.sub_diag; repeat split; [apply vdefb_false, Eb|lia].
        -- repeat split; [|exact Ha|lia].
           rewrite app_nth2 in E by (rewrite repeat_length; lia); rewrite app_nth2 by (rewrite repeat_length; lia).
           rewrite repeat_length in *; replace (i - n) with (S (i - S n)) by lia; exact E.
      * intros (E & Ha & Hn); destruct (Nat.eq_dec i n) as [->|Hne].
        -- left; rewrite app_nth2 in E by (rewrite repeat_length; lia).
           rewrite repeat_length, Nat.sub_diag in E; cbn in E; subst; reflexivity.
        -- right; repeat split; [|exact Ha|lia].
           rewrite app_nth2 in E by (rewrite repeat_length; lia); rewrite app_nth2 by (rewrite repeat_length; lia).
           rewrite repeat_length in *; replace (i - n) with (S (i - S n)) in E by lia; exact E.
Qed.

Lemma In_enum0 l i a : In (i, a) (enum l 0) <-> nth i l vdef = a /\ a <> vdef.
Proof. rewrite In_enum; cbn [repeat app]; split; [tauto|intros []; repeat split; auto; lia]. Qed.

(** Every variable with a value other than the default, once. *)
Definition vsupport (m : vmap) : list (label * nat * D) :=
  flat_map (fun ks => match key_label (fst ks) with
                      | Some (Some x) => map (fun ia => (x, fst ia, snd ia)) (enum (klist (snd ks)) 0)
                      | _ => []
                      end) (elements (vtree m)).

Lemma In_vsupport m x i a : In (x, i, a) (vsupport m) <-> vget m x i = a /\ a <> vdef.
Proof.
  unfold vsupport; rewrite in_flat_map, vget_spec; split.
  - intros [[k s] [Hk Hin]]; apply In_elements in Hk; cbn [fst snd] in Hin.
    destruct (vok_at m k s Hk) as [[x0 ->] _].
    unfold vkey in Hin; rewrite key_label_spec in Hin.
    apply in_map_iff in Hin as [[i' a'] [Ee Hin]]; cbn [fst snd] in Ee; injection Ee as <- <- <-.
    unfold ventries; rewrite Hk; apply In_enum0, Hin.
  - intros [E Ha]; unfold ventries in E; destruct (get (vkey x) (vtree m)) as [s|] eqn:Hk.
    + exists (vkey x, s); split; [apply In_elements, Hk|]; cbn [fst snd].
      unfold vkey; rewrite key_label_spec; apply in_map_iff; exists (i, a); split; [reflexivity|].
      apply In_enum0; split; assumption.
    + destruct i; cbn in E; subst; contradiction.
Qed.

(** ** Transport along a renaming

    [vrename f m] moves the value at [x⁽ⁱ⁾] to [f x i], and drops it where
    [f] gives nothing.  Where two variables with values meet, the later
    one wins; the laws assume [f] injective on the support. *)
Definition vrename (f : label -> nat -> option (label * nat)) (m : vmap) : vmap :=
  fold_left (fun acc e => match e with (x, i, a) =>
                            match f x i with Some (y, j) => vupd acc y j a | None => acc end end)
            (vsupport m) vempty.

Lemma vrename_fold (f : label -> nat -> option (label * nat)) (y : label) (j : nat) (a : D) :
  forall L acc, (forall x i b, In (x, i, b) L -> f x i = Some (y, j) -> b = a) ->
  vget (fold_left (fun acc e => match e with (x, i, a) =>
                     match f x i with Some (y, j) => vupd acc y j a | None => acc end end) L acc) y j =
  if existsb (fun e => match e with (x, i, _) =>
                match f x i with Some (y', j') => String.eqb y' y && Nat.eqb j' j | None => false end end) L
  then a else vget acc y j.
Proof.
  induction L as [|[[x i] b] L IH]; intros acc Hv; [reflexivity|]; cbn [fold_left existsb].
  rewrite IH by (intros; eapply Hv; [right|]; eassumption).
  destruct (existsb _ L); [rewrite orb_true_r; reflexivity|rewrite orb_false_r].
  destruct (f x i) as [[y' j']|] eqn:Ef; [|reflexivity].
  rewrite vget_vupd; destruct (String.eqb_spec y' y) as [->|], (Nat.eqb_spec j' j) as [->|]; cbn [andb];
    rewrite ?Nat.eqb_refl; try reflexivity.
  - apply (Hv x i b); [left; reflexivity|exact Ef].
  - destruct (Nat.eqb_spec j j'); [congruence|reflexivity].
Qed.

(** [f] sends no two variables with values to the same place. *)
Definition vinj (f : label -> nat -> option (label * nat)) (m : vmap) : Prop :=
  forall x1 i1 x2 i2 w, vget m x1 i1 <> vdef -> vget m x2 i2 <> vdef ->
    f x1 i1 = Some w -> f x2 i2 = Some w -> x1 = x2 /\ i1 = i2.

Theorem vget_vrename f m (Hinj : vinj f m) y j :
  vget (vrename f m) y j =
  match find (fun e => match e with (x, i, _) =>
               match f x i with Some (y', j') => String.eqb y' y && Nat.eqb j' j | None => false end end)
             (vsupport m) with
  | Some (_, _, a) => a
  | None => vdef
  end.
Proof.
  unfold vrename.
  destruct (find _ (vsupport m)) as [[[x i] a]|] eqn:Ef.
  - apply find_some in Ef as [Hin Hf]; apply In_vsupport in Hin as [Ea Ha].
    destruct (f x i) as [[y' j']|] eqn:Efx; [|discriminate].
    apply andb_true_iff in Hf as [Hy Hj]; apply String.eqb_eq in Hy; apply Nat.eqb_eq in Hj; subst y' j'.
    rewrite (vrename_fold f y j a).
    + replace (existsb _ _) with true; [reflexivity|symmetry; apply existsb_exists].
      exists (x, i, a); split; [apply In_vsupport; split; assumption|rewrite Efx, !String.eqb_refl, Nat.eqb_refl; reflexivity].
    + intros x' i' b Hin' Ef'; apply In_vsupport in Hin' as [Eb Hb].
      destruct (Hinj x i x' i' (y, j)) as [<- <-]; [congruence|congruence|exact Efx|exact Ef'|congruence].
  - rewrite (vrename_fold f y j vdef).
    + replace (existsb _ _) with false; [reflexivity|symmetry].
      apply not_true_iff_false; intros He; apply existsb_exists in He as [e [Hin He]].
      eapply find_none in Ef; [|exact Hin]; congruence.
    + intros x' i' b Hin' Ef'; exfalso.
      eapply find_none in Ef; [|exact Hin']; cbv beta iota in Ef; rewrite Ef', !String.eqb_refl, Nat.eqb_refl in Ef; discriminate.
Qed.

Corollary vget_vrename_hit f m (Hinj : vinj f m) x i y j :
  vget m x i <> vdef -> f x i = Some (y, j) -> vget (vrename f m) y j = vget m x i.
Proof.
  intros Hx Ef; rewrite (vget_vrename f m Hinj).
  destruct (find _ _) as [[[x' i'] a]|] eqn:Efd.
  - apply find_some in Efd as [Hin Hf]; apply In_vsupport in Hin as [Ea Ha].
    destruct (f x' i') as [[y' j']|] eqn:Ef'; [|discriminate].
    apply andb_true_iff in Hf as [Hy Hj]; apply String.eqb_eq in Hy; apply Nat.eqb_eq in Hj; subst y' j'.
    destruct (Hinj x i x' i' (y, j)) as [<- <-]; [exact Hx|congruence|exact Ef|exact Ef'|congruence].
  - eapply find_none in Efd; [|apply In_vsupport; split; [reflexivity|exact Hx]].
    cbv beta iota in Efd; rewrite Ef, !String.eqb_refl, Nat.eqb_refl in Efd; discriminate.
Qed.

Corollary vget_vrename_miss f m (Hinj : vinj f m) y j :
  (forall x i, vget m x i <> vdef -> f x i <> Some (y, j)) -> vget (vrename f m) y j = vdef.
Proof.
  intros Hv; rewrite (vget_vrename f m Hinj).
  destruct (find _ _) as [[[x' i'] a]|] eqn:Efd; [|reflexivity].
  apply find_some in Efd as [Hin Hf]; apply In_vsupport in Hin as [Ea Ha].
  destruct (f x' i') as [[y' j']|] eqn:Ef'; [|discriminate].
  apply andb_true_iff in Hf as [Hy Hj]; apply String.eqb_eq in Hy; apply Nat.eqb_eq in Hj; subst y' j'.
  exfalso; apply (Hv x' i'); [congruence|exact Ef'].
Qed.

(** Transport keeps any property of the values. *)
Lemma vrename_forall (P : D -> Prop) f m :
  P vdef -> (forall x i, P (vget m x i)) -> forall y j, P (vget (vrename f m) y j).
Proof.
  intros Hd Hm y j; unfold vrename.
  assert (HL : forall x i a, In (x, i, a) (vsupport m) -> P a)
    by (intros x i a Hin; apply In_vsupport in Hin as [<- _]; apply Hm).
  generalize (vsupport m) HL; clear HL; intros L.
  assert (Hacc : forall y j, P (vget vempty y j)) by (intros; rewrite vget_empty; exact Hd).
  generalize vempty Hacc; clear Hacc; induction L as [|[[x i] a] L IH]; intros acc Hacc HL; [apply Hacc|].
  cbn [fold_left]; apply IH; [|intros; eapply HL; right; eassumption].
  intros y' j'; destruct (f x i) as [[y'' j'']|]; [|apply Hacc].
  rewrite vget_vupd; destruct (_ && _); [|apply Hacc].
  apply (HL x i a); left; reflexivity.
Qed.

End VMap.

Arguments vmap D {_}.

(** ** Maps and pointwise combinations *)

Section Maps.

Context {D1 D2 D3 : Type} `{VDefault D1} `{!VDefaultOk D1} `{VDefault D2} `{!VDefaultOk D2}
  `{VDefault D3} `{!VDefaultOk D3}.

#[local] Instance pb1 : Based D1 := plain_based.
#[local] Instance pl1 : BasedLaws D1 := plain_based_laws.
#[local] Instance pb2 : Based D2 := plain_based.
#[local] Instance pl2 : BasedLaws D2 := plain_based_laws.
#[local] Instance pb3 : Based D3 := plain_based.
#[local] Instance pl3 : BasedLaws D3 := plain_based_laws.

(** A stored sequence for the entries [l], if any. *)
Definition mkseq {D} `{VDefault D} (l : list D) : option (kseq D) :=
  match trim l with [] => None | l' => Some (@kof_list D plain_based l') end.

Lemma mkseq_ok {D} `{VDefault D} `{!VDefaultOk D} k l s :
  named_key k = true -> mkseq l = Some s -> named_key k && seq_okb s = true.
Proof.
  intros Hk; unfold mkseq; pose proof (trim_trimmed l) as Ht.
  destruct (trim l) as [|a l']; [discriminate|]; intros Es; injection Es as <-.
  rewrite Hk; cbn [andb]; destruct (@kgood_of_list D plain_based plain_based_laws (a :: l')) as [Hg Hl].
  unfold seq_okb; apply andb_true_iff; split; [apply kgoodb_spec, Hg|].
  replace (klist _) with (a :: l') by (symmetry; exact Hl); exact Ht.
Qed.

Lemma mkseq_list {D} `{VDefault D} `{!VDefaultOk D} l :
  match mkseq l with Some s => @klist D plain_based s | None => [] end = trim l.
Proof.
  unfold mkseq; destruct (trim l) as [|a l']; [reflexivity|].
  apply (@kgood_of_list D plain_based plain_based_laws).
Qed.

Lemma vtree_named {D} `{VDefault D} `{!VDefaultOk D} (m : vmap D) k s :
  get k (vtree m) = Some s -> named_key k = true.
Proof.
  intros E; pose proof (proj1 (forallb_spec _ _) (Is_true_s_elim (vok m)) k s E) as Hk; cbn in Hk.
  apply andb_true_iff in Hk as [Hk _]; exact Hk.
Qed.

(** [vmapf g m] is [g] at every variable, when [g] keeps defaults. *)
Definition vmapf_tree (g : D1 -> D2) (m : tree (kseq D1)) : tree (kseq D2) :=
  map_filter (fun _ s => mkseq (map g (klist s))) m.

Lemma vmapf_ok (g : D1 -> D2) (m : vmap D1) : Is_true_s (vokb (vmapf_tree g (vtree m))).
Proof.
  apply Is_true_s_intro, forallb_spec; intros k s; unfold vmapf_tree; rewrite get_map_filter.
  destruct (get k (vtree m)) as [s0|] eqn:E; [|discriminate].
  apply mkseq_ok, (vtree_named m k s0 E).
Qed.

Definition vmapf (g : D1 -> D2) (m : vmap D1) : vmap D2 := mk_vmap _ (vmapf_ok g m).

Lemma ventries_vmapf g m x : ventries (vmapf g m) x = trim (map g (ventries m x)).
Proof.
  unfold ventries at 1; cbn [vtree vmapf]; unfold vmapf_tree; rewrite get_map_filter.
  unfold ventries; destruct (get _ (vtree m)); [apply mkseq_list|reflexivity].
Qed.

Lemma vget_vmapf g m x i : g vdef = vdef -> vget (vmapf g m) x i = g (vget m x i).
Proof.
  intros Hg; rewrite !vget_spec, ventries_vmapf, trim_nth, <- Hg at 1; apply map_nth.
Qed.

(** Zipping two lists, each padded with defaults. *)
Fixpoint zipd (g : D1 -> D2 -> D3) (l1 : list D1) (l2 : list D2) {struct l1} : list D3 :=
  match l1, l2 with
  | [], _ => map (g vdef) l2
  | a :: l1, [] => g a vdef :: zipd g l1 []
  | a :: l1, b :: l2 => g a b :: zipd g l1 l2
  end.

Lemma zipd_nth g l1 l2 i : g vdef vdef = vdef ->
  nth i (zipd g l1 l2) vdef = g (nth i l1 vdef) (nth i l2 vdef).
Proof.
  intros Hg; revert l2 i; induction l1 as [|a l1 IH]; intros [|b l2] [|i]; cbn [zipd nth map];
    rewrite ?IH; try reflexivity; try (rewrite Hg; reflexivity).
  - transitivity (nth i (map (g vdef) l2) (g vdef vdef)); [rewrite Hg; reflexivity|apply map_nth].
  - destruct i; reflexivity.
Qed.

(** [vzip g m1 m2] is [g] pointwise, when [g] keeps defaults. *)
Definition vzip_tree (g : D1 -> D2 -> D3) (m1 : tree (kseq D1)) (m2 : tree (kseq D2)) : tree (kseq D3) :=
  merge (fun _ o1 o2 => match o1, o2 with
                        | None, None => None
                        | _, _ => mkseq (zipd g (match o1 with Some s => klist s | None => [] end)
                                                (match o2 with Some s => klist s | None => [] end))
                        end) m1 m2.

Lemma vzip_ok g (m1 : vmap D1) (m2 : vmap D2) : Is_true_s (vokb (vzip_tree g (vtree m1) (vtree m2))).
Proof.
  apply Is_true_s_intro, forallb_spec; intros k s; unfold vzip_tree; rewrite get_merge by reflexivity.
  destruct (get k (vtree m1)) as [s1|] eqn:E1; [apply mkseq_ok, (vtree_named m1 k s1 E1)|].
  destruct (get k (vtree m2)) as [s2|] eqn:E2; [apply mkseq_ok, (vtree_named m2 k s2 E2)|discriminate].
Qed.

Definition vzip (g : D1 -> D2 -> D3) (m1 : vmap D1) (m2 : vmap D2) : vmap D3 := mk_vmap _ (vzip_ok g m1 m2).

Lemma vget_vzip g m1 m2 x i : g vdef vdef = vdef -> vget (vzip g m1 m2) x i = g (vget m1 x i) (vget m2 x i).
Proof.
  intros Hg; rewrite !vget_spec; unfold ventries; cbn [vtree vzip]; unfold vzip_tree.
  rewrite get_merge by reflexivity.
  destruct (get (vkey x) (vtree m1)), (get (vkey x) (vtree m2));
    try (rewrite mkseq_list, trim_nth; apply zipd_nth, Hg).
  destruct i; cbn; symmetry; exact Hg.
Qed.

End Maps.

