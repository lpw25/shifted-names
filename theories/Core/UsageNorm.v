(** * Normalising usage vectors

    The vector part of [names]: expressions over the vector operations of
    [Usage.v] ([uzero], [uadd], [uscale], [ucons], [utail], [udelta]) and
    the scalar ones ([rzero], [rone], [radd], [rmul], [uhead]), with
    labels as [Normalise]'s label expressions, decided by the same known
    order.

    A vector's normal form is a sum of
    - monomials [c · shifts κ (utail τ a)]: a vector atom [a] (or the basis
      vector [udelta v] of a variable atom), its tails along [τ], shifted
      along [κ] (an entry [0] pushed at each label of [κ]);
    - entries [c · udelta (fvar x i)];
    with scalar coefficients [c], polynomials in the scalar atoms and the
    heads [uhead x (utail x … a)] of the vector atoms ([ucons_utail]
    splits an atom into its tail and its head).

    An inequation [ule E F] (or an equation [E = F]) between normal
    forms, the atoms of each made independent of their heads (each atom
    has the same tails everywhere), holds for every value of the atoms
    exactly when finitely many scalar inequations (equations) between
    coefficients hold ([vconds_complete], [ule_reduce], [ueq_reduce]); when those
    at each atom's total and at counts ≥ 1 are syntactic, all are
    ([fast_holds]), and the rest are not computed.  Before the atoms are
    made independent (each monomial given all its atom's tails, n² when
    the tails differ), the same check is tried with each atom and its
    tails taken as an atom of its own ([tfast_ok], [tfast_sound]).  Scalars are
    normalised as polynomials in non-commuting atoms (sound; the
    coefficient conditions are left as goals unless both sides are the
    same). *)
From Stdlib Require Import List String Bool NArith Arith Lia Permutation Sorted.
From ShiftedNames.Core Require Import Strict Label Var Indexed VMap Normalise LabelDec Usage.
Import ListNotations.

(** ** Pointwise facts about vectors *)

Section Pointwise.

Context {R : Type} {RS : PoSemiring R} {RL : PoSemiringLaws R}.

Lemma radd_zero_r' (a : R) : radd a rzero = a.
Proof. rewrite radd_comm; apply radd_zero_l. Qed.

(** Pointwise: every [vget] of an operation computed, every label and
    index compared. *)
Ltac pw_step :=
  match goal with
  | |- context [vget (ucons _ _ _) _ _] => rewrite vget_ucons
  | |- context [vget (utail _ _) _ _] => rewrite vget_utail
  | |- context [vget (uadd _ _) _ _] => rewrite vget_uadd
  | |- context [vget (uscale _ _) _ _] => rewrite vget_uscale
  | |- context [vget (udelta (fvar _ _)) _ _] => rewrite vget_udelta
  | |- context [vget uzero _ _] => rewrite vget_uzero
  | |- context [uhead _ _] => unfold uhead
  | |- context [String.eqb ?a ?b] => destruct (String.eqb_spec a b); subst
  | |- context [Nat.eqb ?a ?b] => destruct (Nat.eqb_spec a b); subst
  | |- context [match ?i with 0 => _ | S _ => _ end] => destruct i
  end.

Ltac pw_fin :=
  cbn [andb] in *; try congruence; try lia;
  rewrite ?rmul_one_r, ?rmul_zero_r, ?rmul_one_l, ?rmul_zero_l, ?radd_zero_l, ?radd_zero_r'; try reflexivity.

Ltac pw := try apply vmap_ext; intros; repeat pw_step; pw_fin.

Lemma ucons0_comm v a b : ucons (ucons v a rzero) b rzero = ucons (ucons v b rzero) a rzero.
Proof. pw. Qed.

Lemma utail_comm a b v : utail a (utail b v) = utail b (utail a v).
Proof. pw. Qed.

Lemma utail_ucons_ne x y v q : x <> y -> utail x (ucons v y q) = ucons (utail x v) y q.
Proof. intros; pw. Qed.

Lemma uhead_ucons_ne x y v q : x <> y -> uhead x (ucons v y q) = uhead x v.
Proof. intros; pw. Qed.

Lemma vget_utail_iter y k v j : vget (Nat.iter k (utail y) v) y j = vget v y (j + k).
Proof.
  revert j; induction k as [|k IH]; intros j; [rewrite Nat.add_0_r; reflexivity|].
  rewrite Nat.iter_succ, vget_utail, String.eqb_refl, IH; f_equal; lia.
Qed.

Lemma ucons_split v y s : ucons v y s = uadd (ucons v y rzero) (uscale s (udelta (fvar y 0))).
Proof. pw. Qed.

Lemma ucons0_uadd u w y : ucons (uadd u w) y rzero = uadd (ucons u y rzero) (ucons w y rzero).
Proof. rewrite uadd_ucons, radd_zero_l; reflexivity. Qed.

Lemma ucons0_uscale c u y : ucons (uscale c u) y rzero = uscale c (ucons u y rzero).
Proof. rewrite uscale_ucons, rmul_zero_r; reflexivity. Qed.

Lemma ucons0_udelta y x i :
  ucons (udelta (fvar x i)) y rzero = udelta (fvar x (if String.eqb y x then S i else i)).
Proof. pw. Qed.

Lemma utail_udelta y x i :
  utail y (udelta (fvar x i)) =
  if String.eqb y x then match i with 0 => uzero | S i => udelta (fvar x i) end else udelta (fvar x i).
Proof. pw. Qed.

Lemma uhead_udelta y x i :
  uhead y (udelta (fvar x i)) = if String.eqb y x then match i with 0 => rone | S _ => rzero end else rzero.
Proof. pw. Qed.

Lemma uhead_utail_ne x y v : x <> y -> uhead x (utail y v) = uhead x v.
Proof. intros; pw. Qed.

Lemma uhead_ucons0 y v : uhead y (ucons v y rzero) = rzero.
Proof. apply uhead_ucons. Qed.

Lemma uadd_zero_r u : uadd u uzero = u.
Proof. rewrite uadd_comm; apply uadd_zero_l. Qed.

Lemma uscale_uzero r : uscale r uzero = uzero.
Proof. apply vmap_ext; intros; rewrite vget_uscale, vget_uzero; apply rmul_zero_r. Qed.

Lemma ucons0_uzero y : ucons uzero y rzero = uzero.
Proof. apply ucons_uzero. Qed.

End Pointwise.

(** ** Syntax *)

(** A variable: [fvar x i], an atom, or one shifted past a label. *)
Inductive xexp : Type := XF (x : lexp) (i : N) | XA (n : N) | XS (y : lexp) (v : xexp).

Inductive vexp : Type :=
| VAtom (n : N)
| VZero
| VAdd (a b : vexp)
| VScale (s : sexp) (e : vexp)
| VCons (e : vexp) (x : lexp) (s : sexp)
| VTail (x : lexp) (e : vexp)
| VDelta (v : xexp)
with sexp : Type :=
| SAtom (n : N)
| SZero
| SOne
| SAdd (a b : sexp)
| SMul (a b : sexp)
| SHead (x : lexp) (e : vexp).

(** A base atom: a vector atom, or the basis vector of a variable atom. *)
Inductive batom : Type := BV (n : N) | BD (n : N).

(** A scalar atom: an atom, or the head of a base atom along [y] after
    [k] tails along [y]. *)
Inductive satom : Type := SA (n : N) | SH (a : batom) (y : lexp) (k : nat).

Definition word : Type := list satom.
Definition poly : Type := list word.

Record mono : Type := Mono { mc : poly; ma : batom; mt : list lexp; mk : list lexp }.
Record ent : Type := Ent { ex : lexp; ei : nat; ec : poly }.
Definition nf : Type := (list mono * list ent)%type.

(** ** Polynomials

    Sums of words in the scalar atoms (multiplication need not commute),
    the words sorted. *)

Definition batom_cmp (a b : batom) : comparison :=
  match a, b with
  | BV n, BV m => N.compare n m
  | BV _, BD _ => Lt
  | BD _, BV _ => Gt
  | BD n, BD m => N.compare n m
  end.

Definition sa_cmp (a b : satom) : comparison :=
  match a, b with
  | SA n, SA m => N.compare n m
  | SA _, SH _ _ _ => Lt
  | SH _ _ _, SA _ => Gt
  | SH a y k, SH b z l =>
      match batom_cmp a b with Eq => match lexp_cmp y z with Eq => Nat.compare k l | c => c end | c => c end
  end.

Fixpoint w_cmp (w v : word) : comparison :=
  match w, v with
  | [], [] => Eq
  | [], _ => Lt
  | _, [] => Gt
  | a :: w', b :: v' => match sa_cmp a b with Eq => w_cmp w' v' | c => c end
  end.

Definition le_of {A} (cmp : A -> A -> comparison) (a b : A) : bool := match cmp a b with Gt => false | _ => true end.

(** *** Sorting and grouping

    What the normaliser compares many things with many others for (the
    words of a polynomial, the labels of a monomial, the coefficients of
    two forms) it sorts and then reads in runs: a merge sort, and the runs
    of equal keys of a sorted list. *)

Section MSort.

Context {A : Type} (leb : A -> A -> bool).

Fixpoint merge (l1 : list A) : list A -> list A :=
  match l1 with
  | [] => fun l2 => l2
  | x :: l1' =>
      fix merge_aux (l2 : list A) : list A :=
        match l2 with
        | [] => l1
        | y :: l2' => if leb x y then x :: merge l1' l2 else y :: merge_aux l2'
        end
  end.

(** A stack of sorted runs, the [k]th of [2^k] elements or absent, the
    latest first. *)
Fixpoint mpush (s : list (option (list A))) (l : list A) : list (option (list A)) :=
  match s with
  | [] => [Some l]
  | None :: s' => Some l :: s'
  | Some l' :: s' => None :: mpush s' (merge l' l)
  end.

Fixpoint mflush (acc : list A) (s : list (option (list A))) : list A :=
  match s with
  | [] => acc
  | None :: s' => mflush acc s'
  | Some l :: s' => mflush (merge l acc) s'
  end.

Fixpoint msort_go (s : list (option (list A))) (l : list A) : list A :=
  match l with [] => mflush [] s | x :: l' => msort_go (mpush s [x]) l' end.

Definition msort (l : list A) : list A := msort_go [] l.

Fixpoint sflat (s : list (option (list A))) : list A :=
  match s with [] => [] | None :: s' => sflat s' | Some l :: s' => sflat s' ++ l end.

Lemma merge_cons x l1 y l2 :
  merge (x :: l1) (y :: l2) = if leb x y then x :: merge l1 (y :: l2) else y :: merge (x :: l1) l2.
Proof. reflexivity. Qed.

Lemma merge_nil_r l : merge l [] = l.
Proof. destruct l; reflexivity. Qed.

Lemma merge_perm l1 l2 : Permutation (merge l1 l2) (l1 ++ l2).
Proof.
  revert l2; induction l1 as [|x l1 IH1]; intros l2; [reflexivity|].
  induction l2 as [|y l2 IH2]; [rewrite merge_nil_r, app_nil_r; reflexivity|].
  rewrite merge_cons; destruct (leb x y); cbn [app].
  - constructor; apply IH1.
  - apply perm_trans with (y :: x :: l1 ++ l2); [constructor; exact IH2|].
    apply perm_trans with (x :: y :: l1 ++ l2); [apply perm_swap|constructor; apply Permutation_middle].
Qed.

Lemma mpush_perm s l : Permutation (sflat (mpush s l)) (sflat s ++ l).
Proof.
  revert l; induction s as [|[l'|] s IH]; intros l; cbn [mpush sflat]; [reflexivity| |reflexivity].
  rewrite IH, merge_perm, app_assoc; reflexivity.
Qed.

Lemma mflush_perm s acc : Permutation (mflush acc s) (sflat s ++ acc).
Proof.
  revert acc; induction s as [|[l|] s IH]; intros acc; cbn [mflush sflat]; [reflexivity| |apply IH].
  rewrite IH, merge_perm, app_assoc; reflexivity.
Qed.

Lemma msort_go_perm s l : Permutation (msort_go s l) (sflat s ++ l).
Proof.
  revert s; induction l as [|x l IH]; intros s; cbn [msort_go].
  - rewrite mflush_perm, !app_nil_r; reflexivity.
  - rewrite IH, mpush_perm, <- app_assoc; reflexivity.
Qed.

Lemma msort_perm l : Permutation (msort l) l.
Proof. unfold msort; rewrite msort_go_perm; reflexivity. Qed.

(** Sorted, when [leb] is total. *)
Hypothesis leb_total : forall a b, leb a b = false -> leb b a = true.

Local Abbreviation LE := (fun x y => leb x y = true).

Lemma merge_hd a l1 l2 : HdRel LE a l1 -> HdRel LE a l2 -> HdRel LE a (merge l1 l2).
Proof.
  destruct l1 as [|x l1], l2 as [|y l2]; intros H1 H2; [exact H2|exact H2|exact H1|].
  rewrite merge_cons; destruct (leb x y); constructor; [inversion H1|inversion H2]; assumption.
Qed.

Lemma merge_sorted l1 l2 : Sorted LE l1 -> Sorted LE l2 -> Sorted LE (merge l1 l2).
Proof.
  revert l2; induction l1 as [|x l1 IH1]; intros l2 S1 S2; [exact S2|].
  induction l2 as [|y l2 IH2]; [exact S1|].
  rewrite merge_cons; destruct (leb x y) eqn:E.
  - apply Sorted_inv in S1 as [S1 H1]; constructor; [apply IH1; assumption|apply merge_hd; [exact H1|constructor; exact E]].
  - apply Sorted_inv in S2 as [S2' H2]; constructor; [apply IH2; exact S2'|].
    apply merge_hd; [constructor; apply leb_total, E|exact H2].
Qed.

Definition ssorted (s : list (option (list A))) : Prop :=
  Forall (fun o => match o with Some l => Sorted LE l | None => True end) s.

Lemma mpush_sorted s l : ssorted s -> Sorted LE l -> ssorted (mpush s l).
Proof.
  revert l; induction s as [|[l'|] s IH]; intros l Hs Hl; cbn [mpush]; [repeat constructor; exact Hl| |];
    inversion Hs as [|? ? Ho Hs']; subst.
  - constructor; [exact I|apply IH; [exact Hs'|apply merge_sorted; assumption]].
  - constructor; [exact Hl|exact Hs'].
Qed.

Lemma mflush_sorted s acc : ssorted s -> Sorted LE acc -> Sorted LE (mflush acc s).
Proof.
  revert acc; induction s as [|[l|] s IH]; intros acc Hs Ha; cbn [mflush]; [exact Ha| |];
    inversion Hs as [|? ? Ho Hs']; subst; apply IH; try assumption.
  apply merge_sorted; assumption.
Qed.

Lemma msort_sorted l : Sorted LE (msort l).
Proof.
  unfold msort; assert (H : ssorted []) by constructor; revert H; generalize (@nil (option (list A))).
  induction l as [|x l IH]; intros s Hs; cbn [msort_go]; [apply mflush_sorted; [exact Hs|constructor]|].
  apply IH, mpush_sorted; [exact Hs|repeat constructor].
Qed.

End MSort.

Lemma Permutation_filter' {X} (f : X -> bool) l l' : Permutation l l' -> Permutation (filter f l) (filter f l').
Proof.
  induction 1 as [|x l l' _ IH|x y l|l l' l'' _ IH1 _ IH2]; cbn [filter].
  - constructor.
  - destruct (f x); [constructor|]; exact IH.
  - destruct (f x), (f y); first [apply perm_swap|reflexivity].
  - etransitivity; eassumption.
Qed.

Lemma filter_none {X} (p : X -> bool) l : (forall x, In x l -> p x = false) -> filter p l = [].
Proof.
  induction l as [|x l IH]; cbn [filter In]; intros H; [reflexivity|].
  rewrite H by (left; reflexivity); apply IH; intros y Hy; apply H; right; exact Hy.
Qed.

Lemma filter_all {X} (p : X -> bool) l : (forall x, In x l -> p x = true) -> filter p l = l.
Proof.
  induction l as [|x l IH]; cbn [filter In]; intros H; [reflexivity|].
  rewrite H by (left; reflexivity); f_equal; apply IH; intros y Hy; apply H; right; exact Hy.
Qed.

(** A comparison that is a strict total order, equality its [Eq]. *)
Definition cmp_ok {K} (cmp : K -> K -> comparison) : Prop :=
  (forall a b, cmp a b = Eq -> a = b) /\ (forall a b, cmp b a = CompOpp (cmp a b)) /\
  (forall a b c, cmp a b = Lt -> cmp b c = Lt -> cmp a c = Lt).

Definition keqb {K} (cmp : K -> K -> comparison) (a b : K) : bool := match cmp a b with Eq => true | _ => false end.

Section Group.

Context {A K : Type} (kcmp : K -> K -> comparison) (key : A -> K).

(** The runs of equal keys, each with its key. *)
Fixpoint runs (l : list A) : list (K * list A) :=
  match l with
  | [] => []
  | x :: l' =>
      match runs l' with
      | (k, g) :: r => if keqb kcmp (key x) k then (k, x :: g) :: r else (key x, [x]) :: (k, g) :: r
      | [] => [(key x, [x])]
      end
  end.

(** The elements of [l] grouped by key, the keys in increasing order. *)
Definition kgroup (l : list A) : list (K * list A) := runs (msort (fun x y => le_of kcmp (key x) (key y)) l).

Hypothesis Hk : cmp_ok kcmp.

Lemma kcmp_refl a : kcmp a a = Eq.
Proof. destruct Hk as [_ [S _]]; pose proof (S a a) as E; destruct (kcmp a a); [reflexivity|discriminate|discriminate]. Qed.

Lemma keqb_iff a b : keqb kcmp a b = true <-> a = b.
Proof.
  unfold keqb; split; [|intros <-; rewrite kcmp_refl; reflexivity].
  destruct (kcmp a b) eqn:E; try discriminate; intros _; apply (proj1 Hk), E.
Qed.

Lemma runs_cons x l : runs (x :: l) =
  match runs l with
  | (k, g) :: r => if keqb kcmp (key x) k then (k, x :: g) :: r else (key x, [x]) :: (k, g) :: r
  | [] => [(key x, [x])]
  end.
Proof. reflexivity. Qed.

Lemma runs_concat l : List.concat (map snd (runs l)) = l.
Proof.
  induction l as [|x l IH]; [reflexivity|]; rewrite runs_cons.
  destruct (runs l) as [|[k g] r]; cbn in IH |- *; [subst; reflexivity|].
  destruct (keqb kcmp (key x) k); cbn; rewrite IH; reflexivity.
Qed.

Lemma runs_key l k g x : In (k, g) (runs l) -> In x g -> key x = k.
Proof.
  revert k g; induction l as [|y l IH]; intros k g; [intros []|]; rewrite runs_cons.
  destruct (runs l) as [|[k' g'] r] eqn:E.
  - intros [Eq|[]]; injection Eq as <- <-; intros [<-|[]]; reflexivity.
  - destruct (keqb kcmp (key y) k') eqn:Ek.
    + intros [Eq|Hr]; [injection Eq as <- <-; intros [<-|Hx]; [apply keqb_iff, Ek|apply (IH k' g'); [left|]; auto]|].
      intros Hx; apply (IH k g); [right|]; assumption.
    + intros [Eq|Hr]; [injection Eq as <- <-; intros [<-|[]]; reflexivity|apply IH, Hr].
Qed.

Lemma runs_nonempty l k g : In (k, g) (runs l) -> g <> [].
Proof.
  revert k g; induction l as [|y l IH]; intros k g; [intros []|]; rewrite runs_cons.
  destruct (runs l) as [|[k' g'] r] eqn:E; [intros [Eq|[]]; injection Eq as <- <-; discriminate|].
  destruct (keqb kcmp (key y) k').
  - intros [Eq|Hr]; [injection Eq as <- <-; discriminate|apply (IH k g); right; exact Hr].
  - intros [Eq|[Eq|Hr]]; [injection Eq as <- <-; discriminate|injection Eq as <- <-|apply (IH k g); right; exact Hr].
    apply (IH k' g'); left; reflexivity.
Qed.

Lemma runs_hd x l : exists g r, runs (x :: l) = (key x, g) :: r.
Proof.
  rewrite runs_cons; destruct (runs l) as [|[k g] r]; [eauto|].
  destruct (keqb kcmp (key x) k) eqn:E; [|eauto].
  apply keqb_iff in E; rewrite <- E; eauto.
Qed.

Lemma runs_sorted l : Sorted (fun x y => le_of kcmp (key x) (key y) = true) l ->
  Sorted (fun p q => kcmp (fst p) (fst q) = Lt) (runs l).
Proof.
  induction 1 as [|x l Hl IH Hd]; [constructor|].
  destruct l as [|y l']; [repeat constructor|].
  rewrite runs_cons; destruct (runs_hd y l') as [g [r E]]; rewrite E in IH |- *.
  inversion Hd as [|? ? Hxy]; subst.
  destruct (keqb kcmp (key x) (key y)) eqn:Ek.
  - apply Sorted_inv in IH as [IH1 IH2]; constructor; [exact IH1|].
    destruct r as [|p r]; constructor; inversion IH2; assumption.
  - constructor; [exact IH|constructor; cbn [fst]].
    unfold le_of in Hxy; unfold keqb in Ek; destruct (kcmp (key x) (key y)); congruence.
Qed.

Lemma runs_nodup l : Sorted (fun x y => le_of kcmp (key x) (key y) = true) l -> NoDup (map fst (runs l)).
Proof.
  intros H; apply runs_sorted in H.
  apply (Sorted_StronglySorted (fun p q t => proj2 (proj2 Hk) (fst p) (fst q) (fst t))) in H.
  induction H as [|p r _ IH Hf]; cbn [map]; constructor; [|exact IH].
  intros Hin; apply in_map_iff in Hin as [q [Eq Hq]]; rewrite Forall_forall in Hf; specialize (Hf q Hq).
  rewrite Eq, kcmp_refl in Hf; discriminate.
Qed.

Lemma kle_total x y : le_of kcmp (key x) (key y) = false -> le_of kcmp (key y) (key x) = true.
Proof.
  unfold le_of; rewrite (proj1 (proj2 Hk) (key x) (key y)); destruct (kcmp (key x) (key y)); cbn; congruence.
Qed.

Lemma kgroup_concat l : Permutation (List.concat (map snd (kgroup l))) l.
Proof. unfold kgroup; rewrite runs_concat; apply msort_perm. Qed.

Lemma kgroup_nodup l : NoDup (map fst (kgroup l)).
Proof. apply runs_nodup, msort_sorted, kle_total. Qed.

Lemma kgroup_key l k g x : In (k, g) (kgroup l) -> In x g -> key x = k.
Proof. apply runs_key. Qed.

Lemma kgroup_nonempty l k g : In (k, g) (kgroup l) -> exists x, In x g.
Proof. intros H; apply runs_nonempty in H; destruct g as [|x g]; [contradiction|exists x; left; reflexivity]. Qed.

Lemma kgroup_mem l k g x : In (k, g) (kgroup l) -> In x g -> In x l.
Proof.
  intros H1 H2; apply (Permutation_in _ (kgroup_concat l)), in_concat; exists g; split; [|exact H2].
  apply in_map_iff; exists (k, g); split; [reflexivity|exact H1].
Qed.

Lemma kgroup_in l x : In x l -> exists g, In (key x, g) (kgroup l) /\ In x g.
Proof.
  intros H; apply (Permutation_in _ (Permutation_sym (kgroup_concat l))), in_concat in H as [g [Hg Hx]].
  apply in_map_iff in Hg as [[k g'] [Eq Hkg]]; cbn [snd] in Eq; subst g'.
  rewrite (kgroup_key l k g x Hkg Hx); exists g; split; assumption.
Qed.

Lemma kgroup_keys l k : In k (map fst (kgroup l)) <-> exists x, In x l /\ key x = k.
Proof.
  split.
  - intros H; apply in_map_iff in H as [[k' g] [Eq Hkg]]; cbn [fst] in Eq; subst k'.
    destruct (kgroup_nonempty l k g Hkg) as [x Hx]; exists x; split; [apply (kgroup_mem l k g x Hkg Hx)|apply (kgroup_key l k g x Hkg Hx)].
  - intros [x [Hx <-]]; destruct (kgroup_in l x Hx) as [g [Hg _]]; apply in_map_iff; exists (key x, g); split; [reflexivity|exact Hg].
Qed.

Lemma filter_groups (R : list (K * list A)) k g :
  NoDup (map fst R) -> (forall k' g' x, In (k', g') R -> In x g' -> key x = k') -> In (k, g) R ->
  filter (fun x => keqb kcmp (key x) k) (List.concat (map snd R)) = g.
Proof.
  induction R as [|[k1 g1] R IH]; [intros _ _ []|]; intros Hn HR Hin; cbn [map List.concat snd fst] in *; rewrite filter_app.
  inversion Hn as [|? ? Hk1 Hn']; subst.
  destruct Hin as [Eq|Hin].
  - injection Eq as <- <-; rewrite filter_all, filter_none; [apply app_nil_r| |].
    + intros x Hx; apply in_concat in Hx as [g' [Hg' Hx]]; apply in_map_iff in Hg' as [[k' g''] [<- Hkg]].
      rewrite (HR k' g'' x (or_intror Hkg) Hx); destruct (keqb kcmp k' k1) eqn:E; [|reflexivity].
      apply keqb_iff in E; subst; exfalso; apply Hk1, in_map_iff; exists (k1, g''); split; [reflexivity|exact Hkg].
    + intros x Hx; rewrite (HR k1 g1 x (or_introl eq_refl) Hx); apply keqb_iff; reflexivity.
  - rewrite (filter_none _ g1), (IH Hn' (fun k' g' x H => HR k' g' x (or_intror H)) Hin); [reflexivity|].
    intros x Hx; rewrite (HR k1 g1 x (or_introl eq_refl) Hx); destruct (keqb kcmp k1 k) eqn:E; [|reflexivity].
    apply keqb_iff in E; subst; exfalso; apply Hk1, in_map_iff; exists (k, g); split; [reflexivity|exact Hin].
Qed.

(** A group is the elements of its key. *)
Lemma kgroup_filter l k g : In (k, g) (kgroup l) -> Permutation g (filter (fun x => keqb kcmp (key x) k) l).
Proof.
  intros H; rewrite <- (filter_groups (kgroup l) k g (kgroup_nodup l) (kgroup_key l) H) at 1.
  apply Permutation_filter', kgroup_concat.
Qed.

End Group.

Lemma lexp_cmp_ok : cmp_ok lexp_cmp.
Proof. split; [exact lexp_cmp_eq|split; [exact lexp_cmp_sym|exact lexp_cmp_trans]]. Qed.

Lemma nat_cmp_ok : cmp_ok Nat.compare.
Proof.
  split; [exact Nat.compare_eq|split; [intros a b; apply Nat.compare_antisym|]].
  intros a b c; rewrite !Nat.compare_lt_iff; lia.
Qed.

Lemma N_cmp_ok : cmp_ok N.compare.
Proof.
  split; [exact N.compare_eq|split; [intros a b; apply N.compare_antisym|]].
  intros a b c; rewrite !N.compare_lt_iff; lia.
Qed.

Lemma batom_cmp_ok : cmp_ok batom_cmp.
Proof.
  split; [|split].
  - intros [n|n] [m|m]; cbn; try discriminate; intros H; apply N.compare_eq in H; subst; reflexivity.
  - intros [n|n] [m|m]; cbn; try reflexivity; apply N.compare_antisym.
  - intros [n|n] [m|m] [k|k]; cbn; try discriminate; try reflexivity; rewrite !N.compare_lt_iff; lia.
Qed.

Definition prod_cmp {X Y} (cx : X -> X -> comparison) (cy : Y -> Y -> comparison) (p q : X * Y) : comparison :=
  match cx (fst p) (fst q) with Eq => cy (snd p) (snd q) | c => c end.

Lemma prod_cmp_ok {X Y} (cx : X -> X -> comparison) (cy : Y -> Y -> comparison) :
  cmp_ok cx -> cmp_ok cy -> cmp_ok (prod_cmp cx cy).
Proof.
  intros [Ex [Sx Tx]] [Ey [Sy Ty]]; unfold prod_cmp; split; [|split].
  - intros [a1 a2] [b1 b2]; cbn [fst snd]; destruct (cx a1 b1) eqn:E; try discriminate.
    intros H; rewrite (Ex _ _ E), (Ey _ _ H); reflexivity.
  - intros [a1 a2] [b1 b2]; cbn [fst snd]; rewrite (Sx a1 b1), (Sy a2 b2); destruct (cx a1 b1); reflexivity.
  - intros [a1 a2] [b1 b2] [c1 c2]; cbn [fst snd].
    destruct (cx a1 b1) eqn:E1; [apply Ex in E1; subst b1| |discriminate]; intros H1.
    + destruct (cx a1 c1); [eapply Ty; eassumption|reflexivity|discriminate].
    + destruct (cx b1 c1) eqn:E2; [apply Ex in E2; subst c1; rewrite E1; reflexivity| |discriminate].
      rewrite (Tx _ _ _ E1 E2); reflexivity.
Qed.

Definition psort : poly -> poly := msort (le_of w_cmp).
Definition padd (p q : poly) : poly := psort (p ++ q).
Definition pmul (p q : poly) : poly := psort (flat_map (fun w => map (fun v => w ++ v) q) p).
Definition psum (l : list poly) : poly := psort (List.concat l).

(** Equality, decided. *)
Definition batom_eqb (a b : batom) : bool :=
  match a, b with BV n, BV m | BD n, BD m => N.eqb n m | _, _ => false end.

Definition sa_eqb (a b : satom) : bool :=
  match a, b with
  | SA n, SA m => N.eqb n m
  | SH a y k, SH b z l => batom_eqb a b && lexp_eqb y z && Nat.eqb k l
  | _, _ => false
  end.

Fixpoint list_eqb {A} (eqb : A -> A -> bool) (l m : list A) : bool :=
  match l, m with
  | [], [] => true
  | x :: l', y :: m' => eqb x y && list_eqb eqb l' m'
  | _, _ => false
  end.

Definition poly_eqb : poly -> poly -> bool := list_eqb (list_eqb sa_eqb).

Lemma batom_eqb_eq a b : batom_eqb a b = true -> a = b.
Proof. destruct a, b; cbn; try discriminate; intros H; apply N.eqb_eq in H; subst; reflexivity. Qed.

Lemma batom_eqb_refl a : batom_eqb a a = true.
Proof. destruct a; apply N.eqb_refl. Qed.

Lemma sa_eqb_eq a b : sa_eqb a b = true -> a = b.
Proof.
  destruct a, b; cbn; try discriminate.
  - intros H; apply N.eqb_eq in H; subst; reflexivity.
  - intros H; apply andb_prop in H as [H H3]; apply andb_prop in H as [H1 H2].
    apply batom_eqb_eq in H1; apply lexp_eqb_eq in H2; apply Nat.eqb_eq in H3; subst; reflexivity.
Qed.

Lemma list_eqb_eq {A} (eqb : A -> A -> bool) (Heq : forall a b, eqb a b = true -> a = b) l m :
  list_eqb eqb l m = true -> l = m.
Proof.
  revert m; induction l as [|x l IH]; intros [|y m]; cbn; try discriminate; [reflexivity|].
  intros H; apply andb_prop in H as [H1 H2]; f_equal; [apply Heq, H1|apply IH, H2].
Qed.

Lemma poly_eqb_eq p q : poly_eqb p q = true -> p = q.
Proof. apply list_eqb_eq, list_eqb_eq, sa_eqb_eq. Qed.

Lemma list_eqb_refl {A} (eqb : A -> A -> bool) (Heq : forall a, eqb a a = true) l : list_eqb eqb l l = true.
Proof. induction l as [|x l IH]; cbn; [reflexivity|rewrite Heq, IH; reflexivity]. Qed.

Lemma sa_eqb_refl a : sa_eqb a a = true.
Proof.
  destruct a; cbn; [apply N.eqb_refl|]; rewrite batom_eqb_refl, (proj2 (lexp_eqb_eq _ _) eq_refl), Nat.eqb_refl; reflexivity.
Qed.

Lemma poly_eqb_refl p : poly_eqb p p = true.
Proof. apply list_eqb_refl, list_eqb_refl, sa_eqb_refl. Qed.



(** ** The normaliser

    Labels are compared with the known order [F]; a step that needs two
    labels compared that it does not decide fails ([None]). *)

Section Norm.

Variable F : order.

Fixpoint omap {A B} (f : A -> option B) (l : list A) : option (list B) :=
  match l with
  | [] => Some []
  | x :: l' => match f x, omap f l' with Some y, Some r => Some (y :: r) | _, _ => None end
  end.

Fixpoint ofilter {A B} (f : A -> option (option B)) (l : list A) : option (list B) :=
  match l with
  | [] => Some []
  | x :: l' =>
      match f x, ofilter f l' with
      | Some (Some y), Some r => Some (y :: r)
      | Some None, Some r => Some r
      | _, _ => None
      end
  end.

(** *** Shifts and tails along label lists *)

(** [κ] with an element equal to [y] removed ([Some (Some κ')]), or
    [Some None] when every element differs from [y]. *)
Fixpoint kremove (y : lexp) (κ : list lexp) : option (option (list lexp)) :=
  match κ with
  | [] => Some None
  | x :: κ' =>
      match ldec F y x with
      | Some true => Some (Some κ')
      | Some false => match kremove y κ' with Some (Some r) => Some (Some (x :: r)) | Some None => Some None | None => None end
      | None => None
      end
  end.

Fixpoint kmem (y : lexp) (κ : list lexp) : option bool :=
  match κ with
  | [] => Some false
  | x :: κ' => match ldec F y x with Some true => Some true | Some false => kmem y κ' | None => None end
  end.

Fixpoint kcount (y : lexp) (κ : list lexp) : option nat :=
  match κ with
  | [] => Some 0
  | x :: κ' => match ldec F y x, kcount y κ' with Some b, Some n => Some (if b then S n else n) | _, _ => None end
  end.

(** *** The operations on normal forms *)

Definition nadd (A B : nf) : nf := (fst A ++ fst B, snd A ++ snd B).

Definition nscale (p : poly) (N : nf) : nf :=
  (map (fun m => Mono (pmul p (mc m)) (ma m) (mt m) (mk m)) (fst N),
   map (fun e => Ent (ex e) (ei e) (pmul p (ec e))) (snd N)).

Definition ent_shift (y : lexp) (e : ent) : option ent :=
  match ldec F y (ex e) with
  | Some true => Some (Ent (ex e) (S (ei e)) (ec e))
  | Some false => Some e
  | None => None
  end.

Definition ncons (N : nf) (y : lexp) (s : poly) : option nf :=
  match omap (ent_shift y) (snd N) with
  | Some es => Some (map (fun m => Mono (mc m) (ma m) (mt m) (y :: mk m)) (fst N), Ent y 0 s :: es)
  | None => None
  end.

Definition mono_tail (y : lexp) (m : mono) : option mono :=
  match kremove y (mk m) with
  | Some (Some κ) => Some (Mono (mc m) (ma m) (mt m) κ)
  | Some None => Some (Mono (mc m) (ma m) (y :: mt m) (mk m))
  | None => None
  end.

Definition ent_tail (y : lexp) (e : ent) : option (option ent) :=
  match ldec F y (ex e) with
  | Some true => match ei e with 0 => Some None | S i => Some (Some (Ent (ex e) i (ec e))) end
  | Some false => Some (Some e)
  | None => None
  end.

Definition ntail (N : nf) (y : lexp) : option nf :=
  match omap (mono_tail y) (fst N), ofilter (ent_tail y) (snd N) with
  | Some ms, Some es => Some (ms, es)
  | _, _ => None
  end.

Definition mono_head (y : lexp) (m : mono) : option poly :=
  match kmem y (mk m) with
  | Some true => Some []
  | Some false => match kcount y (mt m) with Some k => Some (pmul (mc m) [[SH (ma m) y k]]) | None => None end
  | None => None
  end.

Definition ent_head (y : lexp) (e : ent) : option poly :=
  match ldec F y (ex e) with
  | Some true => Some (match ei e with 0 => ec e | S _ => [] end)
  | Some false => Some []
  | None => None
  end.

Definition nhead (N : nf) (y : lexp) : option poly :=
  match omap (mono_head y) (fst N), omap (ent_head y) (snd N) with
  | Some ps, Some qs => Some (psum (ps ++ qs))
  | _, _ => None
  end.

Fixpoint xnorm (v : xexp) : option nf :=
  match v with
  | XF x i => Some ([], [Ent x (N.to_nat i) [[]]])
  | XA n => Some ([Mono [[]] (BD n) [] []], [])
  | XS y v => match xnorm v with Some N => ncons N y [] | None => None end
  end.

(** *** Labels decided

    Two concrete labels are always decided: only the other labels are
    compared with every label. *)

(** The distinct labels of [l], sorted. *)
Definition ldistinct (l : list lexp) : list lexp := map fst (kgroup lexp_cmp (fun y => y) l).

Definition is_con (a : lexp) : bool := match a with LCon _ => true | _ => false end.

Definition decided_fast (l : list lexp) : bool :=
  let D := ldistinct l in
  forallb (fun a => if is_con a then true else forallb (fun b => is_some (ldec F a b) && is_some (ldec F b a)) D) D.

(** The number of times [y] is in [l]. *)
Fixpoint lcount (y : lexp) (l : list lexp) : nat :=
  match l with [] => 0 | x :: l' => if lexp_eqb y x then S (lcount y l') else lcount y l' end.

(** The elements of [l] with their positions from [i] (binary, so that
    comparing them is cheap). *)
Fixpoint index_from {X} (i : N) (l : list X) : list (N * X) :=
  match l with [] => [] | x :: l' => (i, x) :: index_from (N.succ i) l' end.

Lemma map_snd_index_from {X} i (l : list X) : map snd (index_from i l) = l.
Proof. revert i; induction l as [|x l IH]; intros i; cbn; [reflexivity|rewrite IH; reflexivity]. Qed.

(** *** Chains of conses

    A chain [ucons (... (ucons e y1 s1) ...) yk sk] is taken in one step:
    the entry of [yj] is at the index counting the later [yl] equal to
    it, and an entry of [e] is shifted by the count of its label in the
    chain.  With the labels decided these counts are read off the runs of
    the entries sorted by label (and position), and the positions put
    back by a sort. *)

(** An entry with its position and whether it is one of the chain's. *)
Definition citem : Type := N * (bool * ent).

Definition clab (it : citem) : lexp := ex (snd (snd it)).
Definition cikey (it : citem) : lexp * N := (clab it, fst it).
Definition cicmp : lexp * N -> lexp * N -> comparison := prod_cmp lexp_cmp N.compare.

(** The entries of one label, in order, at their indices: [c] chain
    entries before. *)
Fixpoint cwalk (c : nat) (g : list citem) : list citem :=
  match g with
  | [] => []
  | (i, (b, e)) :: g' =>
      if b then (i, (b, Ent (ex e) c (ec e))) :: cwalk (S c) g'
      else (i, (b, Ent (ex e) (c + ei e) (ec e))) :: cwalk c g'
  end.

Definition chain_items (ch : list (lexp * poly)) (es : list ent) : list citem :=
  index_from 0%N (map (fun yp => (true, Ent (fst yp) 0 (snd yp))) (rev_append ch []) ++ map (pair false) es).

Definition chain_ents (ch : list (lexp * poly)) (es : list ent) : list ent :=
  let S := msort (fun a b => le_of cicmp (cikey a) (cikey b)) (chain_items ch es) in
  map (fun it => snd (snd it))
      (msort (fun a b => N.leb (fst a) (fst b)) (flat_map (fun kg => cwalk 0 (snd kg)) (runs lexp_cmp clab S))).

(** The chain [ch] (innermost first) one cons at a time. *)
Fixpoint nconsl_ref (N : nf) (ch : list (lexp * poly)) : option nf :=
  match ch with
  | [] => Some N
  | (y, p) :: ch' => match ncons N y p with Some N' => nconsl_ref N' ch' | None => None end
  end.

(** The same, in one step when the labels are decided (the same result,
    [nconsl_eq]); otherwise one cons at a time, failing where that does. *)
Definition nconsl (N : nf) (ch : list (lexp * poly)) : option nf :=
  match ch with
  | [] => Some N
  | _ :: _ =>
      if decided_fast (map fst ch ++ map ex (snd N)) then
        let ys := rev_append (map fst ch) [] in
        Some (map (fun m => Mono (mc m) (ma m) (mt m) (ys ++ mk m)) (fst N), chain_ents ch (snd N))
      else nconsl_ref N ch
  end.

(** [vnormc e ch]: the form of [e] with the chain [ch] (innermost first)
    consed on. *)
Fixpoint vnormc (e : vexp) (ch : list (lexp * poly)) {struct e} : option nf :=
  match e with
  | VCons e x s => match snorm s with Some p => vnormc e ((x, p) :: ch) | None => None end
  | _ =>
      match
        match e with
        | VAtom n => Some ([Mono [[]] (BV n) [] []], [])
        | VZero => Some ([], [])
        | VAdd a b => match vnormc a [], vnormc b [] with Some A, Some B => Some (nadd A B) | _, _ => None end
        | VScale s e => match snorm s, vnormc e [] with Some p, Some N => Some (nscale p N) | _, _ => None end
        | VTail x e => match vnormc e [] with Some N => ntail N x | None => None end
        | VDelta v => xnorm v
        | VCons _ _ _ => None
        end
      with Some B => nconsl B ch | None => None end
  end
with snorm (s : sexp) : option poly :=
  match s with
  | SAtom n => Some [[SA n]]
  | SZero => Some []
  | SOne => Some [[]]
  | SAdd a b => match snorm a, snorm b with Some p, Some q => Some (padd p q) | _, _ => None end
  | SMul a b => match snorm a, snorm b with Some p, Some q => Some (pmul p q) | _, _ => None end
  | SHead x e => match vnormc e [] with Some N => nhead N x | None => None end
  end.

Definition vnorm (e : vexp) : option nf := vnormc e [].

(** *** Counting labels *)

Definition ntag (t : nat) (g : list (lexp * nat)) : nat := List.length (filter (fun p => Nat.eqb (snd p) t) g).

(** Each label of [d], [κ] or [τ], with the number of times it is in
    each, the labels in increasing order. *)
Definition counts3 (d κ τ : list lexp) : list (lexp * (nat * nat * nat)) :=
  map (fun yg => (fst yg, (ntag 0 (snd yg), ntag 1 (snd yg), ntag 2 (snd yg))))
    (kgroup lexp_cmp fst (map (fun y => (y, 0)) d ++ map (fun y => (y, 1)) κ ++ map (fun y => (y, 2)) τ)).

(** *** Independent atoms

    Each base atom is given the same tails [τs a] in every monomial:
    [utail y] of it is split off as [ucons (utail y (…)) y (uhead y (…))],
    the head becoming an entry. *)

Definition lsort : list lexp -> list lexp := msort (le_of lexp_cmp).

Fixpoint batom_find (a : batom) (l : list (batom * list lexp)) : list lexp :=
  match l with [] => [] | (b, τ) :: l' => if batom_eqb a b then τ else batom_find a l' end.

(** The union of [ts], as multisets, sorted. *)
Definition tau_union (ts : list (list lexp)) : list lexp :=
  flat_map (fun yg => repeat (fst yg) (list_max (map snd (snd yg))))
    (kgroup lexp_cmp fst (flat_map (fun τ => map (fun yg => (fst yg, List.length (snd yg))) (kgroup lexp_cmp (fun y => y) τ)) ts)).

(** The tails each atom is given: the union of its monomials'. *)
Definition taus (ms : list mono) : list (batom * list lexp) :=
  map (fun ag => (fst ag, tau_union (map mt (snd ag)))) (kgroup batom_cmp ma ms).

Definition expand1 (y : lexp) (m : mono) : option (mono * ent) :=
  match kcount y (mk m), kcount y (mt m) with
  | Some n, Some k => Some (Mono (mc m) (ma m) (y :: mt m) (y :: mk m), Ent y n (pmul (mc m) [[SH (ma m) y k]]))
  | _, _ => None
  end.

Fixpoint expand (d : list lexp) (m : mono) : option (mono * list ent) :=
  match d with
  | [] => Some (m, [])
  | y :: d' =>
      match expand1 y m with
      | Some (m1, e) => match expand d' m1 with Some (m2, es) => Some (m2, e :: es) | None => None end
      | None => None
      end
  end.

(** [expand], its labels decided: [j] tails along [y] split off at once,
    for each label [y] of [d] at once, the numbers of [y]s counted in one
    pass. *)
Fixpoint expand_rep (c : poly) (a : batom) (y : lexp) (n k j : nat) : list ent :=
  match j with 0 => [] | S j' => Ent y n (pmul c [[SH a y k]]) :: expand_rep c a y (S n) (S k) j' end.

Definition plan_rep (P : list (lexp * (nat * nat * nat))) : list lexp :=
  flat_map (fun yc => repeat (fst yc) (fst (fst (snd yc)))) P.

Definition plan_ents (c : poly) (a : batom) (P : list (lexp * (nat * nat * nat))) : list ent :=
  flat_map (fun yc => expand_rep c a (fst yc) (snd (fst (snd yc))) (snd (snd yc)) (fst (fst (snd yc)))) P.

Definition expand_fast (d : list lexp) (m : mono) : mono * list ent :=
  let P := counts3 d (mk m) (mt m) in
  (Mono (mc m) (ma m) (plan_rep P ++ mt m) (plan_rep P ++ mk m), plan_ents (mc m) (ma m) P).

Definition expand' (d : list lexp) (m : mono) : option (mono * list ent) :=
  match d with
  | [] => Some (m, [])
  | _ => if decided_fast (d ++ mk m ++ mt m) then Some (expand_fast d m) else expand d m
  end.

(** [l1] less [l2], as multisets, both sorted. *)
Fixpoint sdiff (l1 l2 : list lexp) : list lexp :=
  match l1 with
  | [] => []
  | x :: l1' =>
      (fix go (l2 : list lexp) : list lexp :=
         match l2 with
         | [] => l1
         | y :: l2' => match lexp_cmp x y with Lt => x :: sdiff l1' l2 | Eq => sdiff l1' l2' | Gt => go l2' end
         end) l2
  end.

Definition sort_mono (m : mono) : mono := Mono (mc m) (ma m) (lsort (mt m)) (lsort (mk m)).

(** A monomial given the tails [τ]. *)
Definition canon_mono (τ : list lexp) (m : mono) : option (mono * list ent) :=
  match expand' (sdiff τ (lsort (mt m))) m with
  | Some (m', es) =>
      let m'' := sort_mono m' in
      if list_eqb lexp_eqb (mt m'') τ then Some (m'', es) else None
  | None => None
  end.

(** The monomials (each with its position), sorted by atom, walked along
    [ts], sorted by atom too. *)
Fixpoint canon_walk (ts : list (batom * list lexp)) (ms : list (N * mono)) {struct ts} :
    option (list (N * (mono * list ent))) :=
  match ts with
  | [] => match ms with [] => Some [] | _ => None end
  | (a, τ) :: ts' =>
      (fix go (ms : list (N * mono)) : option (list (N * (mono * list ent))) :=
         match ms with
         | [] => Some []
         | (i, m) :: ms' =>
             if batom_eqb (ma m) a then
               match canon_mono τ m, go ms' with Some r, Some rs => Some ((i, r) :: rs) | _, _ => None end
             else canon_walk ts' ms
         end) ms
  end.

(** The monomials canonical, in their order. *)
Definition canon (ts : list (batom * list lexp)) (N : nf) : option nf :=
  match canon_walk ts (msort (fun p q => le_of batom_cmp (ma (snd p)) (ma (snd q))) (index_from 0%N (fst N))) with
  | Some l =>
      let l' := map snd (msort (fun p q => N.leb (fst p) (fst q)) l) in
      Some (map fst l', flat_map snd l' ++ snd N)
  | None => None
  end.

(** *** The coefficient conditions

    One condition for each position [(x, i)] of an entry, each atom [a]
    with a label [y] of its monomials and a number [n] of shifts along
    [y], and each atom: the coefficients of both forms there.  Each
    coefficient of either form is put with its key ([items]); they are
    sorted by key, and each run of one key gives a condition. *)

Inductive ckey : Type := KE (x : lexp) (i : nat) | KC (a : batom) (y : lexp) (n : nat) | KT (a : batom).

Definition ckey_cmp (k k' : ckey) : comparison :=
  match k, k' with
  | KE x i, KE x' i' => prod_cmp lexp_cmp Nat.compare (x, i) (x', i')
  | KE _ _, _ => Lt
  | _, KE _ _ => Gt
  | KC a y n, KC a' y' n' => prod_cmp batom_cmp (prod_cmp lexp_cmp Nat.compare) (a, (y, n)) (a', (y', n'))
  | KC _ _ _, KT _ => Lt
  | KT _, KC _ _ _ => Gt
  | KT a, KT a' => batom_cmp a a'
  end.

Definition item : Type := (ckey * (bool * poly))%type.

(** Each label of [Y] or [κ], with the number of times it is in [κ]. *)
Definition counts (Y κ : list lexp) : list (lexp * nat) := map (fun yc => (fst yc, snd (fst (snd yc)))) (counts3 Y κ []).

(** A monomial's coefficient, of the side [fst p], at its atom, and at each
    label [y] of [Y] with its number of shifts along [y]. *)
Definition mono_items (Y : list lexp) (p : bool * mono) : list item :=
  (KT (ma (snd p)), (fst p, mc (snd p)))
    :: map (fun yc => (KC (ma (snd p)) (fst yc) (snd yc), (fst p, mc (snd p)))) (counts Y (mk (snd p))).

(** The monomials of one atom, at the labels of any of them. *)
Definition atom_items (ag : batom * list (bool * mono)) : list item :=
  flat_map (mono_items (ldistinct (flat_map (fun p => mk (snd p)) (snd ag)))) (snd ag).

Definition tag_monos (N1 N2 : nf) : list (bool * mono) := map (pair true) (fst N1) ++ map (pair false) (fst N2).

Definition items (N1 N2 : nf) : list item :=
  map (fun e => (KE (ex e) (ei e), (true, ec e))) (snd N1) ++ map (fun e => (KE (ex e) (ei e), (false, ec e))) (snd N2) ++
  flat_map atom_items (kgroup batom_cmp (fun p => ma (snd p)) (tag_monos N1 N2)).

Definition side (b : bool) (g : list item) : poly :=
  psum (map (fun it => snd (snd it)) (filter (fun it => Bool.eqb (fst (snd it)) b) g)).

Definition all_conds (N1 N2 : nf) : list (poly * poly) :=
  map (fun kg => (side true (snd kg), side false (snd kg))) (kgroup ckey_cmp fst (items N1 N2)).

Definition conds (N1 N2 : nf) : list (poly * poly) := filter (fun '(p, q) => negb (poly_eqb p q)) (all_conds N1 N2).

(** *** The conditions checked fast

    At each label, an atom's monomials are split by their numbers of
    shifts along it, so the coefficient at count 0 is the atom's total
    less those at counts ≥ 1, as formal sums.  When the totals and the
    conditions at counts ≥ 1 hold syntactically, so do those at count 0
    ([fast_holds]), and [conds], which writes each count-0 condition out
    as a sum, need not be computed: n² in size when n monomials of an
    atom are shifted along n labels.  [fast_items] has each monomial at
    its atom and at the labels it is shifted along only, and [fast_ok]
    compares the pairs of a key and a word of both sides, sorted. *)
Definition fast_items (N1 N2 : nf) : list item :=
  map (fun e => (KE (ex e) (ei e), (true, ec e))) (snd N1) ++ map (fun e => (KE (ex e) (ei e), (false, ec e))) (snd N2) ++
  flat_map (mono_items []) (tag_monos N1 N2).

Definition kwords (b : bool) (l : list item) : list (ckey * word) :=
  flat_map (fun it => if Bool.eqb (fst (snd it)) b then map (pair (fst it)) (snd (snd it)) else []) l.

Definition kw_eqb (p q : ckey * word) : bool := keqb ckey_cmp (fst p) (fst q) && list_eqb sa_eqb (snd p) (snd q).

Definition fast_ok (N1 N2 : nf) : bool :=
  let sort := msort (le_of (prod_cmp ckey_cmp w_cmp)) in
  list_eqb kw_eqb (sort (kwords true (fast_items N1 N2))) (sort (kwords false (fast_items N1 N2))).

(** What the conditions say, used in the proofs: the coefficients at a
    position, at an atom with [n] shifts along [y], and at an atom. *)
Definition coef_ent (N : nf) (x : lexp) (i : nat) : poly :=
  psum (map ec (filter (fun e => lexp_eqb (ex e) x && Nat.eqb (ei e) i) (snd N))).

Definition coef_C (N : nf) (a : batom) (y : lexp) (n : nat) : poly :=
  psum (map mc (filter (fun m => batom_eqb (ma m) a && Nat.eqb (lcount y (mk m)) n) (fst N))).

Definition coef_T (N : nf) (a : batom) : poly :=
  psum (map mc (filter (fun m => batom_eqb (ma m) a) (fst N))).

Fixpoint dedup {A} (eqb : A -> A -> bool) (l : list A) : list A :=
  match l with [] => [] | x :: l' => if existsb (eqb x) l' then dedup eqb l' else x :: dedup eqb l' end.

(** The labels the forms mention, and their atoms. *)
Definition nlabels (N : nf) : list lexp := flat_map mk (fst N) ++ map ex (snd N).
Definition natoms (N : nf) : list batom := map ma (fst N).
Definition nmaxk (N : nf) : nat := fold_right (fun m acc => Nat.max (List.length (mk m)) acc) 0 (fst N).

(** *** The fast check before canonical forms

    [canon] gives every monomial of an atom all of the atom's tails: n²
    when n monomials of an atom have different tails.  Before it, each
    monomial's atom is taken with its tails (sorted) as an atom of its
    own, and the forms [vnorm] gives are then canonical for those atoms:
    [fast_ok] on them is enough for the vectors to be related
    ([tfast_sound]).  [tfast_ok] is that check, the keys of each
    monomial's coefficient paired with its tails, without relabelling
    the atoms.  It passes when the two sides agree with no tails of an
    atom related to others; when it fails, the canonical forms decide. *)

Fixpoint lexps_cmp (l m : list lexp) : comparison :=
  match l, m with
  | [], [] => Eq
  | [], _ => Lt
  | _, [] => Gt
  | x :: l', y :: m' => match lexp_cmp x y with Eq => lexps_cmp l' m' | c => c end
  end.

Definition titem : Type := ((ckey * list lexp) * (bool * poly))%type.

Definition tag_tails (τ : list lexp) (it : item) : titem := ((fst it, τ), snd it).

Definition tfast_items (N1 N2 : nf) : list titem :=
  map (fun e => ((KE (ex e) (ei e), []), (true, ec e))) (snd N1) ++
  map (fun e => ((KE (ex e) (ei e), []), (false, ec e))) (snd N2) ++
  flat_map (fun p => map (tag_tails (lsort (mt (snd p)))) (mono_items [] p)) (tag_monos N1 N2).

Definition tkwords (b : bool) (l : list titem) : list ((ckey * list lexp) * word) :=
  flat_map (fun it => if Bool.eqb (fst (snd it)) b then map (pair (fst it)) (snd (snd it)) else []) l.

Definition tkw_eqb (p q : (ckey * list lexp) * word) : bool :=
  keqb ckey_cmp (fst (fst p)) (fst (fst q)) && list_eqb lexp_eqb (snd (fst p)) (snd (fst q)) &&
  list_eqb sa_eqb (snd p) (snd q).

Definition tfast_ok (N1 N2 : nf) : bool :=
  let sort := msort (le_of (prod_cmp (prod_cmp ckey_cmp lexps_cmp) w_cmp)) in
  decided_fast (nlabels N1 ++ nlabels N2) &&
  list_eqb tkw_eqb (sort (tkwords true (tfast_items N1 N2))) (sort (tkwords false (tfast_items N1 N2))).

(** The canonical forms of two vectors, their atoms made independent. *)
Definition vcanon_nf (N1 N2 : nf) : option (nf * nf) :=
  let ts := taus (fst N1 ++ fst N2) in
  match canon ts N1, canon ts N2 with
  | Some C1, Some C2 => if decided_fast (nlabels C1 ++ nlabels C2) then Some (C1, C2) else None
  | _, _ => None
  end.

Definition vcanon (e1 e2 : vexp) : option (nf * nf) :=
  match vnorm e1, vnorm e2 with Some N1, Some N2 => vcanon_nf N1 N2 | _, _ => None end.

Definition vconds (e1 e2 : vexp) : option (list (poly * poly)) :=
  match vnorm e1, vnorm e2 with
  | Some N1, Some N2 =>
      if tfast_ok N1 N2 then Some [] else
      match vcanon_nf N1 N2 with Some (C1, C2) => Some (if fast_ok C1 C2 then [] else conds C1 C2) | None => None end
  | _, _ => None
  end.

(** Scalars: both sides normalised. *)
Definition sconds (s1 s2 : sexp) : option (poly * poly) :=
  match snorm s1, snorm s2 with Some p, Some q => Some (p, q) | _, _ => None end.

End Norm.

Scheme vexp_mut := Induction for vexp Sort Prop with sexp_mut := Induction for sexp Sort Prop.
Combined Scheme vexp_mutual from vexp_mut, sexp_mut.

(** ** Denotation *)

Section Den.

Context {R : Type} {RS : PoSemiring R} {RL : PoSemiringLaws R}.
Variables (le : list label) (ve : list (@use R RS)) (xe : list (var 0)) (se : list R).

Local Abbreviation lab := (LabelDec.lab le).

Fixpoint xden (v : xexp) : var 0 :=
  match v with
  | XF x i => fvar (lab x) (N.to_nat i)
  | XA n => nth (N.to_nat n) xe (fvar EmptyString 0)
  | XS y v => vshift_free (lab y) (xden v)
  end.

Fixpoint vden (e : vexp) : use :=
  match e with
  | VAtom n => nth (N.to_nat n) ve uzero
  | VZero => uzero
  | VAdd a b => uadd (vden a) (vden b)
  | VScale s e => uscale (sden s) (vden e)
  | VCons e x s => ucons (vden e) (lab x) (sden s)
  | VTail x e => utail (lab x) (vden e)
  | VDelta v => udelta (xden v)
  end
with sden (s : sexp) : R :=
  match s with
  | SAtom n => nth (N.to_nat n) se rzero
  | SZero => rzero
  | SOne => rone
  | SAdd a b => radd (sden a) (sden b)
  | SMul a b => rmul (sden a) (sden b)
  | SHead x e => uhead (lab x) (vden e)
  end.

Definition bden (a : batom) : use :=
  match a with BV n => nth (N.to_nat n) ve uzero | BD n => udelta (nth (N.to_nat n) xe (fvar EmptyString 0)) end.

Definition saden (s : satom) : R :=
  match s with
  | SA n => nth (N.to_nat n) se rzero
  | SH a y k => uhead (lab y) (Nat.iter k (utail (lab y)) (bden a))
  end.

Fixpoint wden (w : word) : R := match w with [] => rone | s :: w' => rmul (saden s) (wden w') end.
Fixpoint pden (p : poly) : R := match p with [] => rzero | w :: p' => radd (wden w) (pden p') end.

Fixpoint resid (τ : list lexp) (v : use) : use := match τ with [] => v | y :: τ' => utail (lab y) (resid τ' v) end.
Fixpoint shifts (κ : list lexp) (v : use) : use := match κ with [] => v | y :: κ' => ucons (shifts κ' v) (lab y) rzero end.

Fixpoint usum {A} (f : A -> use) (l : list A) : use := match l with [] => uzero | x :: l' => uadd (f x) (usum f l') end.

(** A monomial, its residual atom (the base atom after its tails) given
    by [ρ]. *)
Definition mden' (ρ : batom -> list lexp -> use) (m : mono) : use := uscale (pden (mc m)) (shifts (mk m) (ρ (ma m) (mt m))).
Definition eden (e : ent) : use := uscale (pden (ec e)) (udelta (fvar (lab (ex e)) (ei e))).
Definition nden' (ρ : batom -> list lexp -> use) (N : nf) : use := uadd (usum (mden' ρ) (fst N)) (usum eden (snd N)).

(** The atoms as they are. *)
Definition ρ0 (a : batom) (τ : list lexp) : use := resid τ (bden a).
Definition mden := mden' ρ0.
Definition nden := nden' ρ0.

(** *** Polynomials *)

Lemma pden_app p q : pden (p ++ q) = radd (pden p) (pden q).
Proof. induction p as [|w p IH]; cbn; [rewrite radd_zero_l; reflexivity|rewrite IH; apply radd_assoc]. Qed.

Lemma pden_perm p q : Permutation p q -> pden p = pden q.
Proof.
  induction 1 as [|w p q _ IH|w v p|p q r _ IH1 _ IH2]; cbn; try congruence.
  rewrite !radd_assoc, (radd_comm (wden v)); reflexivity.
Qed.

Lemma pden_psort p : pden (psort p) = pden p.
Proof. apply pden_perm, msort_perm. Qed.

Lemma pden_padd p q : pden (padd p q) = radd (pden p) (pden q).
Proof. unfold padd; rewrite pden_psort; apply pden_app. Qed.

Lemma wden_app w v : wden (w ++ v) = rmul (wden w) (wden v).
Proof. induction w as [|a w IH]; cbn; [rewrite rmul_one_l; reflexivity|rewrite IH; apply rmul_assoc]. Qed.

Lemma pden_map_app w q : pden (map (fun v => w ++ v) q) = rmul (wden w) (pden q).
Proof.
  induction q as [|v q IHq]; cbn; [rewrite rmul_zero_r; reflexivity|].
  rewrite IHq, wden_app, rmul_add_r; reflexivity.
Qed.

Lemma pden_pmul p q : pden (pmul p q) = rmul (pden p) (pden q).
Proof.
  unfold pmul; rewrite pden_psort; induction p as [|w p IH]; cbn [flat_map]; [cbn; rewrite rmul_zero_l; reflexivity|].
  rewrite pden_app, IH, pden_map_app; cbn [pden]; rewrite rmul_add_l; reflexivity.
Qed.

Lemma pden_psum l : pden (psum l) = fold_right (fun p acc => radd (pden p) acc) rzero l.
Proof.
  unfold psum; rewrite pden_psort; induction l as [|p l IH]; [reflexivity|].
  cbn [List.concat fold_right]; rewrite pden_app, IH; reflexivity.
Qed.

Lemma pden_one : pden [[]] = rone.
Proof. cbn; apply radd_zero_r'. Qed.

Lemma pden_atom s : pden [[s]] = saden s.
Proof. cbn; rewrite rmul_one_r; apply radd_zero_r'. Qed.

(** *** Sums of vectors *)

Lemma usum_app {A} (f : A -> use) l1 l2 : usum f (l1 ++ l2) = uadd (usum f l1) (usum f l2).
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

(** [(a + b) + c = (a + c) + b] *)
Lemma uadd_rot a b c : uadd (uadd a b) c = uadd (uadd a c) b.
Proof. rewrite <- !uadd_assoc, (uadd_comm b); reflexivity. Qed.

(** *** Labels *)

Variable F : order.
Hypothesis HF : facts_ok le F.

Local Abbreviation ldec_spec := (LabelDec.ldec_spec le F HF).
Local Abbreviation ldec_true := (LabelDec.ldec_true le F HF).
Local Abbreviation ldec_neq := (LabelDec.ldec_neq le F HF).
Local Abbreviation ldec_eq := (LabelDec.ldec_eq le F HF).

(** *** Shifts and tails *)

Lemma shifts_uadd κ u w : shifts κ (uadd u w) = uadd (shifts κ u) (shifts κ w).
Proof. induction κ as [|y κ IH]; cbn; [reflexivity|rewrite IH; apply ucons0_uadd]. Qed.

Lemma shifts_uscale κ c u : shifts κ (uscale c u) = uscale c (shifts κ u).
Proof. induction κ as [|y κ IH]; cbn; [reflexivity|rewrite IH; apply ucons0_uscale]. Qed.

Lemma shifts_uzero κ : shifts κ uzero = uzero.
Proof. induction κ as [|y κ IH]; cbn; [reflexivity|rewrite IH; apply ucons0_uzero]. Qed.

Lemma shifts_ucons0 κ v y : shifts κ (ucons v y rzero) = ucons (shifts κ v) y rzero.
Proof. induction κ as [|x κ IH]; cbn; [reflexivity|rewrite IH; apply ucons0_comm]. Qed.

Lemma shifts_perm κ κ' v : Permutation κ κ' -> shifts κ v = shifts κ' v.
Proof. induction 1; cbn; try congruence; apply ucons0_comm. Qed.

Lemma resid_perm τ τ' v : Permutation τ τ' -> resid τ v = resid τ' v.
Proof. induction 1; cbn; try congruence; apply utail_comm. Qed.

Lemma kremove_some y κ κ' v : kremove F y κ = Some (Some κ') -> utail (lab y) (shifts κ v) = shifts κ' v.
Proof.
  revert κ'; induction κ as [|x κ IH]; intros κ'; cbn [kremove]; [discriminate|].
  destruct (ldec F y x) as [[]|] eqn:E; [|destruct (kremove F y κ) as [[r|]|] eqn:E2|]; try discriminate.
  - intros H; injection H as <-; cbn [shifts]; rewrite (ldec_eq _ _ E); apply utail_ucons.
  - intros H; injection H as <-; cbn [shifts]; rewrite utail_ucons_ne by apply (ldec_neq _ _ E); rewrite (IH r eq_refl); reflexivity.
Qed.

Lemma kremove_none y κ v : kremove F y κ = Some None -> utail (lab y) (shifts κ v) = shifts κ (utail (lab y) v).
Proof.
  induction κ as [|x κ IH]; cbn [kremove]; [reflexivity|].
  destruct (ldec F y x) as [[]|] eqn:E; [discriminate|destruct (kremove F y κ) as [[r|]|] eqn:E2|discriminate]; try discriminate.
  intros _; cbn [shifts]; rewrite utail_ucons_ne by apply (ldec_neq _ _ E); rewrite IH; reflexivity.
Qed.

Lemma kmem_true y κ v : kmem F y κ = Some true -> uhead (lab y) (shifts κ v) = rzero.
Proof.
  induction κ as [|x κ IH]; cbn [kmem]; [discriminate|].
  destruct (ldec F y x) as [[]|] eqn:E; [|intros H; cbn [shifts]|discriminate].
  - intros _; cbn [shifts]; rewrite (ldec_eq _ _ E); apply uhead_ucons0.
  - rewrite uhead_ucons_ne by apply (ldec_neq _ _ E); apply IH, H.
Qed.

Lemma kmem_false y κ v : kmem F y κ = Some false -> uhead (lab y) (shifts κ v) = uhead (lab y) v.
Proof.
  induction κ as [|x κ IH]; cbn [kmem]; [reflexivity|].
  destruct (ldec F y x) as [[]|] eqn:E; [discriminate|intros H; cbn [shifts]|discriminate].
  rewrite uhead_ucons_ne by apply (ldec_neq _ _ E); apply IH, H.
Qed.

Lemma kcount_vget y τ n v j : kcount F y τ = Some n -> vget (resid τ v) (lab y) j = vget v (lab y) (j + n).
Proof.
  revert n j; induction τ as [|x τ IH]; intros n j; cbn [kcount]; [intros H; injection H as <-; rewrite Nat.add_0_r; reflexivity|].
  destruct (ldec F y x) as [b|] eqn:E; [|discriminate]; destruct (kcount F y τ) as [k|] eqn:E2; [|discriminate].
  intros H; injection H as <-; cbn [resid]; rewrite vget_utail.
  apply ldec_spec in E; rewrite String.eqb_sym, E; destruct b.
  - apply String.eqb_eq in E; rewrite <- E, (IH k (S j) eq_refl); f_equal; lia.
  - apply IH; reflexivity.
Qed.

Lemma kcount_head y τ n v : kcount F y τ = Some n -> uhead (lab y) (resid τ v) = uhead (lab y) (Nat.iter n (utail (lab y)) v).
Proof. intros H; unfold uhead; rewrite (kcount_vget _ _ _ _ _ H), vget_utail_iter; reflexivity. Qed.

Lemma kcount_delta y κ n : kcount F y κ = Some n -> shifts κ (udelta (fvar (lab y) 0)) = udelta (fvar (lab y) n).
Proof.
  revert n; induction κ as [|x κ IH]; intros n; cbn [kcount]; [intros H; injection H as <-; reflexivity|].
  destruct (ldec F y x) as [b|] eqn:E; [|discriminate]; destruct (kcount F y κ) as [k|] eqn:E2; [|discriminate].
  intros H; injection H as <-; cbn [shifts]; rewrite (IH k eq_refl), ucons0_udelta.
  apply ldec_spec in E; rewrite String.eqb_sym, E; destruct b; reflexivity.
Qed.

(** *** The operations *)

Lemma nadd_sound ρ A B : nden' ρ (nadd A B) = uadd (nden' ρ A) (nden' ρ B).
Proof. unfold nden', nadd; cbn [fst snd]; rewrite !usum_app; apply uadd_swap. Qed.

Lemma nscale_sound ρ p N : nden' ρ (nscale p N) = uscale (pden p) (nden' ρ N).
Proof.
  unfold nden', nscale; cbn [fst snd]; rewrite uscale_uadd, !usum_map; f_equal.
  - induction (fst N) as [|m ms IH]; cbn; [symmetry; apply uscale_uzero|].
    rewrite IH, uscale_uadd; f_equal; unfold mden'; cbn; rewrite pden_pmul, uscale_uscale; reflexivity.
  - induction (snd N) as [|e es IH]; cbn; [symmetry; apply uscale_uzero|].
    rewrite IH, uscale_uadd; f_equal; unfold eden; cbn; rewrite pden_pmul, uscale_uscale; reflexivity.
Qed.

Lemma ent_shift_sound y es es' :
  omap (ent_shift F y) es = Some es' -> usum eden es' = ucons (usum eden es) (lab y) rzero.
Proof.
  revert es'; induction es as [|e es IH]; intros es'; cbn [omap]; [intros H; injection H as <-; symmetry; apply ucons0_uzero|].
  destruct (ent_shift F y e) as [e'|] eqn:E; [|discriminate]; destruct (omap (ent_shift F y) es) as [r|]; [|discriminate].
  intros H; injection H as <-; cbn [usum]; rewrite (IH r eq_refl), ucons0_uadd; f_equal.
  unfold ent_shift in E; unfold eden; rewrite ucons0_uscale, ucons0_udelta.
  destruct (ldec F y (ex e)) as [[]|] eqn:E2; try discriminate; injection E as <-; cbn [ex ei ec];
    apply ldec_spec in E2; rewrite E2; reflexivity.
Qed.

Lemma ncons_sound ρ N y s N' : ncons F N y s = Some N' -> nden' ρ N' = ucons (nden' ρ N) (lab y) (pden s).
Proof.
  unfold ncons; destruct (omap (ent_shift F y) (snd N)) as [es|] eqn:E; [|discriminate].
  intros H; injection H as <-; unfold nden'; cbn [fst snd usum]; rewrite (ent_shift_sound _ _ _ E), usum_map.
  rewrite (ucons_split _ _ (pden s)), ucons0_uadd.
  assert (Hm : usum (fun m => mden' ρ (Mono (mc m) (ma m) (mt m) (y :: mk m))) (fst N) = ucons (usum (mden' ρ) (fst N)) (lab y) rzero).
  { induction (fst N) as [|m ms IH]; cbn [usum]; [symmetry; apply ucons0_uzero|].
    rewrite IH, ucons0_uadd; f_equal; unfold mden'; cbn [mc ma mt mk shifts]; rewrite ucons0_uscale; reflexivity. }
  rewrite Hm; unfold eden; cbn [ex ei ec]; rewrite (uadd_comm (uscale _ _)), uadd_assoc; reflexivity.
Qed.

Lemma mono_tail_sound y m m' : mono_tail F y m = Some m' -> mden m' = utail (lab y) (mden m).
Proof.
  unfold mono_tail, mden, mden', ρ0; destruct (kremove F y (mk m)) as [[κ|]|] eqn:E; try discriminate;
    intros H; injection H as <-; cbn [mc ma mt mk]; rewrite utail_uscale; f_equal.
  - symmetry; apply kremove_some, E.
  - rewrite (kremove_none _ _ _ E); reflexivity.
Qed.

Lemma ent_tail_sound y e o :
  ent_tail F y e = Some o -> utail (lab y) (eden e) = match o with Some e' => eden e' | None => uzero end.
Proof.
  unfold ent_tail, eden; rewrite utail_uscale, utail_udelta.
  destruct (ldec F y (ex e)) as [[]|] eqn:E; try discriminate; apply ldec_spec in E; rewrite E.
  - destruct (ei e); intros H; injection H as <-; [apply uscale_uzero|reflexivity].
  - intros H; injection H as <-; reflexivity.
Qed.

Lemma ntail_sound N y N' : ntail F N y = Some N' -> nden N' = utail (lab y) (nden N).
Proof.
  unfold ntail; destruct (omap (mono_tail F y) (fst N)) as [ms|] eqn:E1; [|discriminate].
  destruct (ofilter (ent_tail F y) (snd N)) as [es|] eqn:E2; [|discriminate].
  intros H; injection H as <-; unfold nden, nden'; cbn [fst snd]; rewrite utail_uadd; f_equal.
  - revert ms E1; induction (fst N) as [|m l IH]; intros ms; cbn [omap]; [intros H; injection H as <-; symmetry; apply utail_uzero|].
    destruct (mono_tail F y m) as [m'|] eqn:Em; [|discriminate]; destruct (omap (mono_tail F y) l) as [r|]; [|discriminate].
    intros H; injection H as <-; cbn [usum]; rewrite utail_uadd, (IH r eq_refl); f_equal; apply mono_tail_sound, Em.
  - revert es E2; induction (snd N) as [|e l IH]; intros es; cbn [ofilter]; [intros H; injection H as <-; symmetry; apply utail_uzero|].
    destruct (ent_tail F y e) as [o|] eqn:Ee; [|destruct (ofilter _ l); discriminate].
    destruct (ofilter (ent_tail F y) l) as [r|]; [|destruct o; discriminate].
    cbn [usum]; rewrite utail_uadd, (ent_tail_sound _ _ _ Ee), <- (IH r eq_refl).
    destruct o; intros H; injection H as <-; cbn [usum]; [reflexivity|symmetry; apply uadd_zero_l].
Qed.

Lemma mono_head_sound y m p : mono_head F y m = Some p -> pden p = uhead (lab y) (mden m).
Proof.
  unfold mono_head, mden, mden', ρ0; rewrite uhead_uscale.
  destruct (kmem F y (mk m)) as [[]|] eqn:E; try discriminate.
  - intros H; injection H as <-; rewrite (kmem_true _ _ _ E), rmul_zero_r; reflexivity.
  - destruct (kcount F y (mt m)) as [k|] eqn:E2; [|discriminate]; intros H; injection H as <-.
    rewrite pden_pmul, pden_atom, (kmem_false _ _ _ E), (kcount_head _ _ _ _ E2); reflexivity.
Qed.

Lemma ent_head_sound y e p : ent_head F y e = Some p -> pden p = uhead (lab y) (eden e).
Proof.
  unfold ent_head, eden; rewrite uhead_uscale, uhead_udelta.
  destruct (ldec F y (ex e)) as [[]|] eqn:E; try discriminate; apply ldec_spec in E; rewrite E; intros H; injection H as <-.
  - destruct (ei e); [rewrite rmul_one_r; reflexivity|rewrite rmul_zero_r; reflexivity].
  - rewrite rmul_zero_r; reflexivity.
Qed.

Lemma nhead_sound N y p : nhead F N y = Some p -> pden p = uhead (lab y) (nden N).
Proof.
  unfold nhead; destruct (omap (mono_head F y) (fst N)) as [ps|] eqn:E1; [|discriminate].
  destruct (omap (ent_head F y) (snd N)) as [qs|] eqn:E2; [|discriminate].
  intros H; injection H as <-; rewrite pden_psum, fold_right_app; unfold nden, nden'; rewrite uhead_uadd.
  assert (Hq : fold_right (fun p acc => radd (pden p) acc) rzero qs = uhead (lab y) (usum eden (snd N))).
  { revert qs E2; induction (snd N) as [|e l IH]; intros qs; cbn [omap]; [intros H; injection H as <-; symmetry; apply uhead_uzero|].
    destruct (ent_head F y e) as [q|] eqn:Ee; [|discriminate]; destruct (omap (ent_head F y) l) as [r|]; [|discriminate].
    intros H; injection H as <-; cbn [usum fold_right]; rewrite uhead_uadd, (IH r eq_refl), (ent_head_sound _ _ _ Ee); reflexivity. }
  rewrite Hq; generalize (uhead (lab y) (usum eden (snd N))); intros t.
  revert ps E1; induction (fst N) as [|m l IH]; intros ps; cbn [omap]; [intros H; injection H as <-; cbn [fold_right usum]; rewrite uhead_uzero, radd_zero_l; reflexivity|].
  destruct (mono_head F y m) as [q|] eqn:Em; [|discriminate]; destruct (omap (mono_head F y) l) as [r|]; [|discriminate].
  intros H; injection H as <-; cbn [usum fold_right]; rewrite (IH r eq_refl), uhead_uadd, (mono_head_sound _ _ _ Em), radd_assoc; reflexivity.
Qed.

Lemma xnorm_sound v N : xnorm F v = Some N -> nden N = udelta (xden v).
Proof.
  revert N; induction v as [x i|n|y v IH]; intros N; cbn [xnorm xden].
  - intros H; injection H as <-; unfold nden, nden', eden; cbn [fst snd usum ex ei ec]; rewrite uadd_zero_l, uadd_zero_r, pden_one, uscale_one; reflexivity.
  - intros H; injection H as <-; unfold nden, nden', mden', ρ0; cbn [fst snd usum mc ma mt mk shifts resid bden]; rewrite uadd_zero_r, uadd_zero_r, pden_one, uscale_one; reflexivity.
  - destruct (xnorm F v) as [N0|] eqn:E; [|discriminate]; intros H.
    unfold nden; rewrite (ncons_sound _ _ _ _ _ H); fold (nden N0); rewrite (IH N0 eq_refl), udelta_shift; reflexivity.
Qed.


(** *** Chains of conses *)

Lemma is_con_ldec a b : is_con a = true -> is_con b = true -> is_some (ldec F a b) = true.
Proof. destruct a as [|s|n], b as [|t|k]; try discriminate; intros _ _; unfold ldec, lcmp; destruct (lab_cmp s t); reflexivity. Qed.

Lemma ldistinct_in l x : In x (ldistinct l) <-> In x l.
Proof.
  unfold ldistinct; rewrite (kgroup_keys lexp_cmp (fun y => y) lexp_cmp_ok).
  split; [intros [y [Hy <-]]; exact Hy|intros Hx; exists x; split; [exact Hx|reflexivity]].
Qed.

Lemma decided_fast_ok l : decided_fast F l = true -> decided F l = true.
Proof.
  unfold decided_fast, decided; intros H; rewrite forallb_forall in H.
  apply forallb_forall; intros a Ha; apply forallb_forall; intros b Hb.
  apply ldistinct_in in Ha, Hb.
  destruct (is_con a) eqn:Ea, (is_con b) eqn:Eb.
  - apply is_con_ldec; assumption.
  - specialize (H b Hb); rewrite Eb in H; cbn [orb] in H; rewrite forallb_forall in H.
    specialize (H a Ha); apply andb_prop in H as [_ H]; exact H.
  - specialize (H a Ha); rewrite Ea in H; cbn [orb] in H; rewrite forallb_forall in H.
    specialize (H b Hb); apply andb_prop in H as [H _]; exact H.
  - specialize (H a Ha); rewrite Ea in H; cbn [orb] in H; rewrite forallb_forall in H.
    specialize (H b Hb); apply andb_prop in H as [H _]; exact H.
Qed.


Lemma lexp_eqb_sym a b : lexp_eqb a b = lexp_eqb b a.
Proof.
  destruct (lexp_eqb a b) eqn:E, (lexp_eqb b a) eqn:E2; try reflexivity.
  - apply lexp_eqb_eq in E; subst; rewrite (proj2 (lexp_eqb_eq b b) eq_refl) in E2; discriminate.
  - apply lexp_eqb_eq in E2; subst; rewrite (proj2 (lexp_eqb_eq a a) eq_refl) in E; discriminate.
Qed.

(** Within a decided list, [ldec] is equality of expressions. *)
Lemma ldec_lexp L a b : decided F L = true -> In a L -> In b L -> ldec F a b = Some (lexp_eqb a b).
Proof.
  intros Hd Ha Hb; pose proof (lab_eqb_decided le F HF L a b Hd Ha Hb) as E.
  unfold decided in Hd; rewrite forallb_forall in Hd; specialize (Hd a Ha); rewrite forallb_forall in Hd.
  specialize (Hd b Hb); destruct (ldec F a b) as [c|] eqn:Ec; [|discriminate].
  rewrite <- E, (ldec_spec _ _ _ Ec); reflexivity.
Qed.

Lemma ss_impl {X} (P Q : X -> X -> Prop) l :
  (forall a b, In a l -> In b l -> P a b -> Q a b) -> StronglySorted P l -> StronglySorted Q l.
Proof.
  intros H S; induction S as [|a l S IH Ha]; constructor.
  - apply IH; intros x y Hx Hy; apply H; right; assumption.
  - rewrite Forall_forall in Ha |- *; intros x Hx; apply H; [left; reflexivity|right; exact Hx|apply Ha, Hx].
Qed.

Lemma ss_filter {X} (P : X -> X -> Prop) f l : StronglySorted P l -> StronglySorted P (filter f l).
Proof.
  induction 1 as [|a l S IH Ha]; cbn [filter]; [constructor|].
  destruct (f a); [constructor; [exact IH|]|exact IH].
  rewrite Forall_forall in Ha |- *; intros x Hx; apply filter_In in Hx; apply Ha, Hx.
Qed.

(** Two strictly sorted lists with the same elements are equal. *)
Lemma ss_unique {X} (Rr : X -> X -> Prop) l1 l2 :
  (forall a b, In a l1 -> In b l1 -> Rr a b -> Rr b a -> a = b) ->
  StronglySorted Rr l1 -> StronglySorted Rr l2 -> Permutation l1 l2 -> l1 = l2.
Proof.
  revert l2; induction l1 as [|a l1 IH]; intros l2 Hanti S1 S2 P.
  - symmetry; apply Permutation_nil, P.
  - destruct l2 as [|b l2]; [apply Permutation_sym, Permutation_nil in P; discriminate|].
    apply StronglySorted_inv in S1 as [S1 F1]; apply StronglySorted_inv in S2 as [S2 F2].
    rewrite Forall_forall in F1, F2.
    assert (E : a = b).
    { destruct (Permutation_in a P (or_introl eq_refl)) as [E|Ha2]; [symmetry; exact E|].
      destruct (Permutation_in b (Permutation_sym P) (or_introl eq_refl)) as [E|Hb1]; [exact E|].
      apply Hanti; [left; reflexivity|right; exact Hb1|apply F1, Hb1|apply F2, Ha2]. }
    subst b; f_equal; apply IH; [intros x y Hx Hy; apply Hanti; right; assumption|exact S1|exact S2|].
    apply Permutation_cons_inv in P; exact P.
Qed.

Lemma ss_nodup {X} (f : X -> N) l : StronglySorted (fun a b => (f a < f b)%N) l -> NoDup (map f l).
Proof.
  induction 1 as [|a l S IH Ha]; cbn [map]; constructor; [|exact IH].
  intros H; apply in_map_iff in H as [b [Eb Hb]]; rewrite Forall_forall in Ha; specialize (Ha b Hb); cbn beta in Ha; lia.
Qed.

Lemma ss_fst {X} (l1 l2 : list (N * X)) : map fst l1 = map fst l2 ->
  StronglySorted (fun a b => (fst a < fst b)%N) l1 -> StronglySorted (fun a b => (fst a < fst b)%N) l2.
Proof.
  revert l2; induction l1 as [|a l1 IH]; intros [|b l2] E S; try discriminate; [constructor|].
  injection E as E1 E2; apply StronglySorted_inv in S as [S Fa]; constructor; [apply IH; assumption|].
  rewrite Forall_forall in Fa |- *; intros y Hy.
  assert (Hy' : In (fst y) (map fst l1)) by (rewrite E2; apply in_map, Hy).
  apply in_map_iff in Hy' as [x [Ex Hx]]; specialize (Fa x Hx); cbn beta in Fa; rewrite <- E1, <- Ex; exact Fa.
Qed.

Lemma nodup_map_eq {X Y} (f : X -> Y) l a b : NoDup (map f l) -> In a l -> In b l -> f a = f b -> a = b.
Proof.
  induction l as [|x l IH]; intros Hn Ha Hb E; [destruct Ha|]; cbn [map] in Hn; apply NoDup_cons_iff in Hn as [Hx Hn].
  destruct Ha as [<-|Ha], Hb as [<-|Hb]; [reflexivity| | |apply IH; assumption].
  - exfalso; apply Hx; rewrite E; apply in_map, Hb.
  - exfalso; apply Hx; rewrite <- E; apply in_map, Ha.
Qed.

Lemma index_from_ge {X} i (l : list X) a : In a (index_from i l) -> (i <= fst a)%N.
Proof.
  revert i; induction l as [|x l IH]; intros i; [intros []|]; cbn [index_from In].
  intros [<-|Ha]; [cbn [fst]; lia|specialize (IH _ Ha); lia].
Qed.

Lemma index_from_ss {X} i (l : list X) : StronglySorted (fun a b => (fst a < fst b)%N) (index_from i l).
Proof.
  revert i; induction l as [|x l IH]; intros i; cbn [index_from]; constructor; [apply IH|].
  apply Forall_forall; intros a Ha; apply index_from_ge in Ha; cbn [fst]; lia.
Qed.

Lemma le_of_trans {K} (cmp : K -> K -> comparison) : cmp_ok cmp ->
  forall a b c, le_of cmp a b = true -> le_of cmp b c = true -> le_of cmp a c = true.
Proof.
  intros [E [S T]] a b c; unfold le_of; intros H1 H2.
  destruct (cmp a b) eqn:Eab; [apply E in Eab; subst; exact H2| |discriminate].
  destruct (cmp b c) eqn:Ebc; [apply E in Ebc; subst; rewrite Eab; reflexivity|rewrite (T _ _ _ Eab Ebc); reflexivity|discriminate].
Qed.

Lemma le_of_antisym {K} (cmp : K -> K -> comparison) : cmp_ok cmp ->
  forall a b, le_of cmp a b = true -> le_of cmp b a = true -> a = b.
Proof.
  intros [E [S T]] a b; unfold le_of; rewrite (S a b).
  destruct (cmp a b) eqn:Eab; cbn [CompOpp]; intros H1 H2; [apply E, Eab|discriminate|discriminate].
Qed.

Lemma Nleb_total a b : N.leb a b = false -> N.leb b a = true.
Proof. intros H; apply N.leb_gt in H; apply N.leb_le; lia. Qed.

Lemma cicmp_ok : cmp_ok cicmp.
Proof. exact (prod_cmp_ok _ _ lexp_cmp_ok N_cmp_ok). Qed.

Lemma le_of_cicmp a b : le_of cicmp (cikey a) (cikey b) = true -> le_of lexp_cmp (clab a) (clab b) = true.
Proof. unfold le_of, cicmp, prod_cmp, cikey; cbn [fst snd]; destruct (lexp_cmp (clab a) (clab b)); auto. Qed.

(** The chain's entries one after the other, the labels of the chain's
    entries before in [s]. *)
Fixpoint rwalk (s : list lexp) (L : list citem) : list citem :=
  match L with
  | [] => []
  | (i, (b, e)) :: L' =>
      if b then (i, (b, Ent (ex e) (lcount (ex e) s) (ec e))) :: rwalk (ex e :: s) L'
      else (i, (b, Ent (ex e) (lcount (ex e) s + ei e) (ec e))) :: rwalk s L'
  end.

Lemma cwalk_filter k s L :
  cwalk (lcount k s) (filter (fun it => keqb lexp_cmp (clab it) k) L) = filter (fun it => keqb lexp_cmp (clab it) k) (rwalk s L).
Proof.
  revert s; induction L as [|[i [b e]] L IH]; intros s; [reflexivity|].
  unfold clab in *; destruct b; cbn [rwalk filter snd fst ex ei ec]; destruct (keqb lexp_cmp (ex e) k) eqn:Ek.
  - apply (keqb_iff lexp_cmp lexp_cmp_ok) in Ek; subst k; cbn [cwalk]; f_equal.
    rewrite <- IH; cbn [lcount]; rewrite (proj2 (lexp_eqb_eq (ex e) (ex e)) eq_refl); reflexivity.
  - rewrite <- IH; cbn [lcount].
    replace (lexp_eqb k (ex e)) with false; [reflexivity|].
    symmetry; destruct (lexp_eqb k (ex e)) eqn:E; [|reflexivity].
    apply lexp_eqb_eq in E; subst k; unfold keqb in Ek; rewrite (kcmp_refl lexp_cmp lexp_cmp_ok) in Ek; discriminate.
  - apply (keqb_iff lexp_cmp lexp_cmp_ok) in Ek; subst k; cbn [cwalk]; f_equal; apply IH.
  - apply IH.
Qed.

Lemma rwalk_fst s L : map fst (rwalk s L) = map fst L.
Proof.
  revert s; induction L as [|[i [b e]] L IH]; intros s; [reflexivity|].
  destruct b; cbn [rwalk map fst]; rewrite IH; reflexivity.
Qed.

Lemma rwalk_in s L x : In x (rwalk s L) -> exists y, In y L /\ clab y = clab x.
Proof.
  revert s; induction L as [|[i [b e]] L IH]; intros s; [intros []|].
  destruct b; cbn [rwalk In]; intros [<-|H].
  - exists (i, (true, e)); split; [left; reflexivity|reflexivity].
  - destruct (IH _ H) as [y [Hy Ey]]; exists y; split; [right; exact Hy|exact Ey].
  - exists (i, (false, e)); split; [left; reflexivity|reflexivity].
  - destruct (IH _ H) as [y [Hy Ey]]; exists y; split; [right; exact Hy|exact Ey].
Qed.

Lemma cwalk_fst c g : map fst (cwalk c g) = map fst g.
Proof.
  revert c; induction g as [|[i [b e]] g IH]; intros c; [reflexivity|].
  destruct b; cbn [cwalk map fst]; rewrite IH; reflexivity.
Qed.

Lemma flat_map_cwalk_fst (G : list (lexp * list citem)) :
  map fst (flat_map (fun kg => cwalk 0 (snd kg)) G) = map fst (List.concat (map snd G)).
Proof. rewrite flat_map_concat_map; induction G as [|kg G IH]; [reflexivity|]; cbn [map List.concat]; rewrite !map_app, cwalk_fst. f_equal; exact IH. Qed.

Lemma chain_ents_spec ch es : chain_ents ch es = map (fun it => snd (snd it)) (rwalk [] (chain_items ch es)).
Proof.
  unfold chain_ents; set (L := chain_items ch es).
  assert (HL : StronglySorted (fun a b => (fst a < fst b)%N) L) by apply index_from_ss.
  assert (HnL : NoDup (map fst L)) by exact (ss_nodup fst L HL).
  set (S := msort _ L).
  assert (PS : Permutation S L) by apply msort_perm.
  assert (SS : StronglySorted (fun a b => le_of cicmp (cikey a) (cikey b) = true) S).
  { apply (Sorted_StronglySorted (fun a b c => le_of_trans cicmp cicmp_ok (cikey a) (cikey b) (cikey c))).
    apply msort_sorted, (kle_total cicmp cikey cicmp_ok). }
  set (G := runs lexp_cmp clab S).
  assert (HG : forall k g, In (k, g) G -> g = filter (fun it => keqb lexp_cmp (clab it) k) L).
  { intros k g Hkg.
    assert (Hnd : NoDup (map fst G)).
    { apply (runs_nodup lexp_cmp clab lexp_cmp_ok), StronglySorted_Sorted.
      apply (ss_impl _ _ _ (fun a b _ _ => le_of_cicmp a b)), SS. }
    rewrite <- (filter_groups lexp_cmp clab lexp_cmp_ok G k g Hnd (runs_key lexp_cmp clab lexp_cmp_ok S) Hkg).
    unfold G; rewrite runs_concat.
    apply (ss_unique (fun a b => le_of cicmp (cikey a) (cikey b) = true)).
    - intros a b Ha Hb H1 H2; apply filter_In in Ha as [Ha _], Hb as [Hb _].
      apply (nodup_map_eq fst L); [exact HnL|apply (Permutation_in _ PS), Ha|apply (Permutation_in _ PS), Hb|].
      apply (le_of_antisym cicmp cicmp_ok) in H1; [|exact H2]; unfold cikey in H1; congruence.
    - apply ss_filter, SS.
    - apply (ss_impl (fun a b => (fst a < fst b)%N)); [|apply ss_filter, HL].
      intros a b Ha Hb Hab; apply filter_In in Ha as [_ Ha], Hb as [_ Hb].
      apply (keqb_iff lexp_cmp lexp_cmp_ok) in Ha, Hb.
      unfold le_of, cicmp, prod_cmp, cikey; cbn [fst snd]; rewrite Ha, Hb, (kcmp_refl lexp_cmp lexp_cmp_ok).
      apply N.compare_lt_iff in Hab; rewrite Hab; reflexivity.
    - apply Permutation_filter', PS. }
  set (W := flat_map _ G).
  set (RW := rwalk [] L).
  assert (HnRW : NoDup (map fst RW)) by (unfold RW; rewrite rwalk_fst; exact HnL).
  assert (PW : Permutation W RW).
  { apply NoDup_Permutation.
    - apply (NoDup_map_inv fst); unfold W; rewrite flat_map_cwalk_fst; unfold G; rewrite runs_concat.
      apply (Permutation_NoDup (Permutation_map fst (Permutation_sym PS))), HnL.
    - apply (NoDup_map_inv fst), HnRW.
    - intros x; unfold W; rewrite in_flat_map; split.
      + intros [[k g] [Hkg Hx]]; cbn [snd] in Hx; rewrite (HG k g Hkg) in Hx.
        change 0 with (lcount k []) in Hx; rewrite cwalk_filter in Hx; apply filter_In in Hx; exact (proj1 Hx).
      + intros Hx; destruct (rwalk_in _ _ _ Hx) as [y [Hy Ey]].
        assert (HyS : In y (List.concat (map snd G))) by (unfold G; rewrite runs_concat; apply (Permutation_in _ (Permutation_sym PS)), Hy).
        apply in_concat in HyS as [g [Hg Hyg]]; apply in_map_iff in Hg as [[k g'] [Eg Hkg]]; cbn [snd] in Eg; subst g'.
        exists (k, g); split; [exact Hkg|]; cbn [snd]; rewrite (HG k g Hkg).
        change 0 with (lcount k []); rewrite cwalk_filter; apply filter_In; split; [exact Hx|].
        apply (keqb_iff lexp_cmp lexp_cmp_ok); rewrite <- Ey; exact (runs_key lexp_cmp clab lexp_cmp_ok S k g y Hkg Hyg). }
  f_equal; apply (ss_unique (fun a b => N.leb (fst a) (fst b) = true)).
  - intros a b Ha Hb H1 H2; apply (Permutation_in _ (perm_trans (msort_perm _ _) PW)) in Ha, Hb.
    apply (nodup_map_eq fst RW); [exact HnRW|exact Ha|exact Hb|apply N.leb_le in H1, H2; lia].
  - apply (Sorted_StronglySorted (fun a b c (H1 : N.leb (fst a) (fst b) = true) (H2 : N.leb (fst b) (fst c) = true) =>
             proj2 (N.leb_le _ _) (N.le_trans _ _ _ (proj1 (N.leb_le _ _) H1) (proj1 (N.leb_le _ _) H2)))).
    apply msort_sorted; intros a b; apply Nleb_total.
  - apply (ss_impl (fun a b => (fst a < fst b)%N)); [intros a b _ _ H; apply N.leb_le; lia|].
    apply (ss_fst L); [unfold RW; rewrite rwalk_fst; reflexivity|exact HL].
  - exact (perm_trans (msort_perm _ _) PW).
Qed.

(** The chain one cons at a time, position-free. *)
Fixpoint rws (s : list lexp) (X : list (bool * ent)) : list ent :=
  match X with
  | [] => []
  | (b, e) :: X' =>
      if b then Ent (ex e) (lcount (ex e) s) (ec e) :: rws (ex e :: s) X'
      else Ent (ex e) (lcount (ex e) s + ei e) (ec e) :: rws s X'
  end.

Lemma rwalk_rws s L : map (fun it => snd (snd it)) (rwalk s L) = rws s (map snd L).
Proof.
  revert s; induction L as [|[i [b e]] L IH]; intros s; [reflexivity|].
  destruct b; cbn [rwalk rws map snd]; rewrite IH; reflexivity.
Qed.

Lemma rws_app s A B : rws s (A ++ B) = rws s A ++ rws (rev (map (fun be => ex (snd be)) (filter fst A)) ++ s) B.
Proof.
  revert s; induction A as [|[b e] A IH]; intros s; [reflexivity|].
  destruct b; cbn [rws app filter fst snd map rev]; rewrite IH; [rewrite <- app_assoc; reflexivity|reflexivity].
Qed.

Lemma rws_old s es : rws s (map (pair false) es) = map (fun e => Ent (ex e) (lcount (ex e) s + ei e) (ec e)) es.
Proof. induction es as [|e es IH]; cbn [map rws]; [reflexivity|rewrite IH; reflexivity]. Qed.

Definition shift1 (y : lexp) (e : ent) : ent := if lexp_eqb y (ex e) then Ent (ex e) (S (ei e)) (ec e) else e.

Lemma map_ex_shift1 y es : map ex (map (shift1 y) es) = map ex es.
Proof. induction es as [|e es IH]; cbn [map]; [reflexivity|]; rewrite IH; unfold shift1; destruct (lexp_eqb y (ex e)); reflexivity. Qed.

Lemma omap_ent_shift y es : (forall b, In b (map ex es) -> ldec F y b = Some (lexp_eqb y b)) ->
  omap (ent_shift F y) es = Some (map (shift1 y) es).
Proof.
  induction es as [|e es IH]; cbn [omap map In]; intros H; [reflexivity|].
  unfold ent_shift at 1; rewrite H by (left; reflexivity); rewrite IH by (intros b Hb; apply H; right; exact Hb).
  unfold shift1; destruct (lexp_eqb y (ex e)); reflexivity.
Qed.

Lemma nconsl_ref_eq N ch :
  (forall a b, In a (map fst ch) -> In b (map fst ch ++ map ex (snd N)) -> ldec F a b = Some (lexp_eqb a b)) ->
  nconsl_ref F N ch =
  Some (map (fun m => Mono (mc m) (ma m) (mt m) (rev (map fst ch) ++ mk m)) (fst N),
        rws [] (map (fun yp => (true, Ent (fst yp) 0 (snd yp))) (rev ch) ++ map (pair false) (snd N))).
Proof.
  revert N; induction ch as [|[y p] ch IH]; intros [ms es] H; cbn [nconsl_ref].
  - clear H; cbn [map rev app fst snd]; rewrite rws_old; f_equal; f_equal.
    + induction ms as [|[c a t k] ms IHm]; cbn; congruence.
    + induction es as [|[x i c] es IHe]; cbn in *; congruence.
  - unfold ncons at 1; cbn [fst snd].
    rewrite omap_ent_shift by (intros b Hb; apply H; [left; reflexivity|apply in_or_app; right; exact Hb]).
    rewrite IH.
    2:{ intros a b Ha Hb; apply H; [right; exact Ha|].
        cbn [snd map] in Hb; rewrite map_ex_shift1 in Hb; apply in_app_or in Hb as [Hb|[<-|Hb]]; cbn [map In].
        - right; apply in_or_app; left; exact Hb.
        - left; reflexivity.
        - right; apply in_or_app; right; exact Hb. }
    cbn [fst snd]; f_equal; f_equal.
    + rewrite map_map; apply map_ext; intros m; cbn [rev map fst mc ma mt mk]; rewrite <- app_assoc; reflexivity.
    + cbn [rev]; rewrite map_app, <- app_assoc, !(rws_app [] (map _ (rev ch))); f_equal.
      cbn [map app rws fst snd ex ei ec]; rewrite !rws_old, Nat.add_0_r; f_equal.
      rewrite map_map; apply map_ext; intros e; unfold shift1; cbn [lcount]; rewrite (lexp_eqb_sym (ex e) y).
      destruct (lexp_eqb y (ex e)); cbn [ex ei ec]; f_equal; lia.
Qed.

Lemma nconsl_eq N ch : nconsl F N ch = nconsl_ref F N ch.
Proof.
  unfold nconsl; destruct ch as [|yp ch]; [reflexivity|].
  destruct (decided_fast F _) eqn:Hd; [|reflexivity]; apply decided_fast_ok in Hd.
  rewrite (nconsl_ref_eq N (yp :: ch)) by (intros a b Ha Hb; apply (ldec_lexp _ _ _ Hd); [apply in_or_app; left; exact Ha|exact Hb]).
  cbv zeta; rewrite <- rev_alt; f_equal; f_equal.
  rewrite chain_ents_spec, rwalk_rws; unfold chain_items; rewrite map_snd_index_from, <- rev_alt; reflexivity.
Qed.

Fixpoint chden (u : use) (ch : list (lexp * poly)) : use :=
  match ch with [] => u | (y, p) :: ch' => chden (ucons u (lab y) (pden p)) ch' end.

Lemma nconsl_sound ρ N ch N' : nconsl F N ch = Some N' -> nden' ρ N' = chden (nden' ρ N) ch.
Proof.
  rewrite nconsl_eq; revert N; induction ch as [|[y p] ch IH]; intros N; cbn [nconsl_ref chden].
  - intros H; injection H as <-; reflexivity.
  - destruct (ncons F N y p) as [N1|] eqn:E; [|discriminate]; intros H; rewrite (IH _ H), (ncons_sound _ _ _ _ _ E); reflexivity.
Qed.

Lemma vnormc_base B ch N u : nconsl F B ch = Some N -> nden B = u -> nden N = chden u ch.
Proof. intros H <-; unfold nden; apply nconsl_sound, H. Qed.

Lemma vnorm_sound_both :
  (forall e ch N, vnormc F e ch = Some N -> nden N = chden (vden e) ch) /\ (forall s p, snorm F s = Some p -> pden p = sden s).
Proof.
  apply (vexp_mutual
           (fun e => forall ch N, vnormc F e ch = Some N -> nden N = chden (vden e) ch)
           (fun s => forall p, snorm F s = Some p -> pden p = sden s));
    cbn [vnormc snorm vden sden].
  - intros n ch N H; apply (vnormc_base _ _ _ _ H).
    unfold nden, nden', mden', ρ0; cbn [fst snd usum mc ma mt mk shifts resid bden]; rewrite !uadd_zero_r, pden_one, uscale_one; reflexivity.
  - intros ch N H; apply (vnormc_base _ _ _ _ H); unfold nden, nden'; cbn [fst snd usum]; apply uadd_zero_l.
  - intros a IHa b IHb ch N; destruct (vnormc F a []) as [A|] eqn:Ea, (vnormc F b []) as [B|] eqn:Eb;
      intros H; lazy beta iota in H; try discriminate H.
    apply (vnormc_base _ _ _ _ H); unfold nden; rewrite nadd_sound; f_equal; [exact (IHa [] A Ea)|exact (IHb [] B Eb)].
  - intros s IHs e IHe ch N; destruct (snorm F s) as [p|] eqn:Es, (vnormc F e []) as [M|] eqn:Em;
      intros H; lazy beta iota in H; try discriminate H.
    apply (vnormc_base _ _ _ _ H); unfold nden; rewrite nscale_sound; f_equal; [exact (IHs p eq_refl)|exact (IHe [] M Em)].
  - intros e IHe x s IHs ch N; destruct (snorm F s) as [p|] eqn:Es; [|discriminate].
    intros H; rewrite (IHe _ _ H); cbn [chden]; rewrite (IHs p eq_refl); reflexivity.
  - intros x e IHe ch N; destruct (vnormc F e []) as [M|] eqn:Em; intros H; lazy beta iota in H; [|discriminate H].
    destruct (ntail F M x) as [B|] eqn:Et; [|discriminate H].
    apply (vnormc_base _ _ _ _ H); rewrite (ntail_sound _ _ _ Et), (IHe [] M Em); reflexivity.
  - intros v ch N; destruct (xnorm F v) as [B|] eqn:Ex; intros H; lazy beta iota in H; [|discriminate H].
    apply (vnormc_base _ _ _ _ H); apply xnorm_sound, Ex.
  - intros n p H; injection H as <-; apply pden_atom.
  - intros p H; injection H as <-; reflexivity.
  - intros p H; injection H as <-; apply pden_one.
  - intros a IHa b IHb p; destruct (snorm F a) as [q|], (snorm F b) as [r|]; try discriminate; intros H; injection H as <-.
    rewrite pden_padd, (IHa q eq_refl), (IHb r eq_refl); reflexivity.
  - intros a IHa b IHb p; destruct (snorm F a) as [q|], (snorm F b) as [r|]; try discriminate; intros H; injection H as <-.
    rewrite pden_pmul, (IHa q eq_refl), (IHb r eq_refl); reflexivity.
  - intros x e IHe p; destruct (vnormc F e []) as [M|] eqn:Em; [|discriminate]; intros H.
    rewrite (nhead_sound _ _ _ H), (IHe [] M Em); reflexivity.
Qed.

Lemma vnorm_sound e N : vnorm F e = Some N -> nden N = vden e.
Proof. apply (proj1 vnorm_sound_both e []). Qed.

Lemma snorm_sound s p : snorm F s = Some p -> pden p = sden s.
Proof. apply vnorm_sound_both. Qed.

(** *** Independent atoms *)

Lemma expand1_ma y m m' e : expand1 F y m = Some (m', e) -> ma m' = ma m.
Proof.
  unfold expand1; destruct (kcount F y (mk m)), (kcount F y (mt m)); try discriminate; intros H; injection H as <- _; reflexivity.
Qed.

Lemma expand1_sound y m m' e : expand1 F y m = Some (m', e) -> mden m = uadd (mden m') (eden e).
Proof.
  unfold expand1; destruct (kcount F y (mk m)) as [n|] eqn:En, (kcount F y (mt m)) as [k|] eqn:Ek; try discriminate.
  intros H; injection H as <- <-; unfold mden, mden', eden, ρ0; cbn [mc ma mt mk ex ei ec shifts resid].
  rewrite pden_pmul, pden_atom, <- uscale_uscale, <- uscale_uadd; f_equal.
  rewrite <- (ucons_utail (lab y) (resid (mt m) (bden (ma m)))) at 1.
  rewrite (kcount_head _ _ _ _ Ek), ucons_split, shifts_uadd, shifts_uscale, (kcount_delta _ _ _ En), shifts_ucons0; reflexivity.
Qed.

Lemma expand_sound d m m' es : expand F d m = Some (m', es) -> mden m = uadd (mden m') (usum eden es) /\ ma m' = ma m.
Proof.
  revert m m' es; induction d as [|y d IH]; intros m m' es; cbn [expand].
  - intros H; injection H as <- <-; cbn [usum]; rewrite uadd_zero_r; split; reflexivity.
  - destruct (expand1 F y m) as [[m1 e]|] eqn:E1; [|discriminate].
    destruct (expand F d m1) as [[m2 es2]|] eqn:E2; [|discriminate]; intros H; injection H as <- <-.
    destruct (IH _ _ _ E2) as [H1 H2]; rewrite (expand1_sound _ _ _ _ E1), H1, (expand1_ma _ _ _ _ E1) in *.
    cbn [usum]; split; [|exact H2]; rewrite <- !uadd_assoc, (uadd_comm (usum eden es2)); reflexivity.
Qed.

Lemma sort_mono_sound m : mden (sort_mono m) = mden m.
Proof.
  unfold mden, mden', ρ0, sort_mono; cbn [mc ma mt mk].
  rewrite (resid_perm (lsort (mt m)) (mt m)) by apply msort_perm.
  rewrite (shifts_perm (lsort (mk m)) (mk m)) by apply msort_perm; reflexivity.
Qed.

Lemma mden_perm c a τ τ' κ κ' : Permutation τ τ' -> Permutation κ κ' -> mden (Mono c a τ κ) = mden (Mono c a τ' κ').
Proof. intros H1 H2; unfold mden, mden', ρ0; cbn [mc ma mt mk]; rewrite (resid_perm _ _ _ H1), (shifts_perm _ _ _ H2); reflexivity. Qed.

(** Labels decided, counted syntactically. *)
Lemma ldec_self L y : decided F L = true -> In y L -> ldec F y y = Some true.
Proof.
  intros Hd Hy; unfold decided in Hd; rewrite forallb_forall in Hd; specialize (Hd y Hy); rewrite forallb_forall in Hd.
  specialize (Hd y Hy); destruct (ldec F y y) as [b|] eqn:E; [|discriminate].
  apply ldec_spec in E; rewrite String.eqb_refl in E; subst; reflexivity.
Qed.

Lemma kcount_lcount L y κ : decided F L = true -> In y L -> (forall x, In x κ -> In x L) -> kcount F y κ = Some (lcount y κ).
Proof.
  intros Hd Hy; induction κ as [|x κ IH]; intros Hκ; [reflexivity|]; cbn [kcount lcount].
  assert (Hx : In x L) by (apply Hκ; left; reflexivity).
  rewrite IH by (intros z Hz; apply Hκ; right; exact Hz).
  unfold decided in Hd; rewrite forallb_forall in Hd; specialize (Hd y Hy); rewrite forallb_forall in Hd; specialize (Hd x Hx).
  destruct (ldec F y x) as [[]|] eqn:E; [| |discriminate].
  - apply ldec_true in E; subst; rewrite (proj2 (lexp_eqb_eq x x) eq_refl); reflexivity.
  - destruct (lexp_eqb y x) eqn:E2; [|reflexivity]; apply lexp_eqb_eq in E2; subst.
    apply ldec_spec in E; rewrite String.eqb_refl in E; discriminate.
Qed.

Lemma lcount_app y l1 l2 : lcount y (l1 ++ l2) = lcount y l1 + lcount y l2.
Proof. induction l1 as [|x l1 IH]; cbn [lcount app]; [reflexivity|destruct (lexp_eqb y x); rewrite IH; reflexivity]. Qed.

Lemma lcount_repeat_ne y x n : x <> y -> lcount y (repeat x n) = 0.
Proof.
  intros Hne; induction n as [|n IH]; cbn [repeat lcount]; [reflexivity|].
  destruct (lexp_eqb y x) eqn:E; [apply lexp_eqb_eq in E; congruence|exact IH].
Qed.

Lemma keqb_lexp z y : keqb lexp_cmp z y = lexp_eqb y z.
Proof.
  apply eq_iff_eq_true; rewrite (keqb_iff lexp_cmp lexp_cmp_ok), lexp_eqb_eq; split; intros; congruence.
Qed.

Lemma ntag_map y t t' l :
  List.length (filter (fun p => Nat.eqb (snd p) t) (filter (fun p => keqb lexp_cmp (fst p) y) (map (fun z => (z, t')) l)))
  = if Nat.eqb t' t then lcount y l else 0.
Proof.
  induction l as [|z l IH]; cbn [map filter lcount fst snd]; [destruct (Nat.eqb t' t); reflexivity|].
  rewrite keqb_lexp; destruct (lexp_eqb y z); cbn [filter snd]; [|exact IH].
  destruct (Nat.eqb t' t); cbn [List.length]; rewrite IH; reflexivity.
Qed.

Lemma length_filter_perm {X} (f : X -> bool) l l' : Permutation l l' -> List.length (filter f l) = List.length (filter f l').
Proof. intros H; apply Permutation_length, Permutation_filter', H. Qed.

Lemma counts3_spec d κ τ :
  NoDup (map fst (counts3 d κ τ)) /\
  forall y c0 c1 c2, In (y, (c0, c1, c2)) (counts3 d κ τ) <->
                     In y (d ++ κ ++ τ) /\ c0 = lcount y d /\ c1 = lcount y κ /\ c2 = lcount y τ.
Proof.
  set (its := map (fun y => (y, 0)) d ++ map (fun y => (y, 1)) κ ++ map (fun y => (y, 2)) τ).
  assert (Hc : forall y g t, In (y, g) (kgroup lexp_cmp fst its) ->
             ntag t g = (if Nat.eqb 0 t then lcount y d else 0) + ((if Nat.eqb 1 t then lcount y κ else 0) +
                        (if Nat.eqb 2 t then lcount y τ else 0))).
  { intros y g t Hg; unfold ntag; rewrite (length_filter_perm _ _ _ (kgroup_filter lexp_cmp fst lexp_cmp_ok _ _ _ Hg)).
    unfold its; rewrite !filter_app, !length_app, !ntag_map; reflexivity. }
  unfold counts3; fold its; split.
  - rewrite map_map; apply (kgroup_nodup lexp_cmp fst lexp_cmp_ok).
  - intros y c0 c1 c2; rewrite in_map_iff; split.
    + intros [[y' g] [Eq Hg]]; cbn [fst snd] in Eq; injection Eq as <- <- <- <-.
      rewrite !(Hc y' g) by exact Hg; cbn [Nat.eqb]; rewrite ?Nat.add_0_r; split; [|repeat split].
      destruct (kgroup_nonempty lexp_cmp fst _ _ _ Hg) as [x Hx].
      rewrite <- (kgroup_key lexp_cmp fst lexp_cmp_ok _ _ _ _ Hg Hx).
      apply (kgroup_mem lexp_cmp fst _ _ _ _ Hg) in Hx; unfold its in Hx.
      apply in_app_or in Hx as [Hx|Hx]; [|apply in_app_or in Hx as [Hx|Hx]]; apply in_map_iff in Hx as [z [<- Hz]]; cbn [fst];
        rewrite ?in_app_iff; auto.
    + intros [Hy [-> [-> ->]]].
      assert (Hx : exists x, In x its /\ fst x = y).
      { rewrite !in_app_iff in Hy; destruct Hy as [Hy|[Hy|Hy]];
          [exists (y, 0)|exists (y, 1)|exists (y, 2)]; split; try reflexivity; unfold its; rewrite !in_app_iff;
          [left|right; left|right; right]; apply in_map_iff; exists y; split; auto. }
      destruct Hx as [x [Hx <-]]; destruct (kgroup_in lexp_cmp fst lexp_cmp_ok _ _ Hx) as [g [Hg _]].
      exists (fst x, g); split; [|exact Hg]; cbn [fst snd]; rewrite !(Hc (fst x) g) by exact Hg; cbn [Nat.eqb]; rewrite ?Nat.add_0_r; reflexivity.
Qed.

Lemma counts_spec Y κ :
  NoDup (map fst (counts Y κ)) /\ forall y c, In (y, c) (counts Y κ) <-> In y (Y ++ κ) /\ c = lcount y κ.
Proof.
  destruct (counts3_spec Y κ []) as [Hn Hs]; unfold counts; split.
  - rewrite map_map; exact Hn.
  - intros y c; rewrite in_map_iff; split.
    + intros [[y' [[c0 c1] c2]] [Eq Hin]]; cbn [fst snd] in Eq; injection Eq as <- <-.
      apply Hs in Hin as [Hin [_ [-> _]]]; rewrite app_nil_r in Hin; split; [exact Hin|reflexivity].
    + intros [Hy ->]; exists (y, (lcount y Y, lcount y κ, lcount y [])); split; [reflexivity|].
      apply Hs; rewrite app_nil_r; repeat split; exact Hy.
Qed.

(** [expand], its labels decided. *)
Lemma expand_rep_sound L c a y n k j τ κ : decided F L = true -> In y L ->
  kcount F y κ = Some n -> kcount F y τ = Some k ->
  mden (Mono c a τ κ) = uadd (mden (Mono c a (repeat y j ++ τ) (repeat y j ++ κ))) (usum eden (expand_rep c a y n k j)).
Proof.
  intros Hd Hy; pose proof (ldec_self L y Hd Hy) as Hyy.
  revert n k τ κ; induction j as [|j IH]; intros n k τ κ En Ek; cbn [repeat app expand_rep usum].
  - rewrite uadd_zero_r; reflexivity.
  - assert (E1 : expand1 F y (Mono c a τ κ) = Some (Mono c a (y :: τ) (y :: κ), Ent y n (pmul c [[SH a y k]])))
      by (unfold expand1; cbn [mk mt mc ma]; rewrite En, Ek; reflexivity).
    rewrite (expand1_sound _ _ _ _ E1).
    rewrite (IH (S n) (S k) (y :: τ) (y :: κ)) by (cbn [kcount]; rewrite Hyy, ?En, ?Ek; reflexivity).
    rewrite (mden_perm c a (repeat y j ++ y :: τ) (y :: repeat y j ++ τ) (repeat y j ++ y :: κ) (y :: repeat y j ++ κ))
      by (symmetry; apply Permutation_middle).
    rewrite <- uadd_assoc, (uadd_comm (usum eden _)); reflexivity.
Qed.

Lemma plan_sound L c a P τ κ : decided F L = true ->
  (forall yc, In yc P -> In (fst yc) L) -> NoDup (map fst P) ->
  (forall yc, In yc P -> snd (fst (snd yc)) = lcount (fst yc) κ /\ snd (snd yc) = lcount (fst yc) τ) ->
  (forall x, In x κ -> In x L) -> (forall x, In x τ -> In x L) ->
  mden (Mono c a τ κ) = uadd (mden (Mono c a (plan_rep P ++ τ) (plan_rep P ++ κ))) (usum eden (plan_ents c a P)).
Proof.
  intros Hd; revert τ κ; induction P as [|[y [[c0 c1] c2]] P IH]; intros τ κ HL Hn Hc Hκ Hτ.
  - cbn [plan_rep plan_ents flat_map app usum]; rewrite uadd_zero_r; reflexivity.
  - change (plan_rep ((y, (c0, c1, c2)) :: P)) with (repeat y c0 ++ plan_rep P).
    change (plan_ents c a ((y, (c0, c1, c2)) :: P)) with (expand_rep c a y c1 c2 c0 ++ plan_ents c a P).
    destruct (Hc _ (or_introl eq_refl)) as [E1 E2]; cbn [fst snd] in E1, E2.
    assert (Hy : In y L) by apply (HL _ (or_introl eq_refl)).
    inversion Hn as [|? ? Hy' Hn']; subst.
    rewrite (expand_rep_sound L c a y (lcount y κ) (lcount y τ) c0 τ κ Hd Hy) by (apply (kcount_lcount L); assumption).
    assert (Hr : forall x, In x (repeat y c0) -> In x L) by (intros x Hx; apply repeat_spec in Hx; subst; exact Hy).
    rewrite (IH (repeat y c0 ++ τ) (repeat y c0 ++ κ)).
    + rewrite usum_app, (mden_perm c a (plan_rep P ++ repeat y c0 ++ τ) ((repeat y c0 ++ plan_rep P) ++ τ)
                                    (plan_rep P ++ repeat y c0 ++ κ) ((repeat y c0 ++ plan_rep P) ++ κ))
        by (rewrite !app_assoc; apply Permutation_app_tail, Permutation_app_comm).
      rewrite <- !uadd_assoc, (uadd_comm (usum eden (plan_ents c a P))); reflexivity.
    + intros yc H; apply HL; right; exact H.
    + exact Hn'.
    + intros yc H; destruct (Hc yc (or_intror H)) as [H1 H2]; rewrite !lcount_app, (lcount_repeat_ne (fst yc) y c0); [split; assumption|];
        intros E; apply Hy'; rewrite E; apply in_map, H.
    + intros x Hx; apply in_app_or in Hx as [Hx|Hx]; [apply Hr, Hx|apply Hκ, Hx].
    + intros x Hx; apply in_app_or in Hx as [Hx|Hx]; [apply Hr, Hx|apply Hτ, Hx].
Qed.

Lemma expand_fast_sound d m : decided F (d ++ mk m ++ mt m) = true ->
  mden m = uadd (mden (fst (expand_fast d m))) (usum eden (snd (expand_fast d m))).
Proof.
  intros Hd; destruct m as [c a τ κ]; unfold expand_fast; cbn [fst snd mc ma mt mk] in *.
  destruct (counts3_spec d κ τ) as [Hn Hs].
  apply (plan_sound (d ++ κ ++ τ)); try assumption.
  - intros [y [[c0 c1] c2]] H; apply Hs in H as [H _]; exact H.
  - intros [y [[c0 c1] c2]] H; apply Hs in H as [_ [_ [E1 E2]]]; split; assumption.
  - intros x Hx; rewrite !in_app_iff; auto.
  - intros x Hx; rewrite !in_app_iff; auto.
Qed.

Lemma expand'_sound d m m' es : expand' F d m = Some (m', es) -> mden m = uadd (mden m') (usum eden es) /\ ma m' = ma m.
Proof.
  unfold expand'; destruct d as [|y d'].
  - intros H; injection H as <- <-; cbn [usum]; rewrite uadd_zero_r; split; reflexivity.
  - destruct (decided_fast F _) eqn:E; [|apply expand_sound].
    intros H; injection H as Hm Hes; rewrite <- Hm, <- Hes; split; [apply expand_fast_sound, decided_fast_ok, E|reflexivity].
Qed.

Lemma canon_mono_sound τ m m' es :
  canon_mono F τ m = Some (m', es) -> mden m = uadd (mden m') (usum eden es) /\ mt m' = τ /\ ma m' = ma m.
Proof.
  unfold canon_mono; destruct (expand' F _ m) as [[m1 es1]|] eqn:E; [|discriminate].
  destruct (list_eqb lexp_eqb (mt (sort_mono m1)) τ) eqn:Eq; [|discriminate].
  intros H; injection H as <- <-; destruct (expand'_sound _ _ _ _ E) as [H1 H2].
  rewrite H1, <- sort_mono_sound; split; [reflexivity|split; [|exact H2]].
  apply (list_eqb_eq _ (fun a b H => proj1 (lexp_eqb_eq a b) H)) in Eq; exact Eq.
Qed.

Lemma canon_walk_cons ts a τ i m ms :
  canon_walk F ((a, τ) :: ts) ((i, m) :: ms) =
  if batom_eqb (ma m) a then
    match canon_mono F τ m, canon_walk F ((a, τ) :: ts) ms with Some r, Some rs => Some ((i, r) :: rs) | _, _ => None end
  else canon_walk F ts ((i, m) :: ms).
Proof. reflexivity. Qed.

Lemma canon_walk_sound ts ms rs : canon_walk F ts ms = Some rs ->
  Forall2 (fun im ir => fst ir = fst im /\ exists τ, In (ma (snd im), τ) ts /\ canon_mono F τ (snd im) = Some (snd ir)) ms rs.
Proof.
  revert ms rs; induction ts as [|[a τ] ts IH]; intros ms rs.
  - destruct ms; [intros H; injection H as <-; constructor|discriminate].
  - revert rs; induction ms as [|[i m] ms IHm]; intros rs; [intros H; injection H as <-; constructor|].
    rewrite canon_walk_cons; destruct (batom_eqb (ma m) a) eqn:Ea.
    + destruct (canon_mono F τ m) as [r|] eqn:Er; [|discriminate].
      destruct (canon_walk F ((a, τ) :: ts) ms) as [rs'|]; [|discriminate]; intros H; injection H as <-.
      constructor; [|apply IHm; reflexivity].
      split; [reflexivity|exists τ; split; [|exact Er]]; apply batom_eqb_eq in Ea; cbn [snd]; rewrite Ea; left; reflexivity.
    + intros H; apply IH in H; revert H; apply Forall2_impl.
      intros im ir [H1 [τ' [H2 H3]]]; split; [exact H1|exists τ'; split; [right; exact H2|exact H3]].
Qed.

Lemma Forall2_in_r {X Y} (P : X -> Y -> Prop) l1 l2 y : Forall2 P l1 l2 -> In y l2 -> exists x, In x l1 /\ P x y.
Proof.
  induction 1 as [|x y' l1 l2 Hxy _ IH]; [intros []|intros [<-|Hy]].
  - exists x; split; [left; reflexivity|exact Hxy].
  - destruct (IH Hy) as [x' [Hx' Hp]]; exists x'; split; [right; exact Hx'|exact Hp].
Qed.

Lemma batom_find_nodup a τ ts : NoDup (map fst ts) -> In (a, τ) ts -> batom_find a ts = τ.
Proof.
  induction ts as [|[b σ] ts IH]; [intros _ []|]; intros Hn Hin; cbn [batom_find]; cbn [map fst] in Hn.
  inversion Hn as [|? ? Hb Hn']; subst; destruct Hin as [Eq|Hin].
  - injection Eq as <- <-; rewrite batom_eqb_refl; reflexivity.
  - destruct (batom_eqb a b) eqn:E; [|apply IH; assumption].
    apply batom_eqb_eq in E; subst; exfalso; apply Hb, in_map_iff; exists (b, τ); split; [reflexivity|exact Hin].
Qed.

Lemma taus_nodup ms : NoDup (map fst (taus ms)).
Proof. unfold taus; rewrite map_map; exact (kgroup_nodup batom_cmp ma batom_cmp_ok ms). Qed.

Lemma canon_sound ts N C : NoDup (map fst ts) ->
  canon F ts N = Some C -> nden C = nden N /\ forall m, In m (fst C) -> mt m = batom_find (ma m) ts.
Proof.
  intros Hts; unfold canon.
  set (ims := msort _ (index_from 0%N (fst N))).
  destruct (canon_walk F ts ims) as [l|] eqn:E; [|discriminate].
  intros H; injection H as <-; apply canon_walk_sound in E.
  set (l' := map snd (msort _ l)).
  assert (Pl : Permutation l' (map snd l)) by (apply Permutation_map, msort_perm).
  assert (Pm : Permutation (map snd ims) (fst N)) by (unfold ims; rewrite (Permutation_map snd (msort_perm _ _)), map_snd_index_from; reflexivity).
  assert (G : usum mden (map snd ims) = uadd (usum mden (map fst (map snd l))) (usum eden (flat_map snd (map snd l)))).
  { clear Pm Pl l'; induction E as [|im [i' [m' es]] ims' l0 [_ [τ [_ Hc]]] _ IH]; cbn [map flat_map usum fst snd] in *.
    - rewrite uadd_zero_l; reflexivity.
    - destruct (canon_mono_sound _ _ _ _ Hc) as [H1 _]; rewrite usum_app, H1, IH.
      rewrite <- !uadd_assoc; f_equal; rewrite !uadd_assoc; f_equal; apply uadd_comm. }
  unfold nden, nden'; cbn [fst snd]; split.
  - rewrite usum_app; fold mden.
    rewrite (usum_perm _ _ _ (Permutation_map fst Pl)), (usum_perm _ _ _ (Permutation_flat_map snd Pl)).
    rewrite <- (usum_perm _ _ _ Pm), G, <- uadd_assoc; reflexivity.
  - intros m Hm; apply (Permutation_in _ (Permutation_map fst Pl)) in Hm.
    rewrite map_map in Hm; apply in_map_iff in Hm as [ir [<- Hir]].
    destruct (Forall2_in_r _ _ _ _ E Hir) as [im [_ [_ [τ [Hin Hc]]]]].
    destruct ir as [i [m' es]]; cbn [fst snd] in *.
    destruct (canon_mono_sound _ _ _ _ Hc) as [_ [H2 H3]]; rewrite H2, H3; symmetry; apply batom_find_nodup; assumption.
Qed.

(** *** The forms of independent atoms

    [cden ρ N]: each atom given the value [ρ a], whatever its tails (in
    a canonical form they are the same everywhere). *)

Definition cden (ρ : batom -> use) (N : nf) : use := nden' (fun a _ => ρ a) N.

Lemma cden_canon ts N :
  (forall m, In m (fst N) -> mt m = batom_find (ma m) ts) ->
  nden N = cden (fun a => resid (batom_find a ts) (bden a)) N.
Proof.
  intros H; unfold nden, cden, nden'; f_equal; apply usum_ext; intros m Hm.
  unfold mden', ρ0; rewrite (H m Hm); reflexivity.
Qed.

(** *** Pointwise *)

Fixpoint scount (z : label) (κ : list lexp) : nat :=
  match κ with [] => 0 | y :: κ' => if String.eqb (lab y) z then S (scount z κ') else scount z κ' end.

Lemma vget_shifts κ v z i :
  vget (shifts κ v) z i = if Nat.leb (scount z κ) i then vget v z (i - scount z κ) else rzero.
Proof.
  revert i; induction κ as [|y κ IH]; intros i; cbn [shifts scount]; [rewrite Nat.sub_0_r; reflexivity|].
  rewrite vget_ucons; destruct (String.eqb_spec (lab y) z) as [<-|]; [destruct i as [|i]; [reflexivity|]|apply IH].
  rewrite IH; reflexivity.
Qed.

Fixpoint rsum {A} (f : A -> R) (l : list A) : R := match l with [] => rzero | x :: l' => radd (f x) (rsum f l') end.

Lemma vget_usum {A} (f : A -> use) l z i : vget (usum f l) z i = rsum (fun x => vget (f x) z i) l.
Proof. induction l as [|x l IH]; cbn [usum rsum]; [apply vget_uzero|rewrite vget_uadd, IH; reflexivity]. Qed.

Definition mval (ρ : batom -> use) (z : label) (i : nat) (m : mono) : R :=
  rmul (pden (mc m)) (if Nat.leb (scount z (mk m)) i then vget (ρ (ma m)) z (i - scount z (mk m)) else rzero).

Definition evl (z : label) (i : nat) (e : ent) : R :=
  if String.eqb (lab (ex e)) z && Nat.eqb i (ei e) then pden (ec e) else rzero.

Lemma rsum_ext {A} (f g : A -> R) l : (forall x, In x l -> f x = g x) -> rsum f l = rsum g l.
Proof. induction l as [|x l IH]; cbn [rsum In]; intros H; [reflexivity|rewrite H, IH; auto]. Qed.

Lemma vget_cden ρ N z i : vget (cden ρ N) z i = radd (rsum (mval ρ z i) (fst N)) (rsum (evl z i) (snd N)).
Proof.
  unfold cden, nden'; rewrite vget_uadd, !vget_usum; f_equal; apply rsum_ext; intros x _.
  - unfold mden', mval; rewrite vget_uscale, vget_shifts; reflexivity.
  - unfold eden, evl; rewrite vget_uscale, vget_udelta; destruct (_ && _); [apply rmul_one_r|apply rmul_zero_r].
Qed.

(** *** Sums *)

Lemma rsum_app {A} (f : A -> R) l1 l2 : rsum f (l1 ++ l2) = radd (rsum f l1) (rsum f l2).
Proof. induction l1 as [|x l1 IH]; cbn [rsum app]; [rewrite radd_zero_l; reflexivity|rewrite IH; apply radd_assoc]. Qed.

Lemma rsum_zero {A} (f : A -> R) l : (forall x, In x l -> f x = rzero) -> rsum f l = rzero.
Proof. induction l as [|x l IH]; cbn [rsum In]; intros H; [reflexivity|rewrite H, IH, radd_zero_l; auto]. Qed.

Lemma rsum_plus {A} (f g : A -> R) l : rsum (fun x => radd (f x) (g x)) l = radd (rsum f l) (rsum g l).
Proof.
  induction l as [|x l IH]; cbn [rsum]; [rewrite radd_zero_l; reflexivity|].
  rewrite IH, <- !radd_assoc; f_equal; rewrite !radd_assoc; f_equal; apply radd_comm.
Qed.

Lemma rsum_mul_r {A} (f : A -> R) c l : rsum (fun x => rmul (f x) c) l = rmul (rsum f l) c.
Proof. induction l as [|x l IH]; cbn [rsum]; [rewrite rmul_zero_l; reflexivity|rewrite IH, rmul_add_l; reflexivity]. Qed.

Lemma rsum_filter {A} (p : A -> bool) (f : A -> R) l : rsum (fun x => if p x then f x else rzero) l = rsum f (filter p l).
Proof. induction l as [|x l IH]; cbn [rsum filter]; [reflexivity|]; destruct (p x); cbn [rsum]; rewrite IH; [reflexivity|apply radd_zero_l]. Qed.

Lemma rsum_single {K} (eqbK : K -> K -> bool) (HK : forall a b, eqbK a b = true <-> a = b) (g : K -> R) k0 ks :
  NoDup ks -> In k0 ks -> rsum (fun k => if eqbK k0 k then g k else rzero) ks = g k0.
Proof.
  induction 1 as [|k ks Hn _ IH]; cbn [rsum In]; [intros []|intros [<-|Hk]].
  - rewrite (proj2 (HK k k) eq_refl), rsum_zero, radd_zero_r'; [reflexivity|].
    intros x Hx; destruct (eqbK k x) eqn:E; [apply HK in E; subst; contradiction|reflexivity].
  - rewrite IH by exact Hk; destruct (eqbK k0 k) eqn:E; [apply HK in E; subst; contradiction|apply radd_zero_l].
Qed.

Lemma rsum_group {A K} (eqbK : K -> K -> bool) (HK : forall a b, eqbK a b = true <-> a = b) (key : A -> K) (f : A -> R) l ks :
  NoDup ks -> (forall x, In x l -> In (key x) ks) ->
  rsum f l = rsum (fun k => rsum f (filter (fun x => eqbK (key x) k) l)) ks.
Proof.
  intros Hks; induction l as [|x l IH]; intros Hl; cbn [rsum filter].
  - symmetry; apply rsum_zero; reflexivity.
  - rewrite IH by (intros y Hy; apply Hl; right; exact Hy).
    transitivity (rsum (fun k => radd (if eqbK (key x) k then f x else rzero) (rsum f (filter (fun x => eqbK (key x) k) l))) ks).
    + rewrite rsum_plus, (rsum_single eqbK HK (fun _ => f x)); [reflexivity|exact Hks|apply Hl; left; reflexivity].
    + apply rsum_ext; intros k _; destruct (eqbK (key x) k); cbn [rsum]; [reflexivity|apply radd_zero_l].
Qed.

Lemma pden_psum_map {A} (g : A -> poly) l : pden (psum (map g l)) = rsum (fun x => pden (g x)) l.
Proof. rewrite pden_psum; induction l as [|x l IH]; cbn; [reflexivity|rewrite IH; reflexivity]. Qed.

Lemma filter_filter' {A} (p q : A -> bool) l : filter q (filter p l) = filter (fun x => p x && q x) l.
Proof. induction l as [|x l IH]; cbn; [reflexivity|]; destruct (p x); cbn; [destruct (q x)|]; rewrite ?IH; reflexivity. Qed.

(** *** Lists of labels, atoms and positions *)

Lemma dedup_in {A} (eqb : A -> A -> bool) (Heq : forall a b, eqb a b = true <-> a = b) x l : In x (dedup eqb l) <-> In x l.
Proof.
  induction l as [|y l IH]; cbn [dedup In]; [reflexivity|].
  destruct (existsb (eqb y) l) eqn:E; cbn [In]; rewrite IH; [|reflexivity].
  split; [auto|intros [<-|H]; [|exact H]].
  apply existsb_exists in E as [z [Hz Ez]]; apply Heq in Ez; subst; exact Hz.
Qed.

Lemma dedup_nodup {A} (eqb : A -> A -> bool) (Heq : forall a b, eqb a b = true <-> a = b) l : NoDup (dedup eqb l).
Proof.
  induction l as [|y l IH]; cbn [dedup]; [constructor|].
  destruct (existsb (eqb y) l) eqn:E; [exact IH|constructor; [|exact IH]].
  rewrite dedup_in by exact Heq; intros Hy.
  assert (H : existsb (eqb y) l = true) by (apply existsb_exists; exists y; split; [exact Hy|apply Heq; reflexivity]).
  congruence.
Qed.

Lemma batom_eqb_iff a b : batom_eqb a b = true <-> a = b.
Proof. split; [apply batom_eqb_eq|intros <-; apply batom_eqb_refl]. Qed.

Lemma lcount_le y κ : lcount y κ <= List.length κ.
Proof. induction κ as [|x κ IH]; cbn; [lia|destruct (lexp_eqb y x); lia]. Qed.

Definition nmaxi (N : nf) : nat := fold_right (fun e acc => Nat.max (ei e) acc) 0 (snd N).

Lemma nmaxi_le N e : In e (snd N) -> ei e <= nmaxi N.
Proof. unfold nmaxi; induction (snd N) as [|e' l IH]; cbn; [intros []|intros [<-|H]; [lia|specialize (IH H); lia]]. Qed.

Lemma nmaxk_le N m : In m (fst N) -> List.length (mk m) <= nmaxk N.
Proof. unfold nmaxk; induction (fst N) as [|m' l IH]; cbn; [intros []|intros [<-|H]; [lia|specialize (IH H); lia]]. Qed.

Lemma rsum_perm {X} (f : X -> R) l l' : Permutation l l' -> rsum f l = rsum f l'.
Proof.
  induction 1; cbn [rsum]; try congruence.
  rewrite !radd_assoc, (radd_comm (f y)); reflexivity.
Qed.

Lemma rsum_map {X Y} (f : Y -> R) (g : X -> Y) l : rsum f (map g l) = rsum (fun x => f (g x)) l.
Proof. induction l as [|x l IH]; cbn; congruence. Qed.

Lemma rsum_flat_map {X Y} (f : Y -> R) (g : X -> list Y) l : rsum f (flat_map g l) = rsum (fun x => rsum f (g x)) l.
Proof. induction l as [|x l IH]; cbn [flat_map rsum]; [reflexivity|rewrite rsum_app, IH; reflexivity]. Qed.

Lemma rsum_concat {X} (f : X -> R) ls : rsum f (List.concat ls) = rsum (rsum f) ls.
Proof. induction ls as [|l ls IH]; cbn [List.concat rsum]; [reflexivity|rewrite rsum_app, IH; reflexivity]. Qed.

(** Summing over the groups is summing over the list. *)
Lemma rsum_kgroup {X K} (kcmp : K -> K -> comparison) (key : X -> K) (f : X -> R) l :
  rsum (fun kg => rsum f (snd kg)) (kgroup kcmp key l) = rsum f l.
Proof. rewrite <- (rsum_perm f _ _ (kgroup_concat kcmp key l)), rsum_concat, rsum_map; reflexivity. Qed.

Lemma rsum_key_one {X K} (eqbK : K -> K -> bool) (HK : forall a b, eqbK a b = true <-> a = b) (key : X -> K) (f : X -> R) l x0 :
  NoDup (map key l) -> In x0 l -> rsum (fun x => if eqbK (key x) (key x0) then f x else rzero) l = f x0.
Proof.
  induction l as [|x l IH]; [intros _ []|]; cbn [map]; intros Hn Hx; inversion Hn as [|? ? Hk Hn']; subst; cbn [rsum].
  destruct Hx as [<-|Hx].
  - rewrite (proj2 (HK _ _) eq_refl), rsum_zero, radd_zero_r'; [reflexivity|].
    intros z Hz; destruct (eqbK (key z) (key x)) eqn:E; [|reflexivity]; apply HK in E; exfalso; apply Hk; rewrite <- E; apply in_map, Hz.
  - rewrite IH by assumption; destruct (eqbK (key x) (key x0)) eqn:E; [|apply radd_zero_l].
    apply HK in E; exfalso; apply Hk; rewrite E; apply in_map, Hx.
Qed.

Lemma rsum_counts Y κ y (f : nat -> R) :
  rsum (fun yc => if lexp_eqb (fst yc) y then f (snd yc) else rzero) (counts Y κ) =
  if existsb (lexp_eqb y) (Y ++ κ) then f (lcount y κ) else rzero.
Proof.
  destruct (counts_spec Y κ) as [Hn Hs].
  destruct (existsb (lexp_eqb y) (Y ++ κ)) eqn:E.
  - assert (Hin : In (y, lcount y κ) (counts Y κ)).
    { apply Hs; split; [|reflexivity]; apply existsb_exists in E as [z [Hz Ez]]; apply lexp_eqb_eq in Ez; subst; exact Hz. }
    apply (rsum_key_one lexp_eqb lexp_eqb_eq fst (fun yc => f (snd yc)) _ _ Hn Hin).
  - apply rsum_zero; intros [z c] Hz; cbn [fst snd]; destruct (lexp_eqb z y) eqn:Ez; [|reflexivity].
    apply lexp_eqb_eq in Ez; subst; apply Hs in Hz as [Hz _]; exfalso.
    assert (existsb (lexp_eqb y) (Y ++ κ) = true) by (apply existsb_exists; exists y; split; [exact Hz|apply lexp_eqb_eq; reflexivity]).
    congruence.
Qed.

Lemma lcount_notin y l : ~ In y l -> lcount y l = 0.
Proof.
  induction l as [|x l IH]; intros H; cbn [lcount]; [reflexivity|].
  destruct (lexp_eqb y x) eqn:E; [apply lexp_eqb_eq in E; subst; exfalso; apply H; left; reflexivity|].
  apply IH; intros Hy; apply H; right; exact Hy.
Qed.

(** *** Keys of the conditions *)

Lemma ckey_cmp_ok : cmp_ok ckey_cmp.
Proof.
  destruct (prod_cmp_ok _ _ lexp_cmp_ok nat_cmp_ok) as [E1 [S1 T1]].
  destruct (prod_cmp_ok _ _ batom_cmp_ok (prod_cmp_ok _ _ lexp_cmp_ok nat_cmp_ok)) as [E2 [S2 T2]].
  destruct batom_cmp_ok as [E3 [S3 T3]].
  split; [|split].
  - intros [x i|a y n|a] [x' i'|a' y' n'|a'] H; cbn [ckey_cmp] in H; try discriminate.
    + apply E1 in H; injection H as -> ->; reflexivity.
    + apply E2 in H; injection H as -> -> ->; reflexivity.
    + apply E3 in H; subst; reflexivity.
  - intros [x i|a y n|a] [x' i'|a' y' n'|a']; cbn [ckey_cmp]; try reflexivity; [apply S1|apply S2|apply S3].
  - intros [x i|a y n|a] [x' i'|a' y' n'|a'] [x'' i''|a'' y'' n''|a''] H1 H2; cbn [ckey_cmp] in *;
      try discriminate; try reflexivity; [eapply T1|eapply T2|eapply T3]; eassumption.
Qed.

Definition ckey_eqb (k k' : ckey) : bool :=
  match k, k' with
  | KE x i, KE x' i' => lexp_eqb x x' && Nat.eqb i i'
  | KC a y n, KC a' y' n' => batom_eqb a a' && lexp_eqb y y' && Nat.eqb n n'
  | KT a, KT a' => batom_eqb a a'
  | _, _ => false
  end.

Lemma keqb_ckey k k' : keqb ckey_cmp k k' = ckey_eqb k k'.
Proof.
  apply eq_iff_eq_true; rewrite (keqb_iff ckey_cmp ckey_cmp_ok).
  destruct k as [x i|a y n|a], k' as [x' i'|a' y' n'|a']; cbn [ckey_eqb];
    try (split; intros H; discriminate H).
  - rewrite andb_true_iff, lexp_eqb_eq, Nat.eqb_eq; split; [intros H; injection H as -> ->; auto|intros [-> ->]; reflexivity].
  - rewrite !andb_true_iff, batom_eqb_iff, lexp_eqb_eq, Nat.eqb_eq.
    split; [intros H; injection H as -> -> ->; auto|intros [[-> ->] ->]; reflexivity].
  - rewrite batom_eqb_iff; split; [intros H; injection H as ->; reflexivity|intros ->; reflexivity].
Qed.

(** An item's value: its coefficient if it has the key [k] and is on the
    side [b]. *)
Definition ival (b : bool) (k : ckey) (it : item) : R :=
  if keqb ckey_cmp (fst it) k && Bool.eqb (fst (snd it)) b then pden (snd (snd it)) else rzero.

Lemma mono_items_KE b x i Y p : rsum (ival b (KE x i)) (mono_items Y p) = rzero.
Proof.
  unfold mono_items; cbn [rsum]; rewrite rsum_map; unfold ival; cbn [fst snd].
  rewrite keqb_ckey; cbn [ckey_eqb andb]; rewrite radd_zero_l; apply rsum_zero; intros yc _.
  rewrite keqb_ckey; reflexivity.
Qed.

Lemma mono_items_KT b a Y p : rsum (ival b (KT a)) (mono_items Y p) =
  if Bool.eqb (fst p) b && batom_eqb (ma (snd p)) a then pden (mc (snd p)) else rzero.
Proof.
  unfold mono_items; cbn [rsum]; rewrite rsum_map; unfold ival; cbn [fst snd].
  rewrite keqb_ckey, rsum_zero; [|intros yc _; rewrite keqb_ckey; reflexivity].
  cbn [ckey_eqb]; rewrite radd_zero_r', andb_comm; reflexivity.
Qed.

Lemma mono_items_KC b a y n Y p : rsum (ival b (KC a y n)) (mono_items Y p) =
  if Bool.eqb (fst p) b && batom_eqb (ma (snd p)) a && existsb (lexp_eqb y) (Y ++ mk (snd p)) &&
     Nat.eqb (lcount y (mk (snd p))) n
  then pden (mc (snd p)) else rzero.
Proof.
  unfold mono_items; cbn [rsum]; rewrite rsum_map; unfold ival at 1; cbn [fst snd].
  rewrite keqb_ckey; cbn [ckey_eqb andb]; rewrite radd_zero_l.
  pose (f0 := fun c => if Bool.eqb (fst p) b && batom_eqb (ma (snd p)) a && Nat.eqb c n then pden (mc (snd p)) else rzero).
  rewrite (rsum_ext _ (fun yc => if lexp_eqb (fst yc) y then f0 (snd yc) else rzero)).
  - rewrite (rsum_counts _ _ y f0); unfold f0; destruct (existsb _ _), (Bool.eqb _ _), (batom_eqb _ _); reflexivity.
  - intros yc _; unfold ival, f0; cbn [fst snd]; rewrite keqb_ckey; cbn [ckey_eqb].
    destruct (batom_eqb _ _), (lexp_eqb _ _), (Nat.eqb _ _), (Bool.eqb _ _); reflexivity.
Qed.

Lemma ents_items b b' k es : rsum (ival b k) (map (fun e => (KE (ex e) (ei e), (b', ec e))) es) =
  if Bool.eqb b' b then rsum (fun e => if ckey_eqb (KE (ex e) (ei e)) k then pden (ec e) else rzero) es else rzero.
Proof.
  rewrite rsum_map; destruct (Bool.eqb b' b) eqn:E.
  - apply rsum_ext; intros e _; unfold ival; cbn [fst snd]; rewrite keqb_ckey, E, andb_true_r; reflexivity.
  - apply rsum_zero; intros e _; unfold ival; cbn [fst snd]; rewrite E, andb_false_r; reflexivity.
Qed.

(** *** Exactness

    For two canonical forms whose labels are decided, the coefficient
    conditions, read with a relation [rr] that sums and right
    multiplication respect ([rle] or [=]), hold exactly when the forms
    are related pointwise for every value of their atoms. *)

Section Exact.

Variable rr : R -> R -> Prop.
Hypothesis rr_refl : forall a, rr a a.
Hypothesis rr_add : forall a a' b b', rr a a' -> rr b b' -> rr (radd a b) (radd a' b').
Hypothesis rr_mulr : forall a a' c, rr a a' -> rr (rmul a c) (rmul a' c).

Variables N1 N2 : nf.
Hypothesis Hd : decided F (nlabels N1 ++ nlabels N2) = true.

Let L := nlabels N1 ++ nlabels N2.
Let A := dedup batom_eqb (natoms N1 ++ natoms N2).
Let ns := seq 0 (S (Nat.max (nmaxk N1) (nmaxk N2))).

Lemma lab_eqb_syn a b : In a L -> In b L -> String.eqb (lab a) (lab b) = lexp_eqb a b.
Proof. apply (lab_eqb_decided le F HF L), Hd. Qed.

Lemma nodup_A : NoDup A.
Proof. apply dedup_nodup, batom_eqb_iff. Qed.

Lemma nodup_ns : NoDup ns.
Proof. apply seq_NoDup. Qed.

Lemma nlabels_mk (N : nf) m x : In m (fst N) -> In x (mk m) -> In x (nlabels N).
Proof. intros Hm Hx; unfold nlabels; apply in_or_app; left; apply in_flat_map; exists m; split; assumption. Qed.

Lemma nlabels_ex (N : nf) e : In e (snd N) -> In (ex e) (nlabels N).
Proof. intros He; unfold nlabels; apply in_or_app; right; apply in_map, He. Qed.

Section Side.

Variable N : nf.
Hypothesis HN : forall x, In x (nlabels N) -> In x L.
Hypothesis HA : forall m, In m (fst N) -> In (ma m) A.
Hypothesis Hk : nmaxk N <= Nat.max (nmaxk N1) (nmaxk N2).

Lemma scount_lab y κ : In y L -> (forall x, In x κ -> In x L) -> scount (lab y) κ = lcount y κ.
Proof.
  intros Hy; induction κ as [|x κ IH]; intros Hκ; cbn [scount lcount]; [reflexivity|].
  rewrite (lab_eqb_syn x y (Hκ x (or_introl eq_refl)) Hy), lexp_eqb_sym, IH by (intros z Hz; apply Hκ; right; exact Hz); reflexivity.
Qed.

Lemma scount_fresh z κ : ~ In z (map lab L) -> (forall x, In x κ -> In x L) -> scount z κ = 0.
Proof.
  intros Hz; induction κ as [|x κ IH]; intros Hκ; cbn [scount]; [reflexivity|].
  destruct (String.eqb_spec (lab x) z) as [<-|]; [exfalso; apply Hz, in_map, Hκ; left; reflexivity|].
  apply IH; intros w Hw; apply Hκ; right; exact Hw.
Qed.

Lemma mk_in_L m : In m (fst N) -> forall x, In x (mk m) -> In x L.
Proof. intros Hm x Hx; apply HN, (nlabels_mk N m x Hm Hx). Qed.

Definition Xv (ρ : batom -> use) z i a n : R := if Nat.leb n i then vget (ρ a) z (i - n) else rzero.

Lemma mpart_lab ρ y i : In y L ->
  rsum (mval ρ (lab y) i) (fst N) = rsum (fun a => rsum (fun n => rmul (pden (coef_C N a y n)) (Xv ρ (lab y) i a n)) ns) A.
Proof.
  intros Hy; rewrite (rsum_group batom_eqb batom_eqb_iff ma _ _ A nodup_A HA).
  apply rsum_ext; intros a _.
  rewrite (rsum_group Nat.eqb (fun a b => Nat.eqb_eq a b) (fun m => lcount y (mk m)) _ _ ns nodup_ns).
  - apply rsum_ext; intros n _; unfold coef_C; rewrite pden_psum_map, <- rsum_mul_r, filter_filter'.
    apply rsum_ext; intros m Hm; apply filter_In in Hm as [Hm Hp]; apply andb_prop in Hp as [H1 H2].
    apply batom_eqb_eq in H1; apply Nat.eqb_eq in H2.
    unfold mval, Xv; rewrite (scount_lab y (mk m) Hy (mk_in_L m Hm)), H2, H1; reflexivity.
  - intros m Hm; apply filter_In in Hm as [Hm _]; apply in_seq.
    pose proof (lcount_le y (mk m)); pose proof (nmaxk_le N m Hm); lia.
Qed.

Lemma mpart_fresh ρ z i : ~ In z (map lab L) ->
  rsum (mval ρ z i) (fst N) = rsum (fun a => rmul (pden (coef_T N a)) (vget (ρ a) z i)) A.
Proof.
  intros Hz; rewrite (rsum_group batom_eqb batom_eqb_iff ma _ _ A nodup_A HA).
  apply rsum_ext; intros a _; unfold coef_T; rewrite pden_psum_map, <- rsum_mul_r.
  apply rsum_ext; intros m Hm; apply filter_In in Hm as [Hm Hp]; apply batom_eqb_eq in Hp.
  unfold mval; rewrite (scount_fresh z (mk m) Hz (mk_in_L m Hm)), Hp, Nat.sub_0_r; reflexivity.
Qed.

Lemma epart_lab y i : In y L -> rsum (evl (lab y) i) (snd N) = pden (coef_ent N y i).
Proof.
  intros Hy; unfold coef_ent; rewrite pden_psum_map, <- rsum_filter; apply rsum_ext; intros e He.
  unfold evl; rewrite (lab_eqb_syn _ _ (HN _ (nlabels_ex N e He)) Hy), (Nat.eqb_sym i); reflexivity.
Qed.

Lemma epart_fresh z i : ~ In z (map lab L) -> rsum (evl z i) (snd N) = rzero.
Proof.
  intros Hz; apply rsum_zero; intros e He; unfold evl.
  destruct (String.eqb_spec (lab (ex e)) z) as [<-|]; [exfalso; apply Hz, in_map, HN, nlabels_ex, He|reflexivity].
Qed.

Lemma epart_none y i : (forall e, In e (snd N) -> (ex e, ei e) <> (y, i)) -> coef_ent N y i = [].
Proof.
  intros H; unfold coef_ent; replace (filter _ (snd N)) with (@nil ent); [reflexivity|].
  symmetry; apply filter_none; intros e He; specialize (H e He).
  destruct (lexp_eqb (ex e) y) eqn:E1, (Nat.eqb (ei e) i) eqn:E2; try reflexivity.
  apply lexp_eqb_eq in E1; apply Nat.eqb_eq in E2; exfalso; apply H; rewrite E1, E2; reflexivity.
Qed.

End Side.

Lemma side1_labels x : In x (nlabels N1) -> In x L.
Proof. intros; apply in_or_app; left; assumption. Qed.
Lemma side2_labels x : In x (nlabels N2) -> In x L.
Proof. intros; apply in_or_app; right; assumption. Qed.
Lemma side1_atoms m : In m (fst N1) -> In (ma m) A.
Proof. intros Hm; apply dedup_in; [apply batom_eqb_iff|]; apply in_or_app; left; apply in_map, Hm. Qed.
Lemma side2_atoms m : In m (fst N2) -> In (ma m) A.
Proof. intros Hm; apply dedup_in; [apply batom_eqb_iff|]; apply in_or_app; right; apply in_map, Hm. Qed.
Lemma side1_k : nmaxk N1 <= Nat.max (nmaxk N1) (nmaxk N2).
Proof. lia. Qed.
Lemma side2_k : nmaxk N2 <= Nat.max (nmaxk N1) (nmaxk N2).
Proof. lia. Qed.

Definition holds (cs : list (poly * poly)) : Prop := Forall (fun c => rr (pden (fst c)) (pden (snd c))) cs.

Lemma rr_rsum {X} (f g : X -> R) l : (forall x, In x l -> rr (f x) (g x)) -> rr (rsum f l) (rsum g l).
Proof. induction l as [|x l IH]; cbn [rsum In]; intros H; [apply rr_refl|apply rr_add; auto]. Qed.

Lemma all_conds_holds p q : holds (conds N1 N2) -> In (p, q) (all_conds N1 N2) -> rr (pden p) (pden q).
Proof.
  intros H Hin; destruct (poly_eqb p q) eqn:E; [apply poly_eqb_eq in E; subst; apply rr_refl|].
  unfold holds in H; rewrite Forall_forall in H; apply (H (p, q)).
  unfold conds; apply filter_In; split; [exact Hin|rewrite E; reflexivity].
Qed.

(** *** The coefficients by key

    [ssum b k]: the sum of the coefficients of key [k] on side [b], which
    is what the condition of key [k] compares. *)

Definition nside (b : bool) : nf := if b then N1 else N2.

Let tm := tag_monos N1 N2.
Let AG := kgroup batom_cmp (fun p => ma (snd p)) tm.

Definition ssum (b : bool) (k : ckey) : R := rsum (ival b k) (items N1 N2).

Lemma side_group g k b : In (k, g) (kgroup ckey_cmp fst (items N1 N2)) -> pden (side b g) = ssum b k.
Proof.
  intros Hg; unfold side, ssum; rewrite pden_psum_map, <- rsum_filter.
  rewrite (rsum_perm _ _ _ (kgroup_filter ckey_cmp fst ckey_cmp_ok _ _ _ Hg)), <- rsum_filter.
  apply rsum_ext; intros it _; unfold ival; destruct (keqb ckey_cmp (fst it) k), (Bool.eqb (fst (snd it)) b); reflexivity.
Qed.

Lemma ssum_holds k : holds (conds N1 N2) -> rr (ssum true k) (ssum false k).
Proof.
  intros H; destruct (existsb (fun it => keqb ckey_cmp (fst it) k) (items N1 N2)) eqn:E.
  - apply existsb_exists in E as [it [Hit Ek]]; apply (keqb_iff ckey_cmp ckey_cmp_ok) in Ek.
    destruct (kgroup_in ckey_cmp fst ckey_cmp_ok _ _ Hit) as [g [Hg _]]; rewrite Ek in Hg.
    rewrite <- (side_group g k true Hg), <- (side_group g k false Hg).
    apply all_conds_holds; [exact H|]; unfold all_conds; apply in_map_iff; exists (k, g); split; [reflexivity|exact Hg].
  - assert (Z : forall b, ssum b k = rzero).
    { intros b; unfold ssum; apply rsum_zero; intros it Hit; unfold ival.
      destruct (keqb ckey_cmp (fst it) k) eqn:Ek; [|reflexivity]; exfalso.
      assert (existsb (fun it => keqb ckey_cmp (fst it) k) (items N1 N2) = true) by (apply existsb_exists; exists it; split; assumption).
      congruence. }
    rewrite !Z; apply rr_refl.
Qed.

Lemma tm_in p : In p tm <-> In (snd p) (fst (nside (fst p))).
Proof.
  destruct p as [b m]; unfold tm, tag_monos; rewrite in_app_iff, !in_map_iff; cbn [fst snd nside]; split.
  - intros [[m' [Eq Hm]]|[m' [Eq Hm]]]; injection Eq as <- <-; exact Hm.
  - destruct b; intros Hm; [left|right]; exists m; split; auto.
Qed.

Lemma rsum_tm b (h : mono -> R) : rsum (fun p => if Bool.eqb (fst p) b then h (snd p) else rzero) tm = rsum h (fst (nside b)).
Proof.
  unfold tm, tag_monos; rewrite rsum_app, !rsum_map; cbn [fst snd].
  destruct b; cbn [Bool.eqb nside].
  - rewrite (rsum_zero _ (fst N2)) by reflexivity; apply radd_zero_r'.
  - rewrite (rsum_zero _ (fst N1)) by reflexivity; apply radd_zero_l.
Qed.

(** The items of the monomials, summed by monomial. *)
Lemma rsum_atoms (f : item -> R) (h : bool * mono -> R) :
  (forall ag p, In ag AG -> In p (snd ag) -> rsum f (mono_items (ldistinct (flat_map (fun p => mk (snd p)) (snd ag))) p) = h p) ->
  rsum f (flat_map atom_items AG) = rsum h tm.
Proof.
  intros H; rewrite rsum_flat_map; unfold tm; rewrite <- (rsum_kgroup batom_cmp (fun p => ma (snd p))); fold tm; fold AG.
  apply rsum_ext; intros ag Hag; unfold atom_items; rewrite rsum_flat_map; apply rsum_ext; intros p Hp; apply H; assumption.
Qed.

Lemma ssum_split b k : ssum b k =
  radd (rsum (ival b k) (map (fun e => (KE (ex e) (ei e), (true, ec e))) (snd N1)))
    (radd (rsum (ival b k) (map (fun e => (KE (ex e) (ei e), (false, ec e))) (snd N2))) (rsum (ival b k) (flat_map atom_items AG))).
Proof. unfold ssum, items; rewrite !rsum_app; reflexivity. Qed.

Lemma ssum_KE b y i : ssum b (KE y i) = pden (coef_ent (nside b) y i).
Proof.
  rewrite ssum_split, !ents_items, (rsum_atoms _ (fun _ => rzero)), (rsum_zero _ tm) by (intros; try apply mono_items_KE; reflexivity).
  unfold coef_ent; rewrite pden_psum_map, <- rsum_filter.
  destruct b; cbn [Bool.eqb nside]; rewrite ?radd_zero_l, ?radd_zero_r'; apply rsum_ext; intros e _; reflexivity.
Qed.

Lemma ssum_KT b a : ssum b (KT a) = pden (coef_T (nside b) a).
Proof.
  rewrite ssum_split, !ents_items.
  rewrite (rsum_atoms _ (fun p => if Bool.eqb (fst p) b then (if batom_eqb (ma (snd p)) a then pden (mc (snd p)) else rzero) else rzero))
    by (intros ag p _ _; rewrite mono_items_KT; destruct (Bool.eqb _ _); reflexivity).
  rewrite (rsum_tm b (fun m => if batom_eqb (ma m) a then pden (mc m) else rzero)).
  rewrite !(rsum_zero (fun e => if ckey_eqb (KE (ex e) (ei e)) (KT a) then pden (ec e) else rzero)) by reflexivity.
  unfold coef_T; rewrite pden_psum_map, <- rsum_filter.
  destruct b; cbn [Bool.eqb]; rewrite !radd_zero_l; reflexivity.
Qed.

(** Whether [y] is a label of a monomial of the atom [a]. *)
Definition inY (a : batom) (y : lexp) : bool := existsb (fun p => batom_eqb (ma (snd p)) a && existsb (lexp_eqb y) (mk (snd p))) tm.

Lemma inY_group ag p y : In ag AG -> In p (snd ag) ->
  existsb (lexp_eqb y) (ldistinct (flat_map (fun p => mk (snd p)) (snd ag)) ++ mk (snd p)) = inY (ma (snd p)) y.
Proof.
  intros Hag Hp; destruct ag as [a' g]; cbn [snd] in *.
  assert (Ka : forall p', In p' g -> ma (snd p') = a') by (intros p' Hp'; apply (kgroup_key batom_cmp _ batom_cmp_ok _ _ _ _ Hag Hp')).
  apply eq_iff_eq_true; unfold inY; rewrite !existsb_exists; split.
  - intros [z [Hz Ez]]; apply lexp_eqb_eq in Ez; subst z; apply in_app_or in Hz as [Hz|Hz].
    + apply ldistinct_in, in_flat_map in Hz as [p' [Hp' Hy]].
      exists p'; split; [apply (kgroup_mem batom_cmp _ _ _ _ _ Hag Hp')|].
      rewrite (Ka p' Hp'), (Ka p Hp), batom_eqb_refl; cbn [andb]; apply existsb_exists; exists y; split; [exact Hy|apply lexp_eqb_eq; reflexivity].
    + exists p; split; [apply (kgroup_mem batom_cmp _ _ _ _ _ Hag Hp)|].
      rewrite batom_eqb_refl; cbn [andb]; apply existsb_exists; exists y; split; [exact Hz|apply lexp_eqb_eq; reflexivity].
  - intros [p' [Hp' E]]; apply andb_prop in E as [E1 E2]; apply batom_eqb_eq in E1.
    apply existsb_exists in E2 as [z [Hz Ez]]; apply lexp_eqb_eq in Ez; subst z.
    exists y; split; [|apply lexp_eqb_eq; reflexivity]; apply in_or_app; left; apply ldistinct_in, in_flat_map.
    exists p'; split; [|exact Hz].
    apply (Permutation_in _ (Permutation_sym (kgroup_filter batom_cmp _ batom_cmp_ok _ _ _ Hag))), filter_In; split; [exact Hp'|].
    apply (keqb_iff batom_cmp batom_cmp_ok); rewrite E1; apply Ka, Hp.
Qed.

Lemma ssum_KC b a y n : ssum b (KC a y n) = if inY a y then pden (coef_C (nside b) a y n) else rzero.
Proof.
  rewrite ssum_split, !ents_items.
  rewrite (rsum_atoms _ (fun p => if Bool.eqb (fst p) b then
                                     (if batom_eqb (ma (snd p)) a && inY a y && Nat.eqb (lcount y (mk (snd p))) n
                                      then pden (mc (snd p)) else rzero) else rzero)).
  - rewrite (rsum_tm b (fun m => if batom_eqb (ma m) a && inY a y && Nat.eqb (lcount y (mk m)) n then pden (mc m) else rzero)).
    rewrite !(rsum_zero (fun e => if ckey_eqb (KE (ex e) (ei e)) (KC a y n) then pden (ec e) else rzero)) by reflexivity.
    assert (E : rsum (fun m => if batom_eqb (ma m) a && inY a y && Nat.eqb (lcount y (mk m)) n then pden (mc m) else rzero)
                     (fst (nside b)) = if inY a y then pden (coef_C (nside b) a y n) else rzero).
    { destruct (inY a y).
      - unfold coef_C; rewrite pden_psum_map, <- rsum_filter; apply rsum_ext; intros m _; rewrite andb_true_r; reflexivity.
      - apply rsum_zero; intros m _; rewrite andb_false_r; reflexivity. }
    rewrite E; destruct b; cbn [Bool.eqb]; rewrite !radd_zero_l; reflexivity.
  - intros ag p Hag Hp; rewrite mono_items_KC, (inY_group ag p y Hag Hp).
    destruct (Bool.eqb _ _), (batom_eqb (ma (snd p)) a) eqn:Ea; cbn [andb]; try reflexivity.
    apply batom_eqb_eq in Ea; rewrite Ea; reflexivity.
Qed.

Lemma items_shape it : In it (items N1 N2) ->
  (exists b e, In e (snd (nside b)) /\ fst it = KE (ex e) (ei e)) \/
  (exists b m, In m (fst (nside b)) /\ fst it = KT (ma m)) \/
  (exists b m y, In m (fst (nside b)) /\ inY (ma m) y = true /\ fst it = KC (ma m) y (lcount y (mk m))).
Proof.
  unfold items; rewrite !in_app_iff; intros [Hit|[Hit|Hit]].
  - apply in_map_iff in Hit as [e [<- He]]; left; exists true, e; split; [exact He|reflexivity].
  - apply in_map_iff in Hit as [e [<- He]]; left; exists false, e; split; [exact He|reflexivity].
  - fold tm in Hit; fold AG in Hit; apply in_flat_map in Hit as [[a' g] [Hag Hit]]; unfold atom_items in Hit.
    apply in_flat_map in Hit as [p [Hp Hit]]; cbn [snd] in Hp, Hit.
    assert (Hm : In (snd p) (fst (nside (fst p)))) by (apply tm_in, (kgroup_mem batom_cmp _ _ _ _ _ Hag Hp)).
    unfold mono_items in Hit; destruct Hit as [<-|Hit]; [right; left; exists (fst p), (snd p); split; [exact Hm|reflexivity]|].
    apply in_map_iff in Hit as [[y c] [<- Hyc]]; apply counts_spec in Hyc as [Hy ->].
    right; right; exists (fst p), (snd p), y; split; [exact Hm|split; [|reflexivity]].
    rewrite <- (inY_group (a', g) p y Hag Hp); apply existsb_exists; exists y; split; [exact Hy|apply lexp_eqb_eq; reflexivity].
Qed.

Lemma inY_labels a y : inY a y = true -> In y L.
Proof.
  unfold inY; intros H; apply existsb_exists in H as [p [Hp H]]; apply andb_prop in H as [_ H].
  apply existsb_exists in H as [z [Hz Ez]]; apply lexp_eqb_eq in Ez; subst z.
  apply tm_in in Hp; destruct (fst p); cbn [nside] in Hp; [apply side1_labels|apply side2_labels]; apply (nlabels_mk _ _ _ Hp Hz).
Qed.

(** What each condition of key [k] says. *)
Lemma cover_E y i : holds (conds N1 N2) -> rr (pden (coef_ent N1 y i)) (pden (coef_ent N2 y i)).
Proof. intros H; rewrite <- (ssum_KE true), <- (ssum_KE false); apply ssum_holds, H. Qed.

Lemma cover_T a : holds (conds N1 N2) -> rr (pden (coef_T N1 a)) (pden (coef_T N2 a)).
Proof. intros H; rewrite <- (ssum_KT true), <- (ssum_KT false); apply ssum_holds, H. Qed.

Lemma inY_false a y b m : inY a y = false -> In m (fst (nside b)) -> batom_eqb (ma m) a = true -> lcount y (mk m) = 0.
Proof.
  intros E Hm Ea; apply lcount_notin; intros Hy.
  assert (inY a y = true); [|congruence].
  unfold inY; apply existsb_exists; exists (b, m); split; [apply tm_in; exact Hm|].
  cbn [snd]; rewrite Ea; cbn [andb]; apply existsb_exists; exists y; split; [exact Hy|apply lexp_eqb_eq; reflexivity].
Qed.

Lemma cover_C a y n : holds (conds N1 N2) -> rr (pden (coef_C N1 a y n)) (pden (coef_C N2 a y n)).
Proof.
  intros H; destruct (inY a y) eqn:E.
  - pose proof (ssum_holds (KC a y n) H) as G; rewrite !ssum_KC, E in G; exact G.
  - (* no monomial of [a] is shifted along [y] *)
    assert (C : forall b, coef_C (nside b) a y n = if Nat.eqb n 0 then coef_T (nside b) a else []).
    { intros b; unfold coef_C, coef_T; destruct (Nat.eqb n 0) eqn:En.
      - apply Nat.eqb_eq in En; subst n; f_equal; f_equal; apply filter_ext_in; intros m Hm.
        destruct (batom_eqb (ma m) a) eqn:Ea; [|reflexivity]; rewrite (inY_false a y b m E Hm Ea); reflexivity.
      - rewrite filter_none; [reflexivity|]; intros m Hm.
        destruct (batom_eqb (ma m) a) eqn:Ea; [|reflexivity].
        rewrite (inY_false a y b m E Hm Ea); cbn [andb]; rewrite Nat.eqb_sym; exact En. }
    pose proof (C true) as C1; pose proof (C false) as C2; cbn [nside] in C1, C2; rewrite C1, C2.
    destruct (Nat.eqb n 0); [apply cover_T, H|apply rr_refl].
Qed.

Theorem conds_suff : holds (conds N1 N2) -> forall ρ z i, rr (vget (cden ρ N1) z i) (vget (cden ρ N2) z i).
Proof.
  intros H ρ z i; rewrite !vget_cden.
  destruct (in_dec string_dec z (map lab L)) as [Hz|Hz].
  - apply in_map_iff in Hz as [y [<- Hy]].
    rewrite (mpart_lab N1 side1_labels side1_atoms side1_k ρ y i Hy), (mpart_lab N2 side2_labels side2_atoms side2_k ρ y i Hy).
    rewrite (epart_lab N1 side1_labels y i Hy), (epart_lab N2 side2_labels y i Hy).
    apply rr_add; [|apply cover_E, H].
    apply rr_rsum; intros a Ha; apply rr_rsum; intros n _; apply rr_mulr, cover_C, H.
  - rewrite (mpart_fresh N1 side1_labels side1_atoms ρ z i Hz), (mpart_fresh N2 side2_labels side2_atoms ρ z i Hz).
    rewrite (epart_fresh N1 side1_labels z i Hz), (epart_fresh N2 side2_labels z i Hz).
    apply rr_add; [|apply rr_refl].
    apply rr_rsum; intros a Ha; apply rr_mulr, cover_T, H.
Qed.

Lemma mpart_zero (N : nf) z i : rsum (mval (fun _ => uzero) z i) (fst N) = rzero.
Proof. apply rsum_zero; intros m _; unfold mval; rewrite vget_uzero; destruct (Nat.leb _ _); apply rmul_zero_r. Qed.

Theorem conds_nec : (forall ρ z i, rr (vget (cden ρ N1) z i) (vget (cden ρ N2) z i)) -> holds (conds N1 N2).
Proof.
  intros H; unfold holds; rewrite Forall_forall; intros [p q] Hc; cbn [fst snd].
  unfold conds in Hc; apply filter_In in Hc as [Hc _].
  unfold all_conds in Hc; apply in_map_iff in Hc as [[k g] [Eq Hg]]; injection Eq as <- <-; cbn [snd].
  rewrite (side_group g k true Hg), (side_group g k false Hg).
  destruct (kgroup_nonempty ckey_cmp fst _ _ _ Hg) as [it Hit].
  rewrite <- (kgroup_key ckey_cmp fst ckey_cmp_ok _ _ _ _ Hg Hit).
  pose proof (kgroup_mem ckey_cmp fst _ _ _ _ Hg Hit) as Hin.
  destruct (items_shape it Hin) as [[b [e [He ->]]]|[[b [m [Hm ->]]]|[b [m [y [Hm [Hy ->]]]]]]].
  - (* a position *)
    rewrite !ssum_KE; cbn [nside]; set (x := ex e); set (i := ei e).
    assert (Hx : In x L) by (destruct b; [apply side1_labels|apply side2_labels]; apply nlabels_ex, He).
    specialize (H (fun _ => uzero) (lab x) i); rewrite !vget_cden, !mpart_zero in H.
    rewrite (epart_lab N1 side1_labels x i Hx), (epart_lab N2 side2_labels x i Hx), !radd_zero_l in H; exact H.
  - (* an atom *)
    rewrite !ssum_KT; cbn [nside]; set (a := ma m).
    assert (Ha : In a A) by (destruct b; [apply side1_atoms|apply side2_atoms]; exact Hm).
    destruct (fresh_label (map lab L)) as [z Hz].
    set (ρ := fun b => if batom_eqb b a then udelta (fvar z 0) else uzero).
    specialize (H ρ z 0); rewrite !vget_cden in H.
    rewrite (mpart_fresh N1 side1_labels side1_atoms ρ z 0 Hz), (mpart_fresh N2 side2_labels side2_atoms ρ z 0 Hz) in H.
    rewrite (epart_fresh N1 side1_labels z 0 Hz), (epart_fresh N2 side2_labels z 0 Hz), !radd_zero_r' in H.
    assert (Pick : forall N, rsum (fun b => rmul (pden (coef_T N b)) (vget (ρ b) z 0)) A = pden (coef_T N a)).
    { intros N; rewrite (rsum_ext _ (fun b => if batom_eqb a b then pden (coef_T N b) else rzero)).
      - apply (rsum_single batom_eqb batom_eqb_iff (fun b => pden (coef_T N b))); [apply nodup_A|exact Ha].
      - intros b' _; unfold ρ; destruct (batom_eqb b' a) eqn:Eb.
        + apply batom_eqb_eq in Eb; subst b'; rewrite batom_eqb_refl, vget_udelta, String.eqb_refl; apply rmul_one_r.
        + destruct (batom_eqb a b') eqn:Eb'; [apply batom_eqb_eq in Eb'; subst; rewrite batom_eqb_refl in Eb; discriminate|].
          rewrite vget_uzero; apply rmul_zero_r. }
    rewrite !Pick in H; exact H.
  - (* an atom, a label and a number of shifts *)
    rewrite !ssum_KC, Hy; cbn [nside]; set (a := ma m); set (n := lcount y (mk m)).
    assert (Ha : In a A) by (destruct b; [apply side1_atoms|apply side2_atoms]; exact Hm).
    assert (Hy' : In y L) by (apply (inY_labels a y Hy)).
    assert (Hn : 0 <= n < 0 + S (Nat.max (nmaxk N1) (nmaxk N2))).
    { pose proof (lcount_le y (mk m)); destruct b; cbn [nside] in Hm; pose proof (nmaxk_le _ m Hm); unfold n; lia. }
    set (j := S (Nat.max (Nat.max (nmaxi N1) (nmaxi N2)) (Nat.max (nmaxk N1) (nmaxk N2)))).
    set (ρ := fun b => if batom_eqb b a then udelta (fvar (lab y) j) else uzero).
    specialize (H ρ (lab y) (j + n)); rewrite !vget_cden in H.
    rewrite (mpart_lab N1 side1_labels side1_atoms side1_k ρ y _ Hy'), (mpart_lab N2 side2_labels side2_atoms side2_k ρ y _ Hy') in H.
    rewrite (epart_lab N1 side1_labels y _ Hy'), (epart_lab N2 side2_labels y _ Hy') in H.
    assert (Hj : forall (N : nf), nmaxi N <= Nat.max (nmaxi N1) (nmaxi N2) -> coef_ent N y (j + n) = []).
    { intros N HN; apply epart_none; intros e He Eq; injection Eq as _ Ei; pose proof (nmaxi_le N e He); lia. }
    rewrite (Hj N1), (Hj N2) in H by lia; cbn [pden] in H; rewrite !radd_zero_r' in H.
    assert (Pick : forall N, rsum (fun b => rsum (fun n' => rmul (pden (coef_C N b y n')) (Xv ρ (lab y) (j + n) b n')) ns) A
                             = pden (coef_C N a y n)).
    { intros N; rewrite (rsum_ext _ (fun b => if batom_eqb a b then pden (coef_C N b y n) else rzero)).
      - apply (rsum_single batom_eqb batom_eqb_iff (fun b => pden (coef_C N b y n))); [apply nodup_A|exact Ha].
      - intros b' _; unfold Xv, ρ; destruct (batom_eqb b' a) eqn:Eb.
        + apply batom_eqb_eq in Eb; subst b'; rewrite batom_eqb_refl.
          rewrite (rsum_ext _ (fun n' => if Nat.eqb n n' then pden (coef_C N a y n') else rzero)).
          * apply (rsum_single Nat.eqb (fun a b => Nat.eqb_eq a b)); [apply nodup_ns|apply in_seq; lia].
          * intros n' Hn'; apply in_seq in Hn'.
            rewrite (proj2 (Nat.leb_le n' (j + n))) by lia; rewrite vget_udelta, String.eqb_refl; cbn [andb].
            destruct (Nat.eqb_spec n n') as [<-|Hne]; [rewrite (proj2 (Nat.eqb_eq _ _)) by lia; apply rmul_one_r|].
            rewrite (proj2 (Nat.eqb_neq _ _)) by lia; apply rmul_zero_r.
        + destruct (batom_eqb a b') eqn:Eb'; [apply batom_eqb_eq in Eb'; subst; rewrite batom_eqb_refl in Eb; discriminate|].
          apply rsum_zero; intros n' _; rewrite vget_uzero; destruct (Nat.leb _ _); apply rmul_zero_r. }
    rewrite !Pick in H; exact H.
Qed.

(** *** The fast check ([fast_ok])

    [kcP l b f]: the words of the coefficients of side [b] in [l] at the
    keys [f] picks out. *)

Definition kcP (l : list item) (b : bool) (f : ckey -> bool) : list word :=
  flat_map (fun it => snd (snd it)) (filter (fun it => Bool.eqb (fst (snd it)) b) (filter (fun it => f (fst it)) l)).

Lemma kcP_app l1 l2 b f : kcP (l1 ++ l2) b f = kcP l1 b f ++ kcP l2 b f.
Proof. unfold kcP; rewrite !filter_app, flat_map_app; reflexivity. Qed.

Lemma kcP_flat_map {X} (h : X -> list item) l b f : kcP (flat_map h l) b f = flat_map (fun x => kcP (h x) b f) l.
Proof. induction l as [|x l IH]; cbn [flat_map]; [reflexivity|rewrite kcP_app, IH; reflexivity]. Qed.

Lemma kcP_none l b f : (forall it, In it l -> f (fst it) = false) -> kcP l b f = [].
Proof. intros H; unfold kcP; rewrite (filter_none _ l H); reflexivity. Qed.

(** Items of one coefficient, of one side: the coefficient once for each
    key picked out. *)
Lemma kcP_const l s c b f : (forall it, In it l -> snd it = (s, c)) ->
  kcP l b f = if Bool.eqb s b then List.concat (repeat c (List.length (filter f (map fst l)))) else [].
Proof.
  induction l as [|[k [s' c']] l IH]; intros H; [destruct (Bool.eqb s b); reflexivity|].
  assert (E : (s', c') = (s, c)) by (apply (H (k, (s', c'))); left; reflexivity); injection E as -> ->.
  specialize (IH (fun it Hit => H it (or_intror Hit))); unfold kcP in *; cbn [filter map fst snd].
  destruct (f k); cbn [filter fst snd]; [|exact IH].
  destruct (Bool.eqb s b); cbn [flat_map List.length repeat List.concat snd]; rewrite IH; reflexivity.
Qed.

Lemma kcP_kwords l b f : kcP l b f = map snd (filter (fun p => f (fst p)) (kwords b l)).
Proof.
  induction l as [|[k [s c]] l IH]; [reflexivity|].
  assert (Hc : filter (fun p : ckey * word => f (fst p)) (map (pair k) c) = if f k then map (pair k) c else []).
  { clear IH; induction c as [|w c IHc]; cbn [map filter fst]; [destruct (f k); reflexivity|].
    rewrite IHc; destruct (f k); reflexivity. }
  assert (Hm : map snd (map (pair k) c) = c) by (clear; induction c as [|w c IHc]; cbn [map snd]; congruence).
  transitivity ((if f k && Bool.eqb s b then c else []) ++ kcP l b f).
  - unfold kcP; cbn [filter fst snd]; destruct (f k); cbn [filter fst snd andb]; destruct (Bool.eqb s b); reflexivity.
  - rewrite IH; change (kwords b ((k, (s, c)) :: l)) with ((if Bool.eqb s b then map (pair k) c else []) ++ kwords b l).
    rewrite filter_app, map_app; destruct (Bool.eqb s b); [rewrite Hc; destruct (f k); cbn [andb]; [rewrite Hm|]; reflexivity|].
    rewrite andb_false_r; reflexivity.
Qed.

Lemma kcP_perm l l' b f : Permutation l l' -> Permutation (kcP l b f) (kcP l' b f).
Proof. intros H; unfold kcP; apply (Permutation_flat_map _), Permutation_filter', Permutation_filter', H. Qed.

Lemma kcP_ext l b f f' : (forall k, f k = f' k) -> kcP l b f = kcP l b f'.
Proof. intros H; unfold kcP; rewrite (filter_ext _ _ (fun it => H (fst it))); reflexivity. Qed.

Lemma flat_map_ext_in' {X Y} (f g : X -> list Y) l : (forall x, In x l -> f x = g x) -> flat_map f l = flat_map g l.
Proof.
  induction l as [|x l IH]; intros H; [reflexivity|]; cbn [flat_map].
  rewrite (H x (or_introl eq_refl)), IH; [reflexivity|intros; apply H; right; assumption].
Qed.

Lemma flat_map_perm {X Y} (f g : X -> list Y) l : (forall x, In x l -> Permutation (f x) (g x)) ->
  Permutation (flat_map f l) (flat_map g l).
Proof.
  induction l as [|x l IH]; intros H; [reflexivity|]; cbn [flat_map].
  apply Permutation_app; [apply H; left; reflexivity|apply IH; intros; apply H; right; assumption].
Qed.

Lemma flat_map_split {X Y} (g h : X -> list Y) l : Permutation (flat_map (fun x => g x ++ h x) l) (flat_map g l ++ flat_map h l).
Proof.
  induction l as [|x l IH]; [reflexivity|]; cbn [flat_map]; rewrite <- !app_assoc; apply Permutation_app_head.
  etransitivity; [apply Permutation_app_head, IH|]; rewrite !app_assoc; apply Permutation_app_tail, Permutation_app_comm.
Qed.

Lemma flat_map_flat_map' {X Y Z} (g : X -> list Y) (h : Y -> list Z) l :
  flat_map (fun x => flat_map h (g x)) l = flat_map h (flat_map g l).
Proof. induction l as [|x l IH]; [reflexivity|]; cbn [flat_map]; rewrite flat_map_app, IH; reflexivity. Qed.

Lemma length_filter_map {X Y} (f : Y -> bool) (h : X -> Y) l : List.length (filter f (map h l)) = List.length (filter (fun x => f (h x)) l).
Proof. induction l as [|x l IH]; [reflexivity|]; cbn [map filter]; destruct (f (h x)); cbn [List.length]; rewrite IH; reflexivity. Qed.

Lemma filter_sub {X} (g h : X -> bool) l : (forall x, g x = true -> h x = true) -> filter g l = filter g (filter h l).
Proof.
  induction l as [|x l IH]; intros H; [reflexivity|]; cbn [filter].
  destruct (g x) eqn:Eg; [rewrite (H x Eg); cbn [filter]; rewrite Eg, IH by exact H; reflexivity|].
  destruct (h x); cbn [filter]; rewrite ?Eg; apply IH, H.
Qed.

Lemma length_filter_split {X} (g h : X -> bool) l :
  List.length (filter (fun x => g x && h x) l) + List.length (filter (fun x => g x && negb (h x)) l) = List.length (filter g l).
Proof.
  induction l as [|x l IH]; [reflexivity|]; cbn [filter].
  destruct (g x), (h x); cbn [andb negb List.length]; lia.
Qed.

Lemma lcount_in y l : lcount y l <> 0 -> In y l.
Proof.
  induction l as [|x l IH]; cbn [lcount]; [intros H; exfalso; apply H; reflexivity|].
  destruct (lexp_eqb y x) eqn:E; [apply lexp_eqb_eq in E; subst; left; reflexivity|intros H; right; apply IH, H].
Qed.

Lemma lexp_eqb_refl' y : lexp_eqb y y = true.
Proof. apply lexp_eqb_eq; reflexivity. Qed.

(** A monomial's labels at counts ≥ 1 are those it is shifted along,
    whatever the other labels [Y]. *)
Lemma counts_pos Y κ :
  Permutation (filter (fun yc => negb (Nat.eqb (snd yc) 0)) (counts Y κ)) (filter (fun yc => negb (Nat.eqb (snd yc) 0)) (counts [] κ)).
Proof.
  destruct (counts_spec Y κ) as [N1' S1]; destruct (counts_spec [] κ) as [N2' S2].
  apply NoDup_Permutation; [apply NoDup_filter, (NoDup_map_inv fst), N1'|apply NoDup_filter, (NoDup_map_inv fst), N2'|].
  intros [y c]; rewrite !filter_In, S1, S2; cbn [snd app]; split; intros [[_ ->] Hc]; (split; [split; [|reflexivity]|exact Hc]);
    [|apply in_or_app; right]; apply lcount_in; intros E; rewrite E in Hc; discriminate.
Qed.

Lemma count_one (l : list (lexp * nat)) y : NoDup (map fst l) -> In y (map fst l) ->
  List.length (filter (fun yc => lexp_eqb (fst yc) y) l) = 1.
Proof.
  induction l as [|[y' c] l IH]; cbn [map fst In]; intros Hn Hy; [destruct Hy|].
  apply NoDup_cons_iff in Hn as [Hy' Hn]; cbn [filter fst].
  destruct (lexp_eqb y' y) eqn:E.
  - apply lexp_eqb_eq in E; subst y'; cbn [List.length]; rewrite filter_none; [reflexivity|].
    intros [z c'] Hz; cbn [fst]; destruct (lexp_eqb z y) eqn:Ez; [|reflexivity].
    apply lexp_eqb_eq in Ez; subst z; exfalso; apply Hy', (in_map fst _ _ Hz).
  - destruct Hy as [<-|Hy]; [rewrite lexp_eqb_refl' in E; discriminate|apply IH; assumption].
Qed.

Definition kpos (a : batom) (y : lexp) (k : ckey) : bool :=
  match k with KC a' y' n => batom_eqb a' a && lexp_eqb y' y && negb (Nat.eqb n 0) | _ => false end.

Lemma mono_items_snd Y p it : In it (mono_items Y p) -> snd it = (fst p, mc (snd p)).
Proof. intros [<-|Hit]; [reflexivity|]; apply in_map_iff in Hit as [yc [<- _]]; reflexivity. Qed.

Lemma mono_count_c Y p f : (forall a y, f (KC a y 0) = false) ->
  List.length (filter f (map fst (mono_items Y p))) = List.length (filter f (map fst (mono_items [] p))).
Proof.
  intros Hf; unfold mono_items; cbn [map fst filter]; rewrite !map_map; cbn [fst].
  destruct (f (KT (ma (snd p)))); cbn [List.length]; [f_equal|]; rewrite !length_filter_map;
    rewrite (filter_sub _ (fun yc => negb (Nat.eqb (snd yc) 0)) (counts Y _)),
            (filter_sub _ (fun yc => negb (Nat.eqb (snd yc) 0)) (counts [] _))
      by (intros [y [|n]] E; [rewrite Hf in E; discriminate|reflexivity]);
    apply length_filter_perm, counts_pos.
Qed.

Lemma mono_count_d Y p a y : (batom_eqb (ma (snd p)) a = true -> In y (Y ++ mk (snd p))) ->
  List.length (filter (fun k => keqb ckey_cmp k (KT a)) (map fst (mono_items Y p))) =
  List.length (filter (fun k => keqb ckey_cmp k (KC a y 0)) (map fst (mono_items Y p))) +
  List.length (filter (kpos a y) (map fst (mono_items Y p))).
Proof.
  intros Hy; rewrite !(filter_ext (fun k => keqb ckey_cmp k _) (fun k => ckey_eqb k _)) by (intros; apply keqb_ckey).
  unfold mono_items; cbn [map fst filter ckey_eqb kpos]; rewrite !map_map, !length_filter_map; cbn [fst ckey_eqb kpos].
  destruct (batom_eqb (ma (snd p)) a) eqn:Ea; cbn [andb List.length].
  - rewrite length_filter_map, filter_none by (intros; reflexivity); cbn [List.length].
    rewrite length_filter_split.
    destruct (counts_spec Y (mk (snd p))) as [Hn Hs]; rewrite count_one; [reflexivity|exact Hn|].
    apply (in_map fst _ (y, lcount y (mk (snd p)))), Hs; split; [apply Hy; reflexivity|reflexivity].
  - rewrite length_filter_map, !filter_none by (intros; reflexivity); reflexivity.
Qed.

(** The keys of [items] but those at count 0 have the same coefficients
    in [fast_items]. *)
Lemma kcP_fast f b : (forall a y, f (KC a y 0) = false) -> Permutation (kcP (items N1 N2) b f) (kcP (fast_items N1 N2) b f).
Proof.
  intros Hf; unfold items, fast_items; rewrite !kcP_app; apply Permutation_app_head, Permutation_app_head.
  fold tm; fold AG; rewrite !kcP_flat_map; unfold atom_items.
  rewrite (flat_map_ext_in' _ (fun ag => flat_map (fun p => kcP (mono_items [] p) b f) (snd ag)) AG).
  - rewrite flat_map_flat_map'; apply (Permutation_flat_map _).
    unfold AG; rewrite flat_map_concat_map; apply (kgroup_concat batom_cmp).
  - intros ag _; rewrite kcP_flat_map; apply flat_map_ext_in'; intros p _.
    rewrite !(kcP_const _ (fst p) (mc (snd p))) by apply mono_items_snd; rewrite (mono_count_c _ _ _ Hf); reflexivity.
Qed.

(** An atom's total is its coefficients at count 0 and at counts ≥ 1, at
    any label of its monomials. *)
Lemma kcP_split a y b : inY a y = true ->
  Permutation (kcP (items N1 N2) b (fun k => keqb ckey_cmp k (KT a)))
              (kcP (items N1 N2) b (fun k => keqb ckey_cmp k (KC a y 0)) ++ kcP (items N1 N2) b (kpos a y)).
Proof.
  intros Hy; unfold items; rewrite !kcP_app, !(kcP_none (map _ (snd N1))), !(kcP_none (map _ (snd N2)))
    by (intros it Hit; apply in_map_iff in Hit as [e [<- _]]; reflexivity); cbn [app].
  fold tm; fold AG; rewrite !kcP_flat_map; unfold atom_items.
  etransitivity; [|apply flat_map_split]; apply flat_map_perm; intros ag Hag.
  rewrite !kcP_flat_map; etransitivity; [|apply flat_map_split]; apply flat_map_perm; intros p Hp.
  rewrite !(kcP_const _ (fst p) (mc (snd p))) by apply mono_items_snd.
  rewrite (mono_count_d _ _ a y), repeat_app, concat_app; [destruct (Bool.eqb _ _); reflexivity|].
  intros Ea; apply batom_eqb_eq in Ea.
  pose proof (inY_group ag p y Hag Hp) as G; rewrite Ea, Hy in G.
  apply existsb_exists in G as [z [Hz Ez]]; apply lexp_eqb_eq in Ez; subst z; exact Hz.
Qed.

(** The fast check: the keys and words of both sides, the same up to
    order. *)
Definition fast_rel : Prop := Permutation (kwords true (fast_items N1 N2)) (kwords false (fast_items N1 N2)).

Lemma fast_ok_rel : fast_ok N1 N2 = true -> fast_rel.
Proof.
  unfold fast_ok, fast_rel; cbv zeta; intros H; apply list_eqb_eq in H.
  - etransitivity; [apply Permutation_sym, msort_perm|]; rewrite H; apply msort_perm.
  - intros [k w] [k' w'] E; unfold kw_eqb in E; cbn [fst snd] in E; apply andb_prop in E as [E1 E2].
    apply (keqb_iff ckey_cmp ckey_cmp_ok) in E1; apply (list_eqb_eq _ sa_eqb_eq) in E2; subst; reflexivity.
Qed.

Lemma fast_perm f : fast_rel -> Permutation (kcP (fast_items N1 N2) true f) (kcP (fast_items N1 N2) false f).
Proof. intros H; rewrite !kcP_kwords; apply Permutation_map, Permutation_filter', H. Qed.

(** When the fast check passes, every condition holds, whatever [rr]. *)
Theorem fast_holds_rel : fast_rel -> holds (conds N1 N2).
Proof.
  intros Hf; unfold holds; rewrite Forall_forall; intros [p q] Hc; cbn [fst snd].
  unfold conds in Hc; apply filter_In in Hc as [Hc _].
  unfold all_conds in Hc; apply in_map_iff in Hc as [[k g] [Eq Hg]]; injection Eq as <- <-; cbn [snd].
  enough (E : pden (side true g) = pden (side false g)) by (rewrite E; apply rr_refl).
  assert (S : forall b, Permutation (flat_map (fun it => snd (snd it)) (filter (fun it => Bool.eqb (fst (snd it)) b) g))
                                    (kcP (items N1 N2) b (fun k' => keqb ckey_cmp k' k))).
  { intros b; apply (Permutation_flat_map _), Permutation_filter', (kgroup_filter ckey_cmp fst ckey_cmp_ok _ _ _ Hg). }
  unfold side, psum; rewrite !pden_psort, <- !flat_map_concat_map.
  transitivity (pden (kcP (items N1 N2) true (fun k' => keqb ckey_cmp k' k))); [apply pden_perm, S|].
  transitivity (pden (kcP (items N1 N2) false (fun k' => keqb ckey_cmp k' k))); [|symmetry; apply pden_perm, S].
  apply pden_perm.
  assert (C : forall f, (forall a y, f (KC a y 0) = false) -> Permutation (kcP (items N1 N2) true f) (kcP (items N1 N2) false f)).
  { intros f H0; etransitivity; [apply kcP_fast, H0|]; etransitivity; [apply fast_perm, Hf|].
    apply Permutation_sym, kcP_fast, H0. }
  destruct (kgroup_nonempty ckey_cmp fst _ _ _ Hg) as [it Hit].
  rewrite <- (kgroup_key ckey_cmp fst ckey_cmp_ok _ _ _ _ Hg Hit).
  pose proof (kgroup_mem ckey_cmp fst _ _ _ _ Hg Hit) as Hin.
  destruct (items_shape it Hin) as [[b [e [He ->]]]|[[b [m [Hm ->]]]|[b [m [y [Hm [Hy ->]]]]]]].
  - apply C; intros; reflexivity.
  - apply C; intros; reflexivity.
  - destruct (lcount y (mk m)) as [|n].
    + (* count 0: the total less the counts ≥ 1 *)
      apply (Permutation_app_inv_r (kcP (items N1 N2) true (kpos (ma m) y))).
      etransitivity; [apply Permutation_sym, kcP_split, Hy|].
      etransitivity; [apply C; intros; reflexivity|].
      etransitivity; [apply kcP_split, Hy|]; apply Permutation_app_head, Permutation_sym, C.
      intros; cbn [kpos]; rewrite andb_false_r; reflexivity.
    + apply C; intros; rewrite keqb_ckey; cbn [ckey_eqb]; rewrite andb_false_r; reflexivity.
Qed.

Theorem fast_holds : fast_ok N1 N2 = true -> holds (conds N1 N2).
Proof. intros H; apply fast_holds_rel, fast_ok_rel, H. Qed.

End Exact.

(** *** The fast check before canonical forms ([tfast_ok])

    The atoms relabelled, each monomial's atom with its tails (sorted)
    becoming the [BV] at the first place of that pair in [T]: in the
    proof only, so [T] need not be found fast. *)

Definition akey (m : mono) : batom * list lexp := (ma m, lsort (mt m)).

Fixpoint akey_idx (k : batom * list lexp) (T : list (batom * list lexp)) : nat :=
  match T with
  | [] => 0
  | k' :: T' => if batom_eqb (fst k') (fst k) && list_eqb lexp_eqb (snd k') (snd k) then 0 else S (akey_idx k T')
  end.

Definition relabel_m (T : list (batom * list lexp)) (m : mono) : mono :=
  Mono (mc m) (BV (N.of_nat (akey_idx (akey m) T))) (mt m) (mk m).

Definition relabel (T : list (batom * list lexp)) (N : nf) : nf := (map (relabel_m T) (fst N), snd N).

Definition ρT (T : list (batom * list lexp)) (a : batom) : use :=
  match a with
  | BV n => match nth_error T (N.to_nat n) with Some (b, τ) => resid τ (bden b) | None => uzero end
  | BD _ => uzero
  end.

Definition tr_key (T : list (batom * list lexp)) (kt : ckey * list lexp) : ckey :=
  match fst kt with
  | KE x i => KE x i
  | KC a y n => KC (BV (N.of_nat (akey_idx (a, snd kt) T))) y n
  | KT a => KT (BV (N.of_nat (akey_idx (a, snd kt) T)))
  end.

Lemma lexp_list_eqb_eq l m : list_eqb lexp_eqb l m = true -> l = m.
Proof. apply list_eqb_eq; intros a b; apply lexp_eqb_eq. Qed.

Lemma akey_idx_nth k T : In k T -> nth_error T (akey_idx k T) = Some k.
Proof.
  induction T as [|k' T IH]; cbn [In akey_idx]; [intros []|intros H].
  destruct (batom_eqb (fst k') (fst k) && list_eqb lexp_eqb (snd k') (snd k)) eqn:E.
  - apply andb_prop in E as [E1 E2]; apply batom_eqb_eq in E1; apply lexp_list_eqb_eq in E2.
    destruct k, k'; cbn [fst snd] in *; subst; reflexivity.
  - destruct H as [<-|H]; [|apply IH, H].
    rewrite batom_eqb_refl, list_eqb_refl in E; [discriminate|intros; apply lexp_eqb_eq; reflexivity].
Qed.

Lemma cden_relabel T N : (forall m, In m (fst N) -> In (akey m) T) -> cden (ρT T) (relabel T N) = nden N.
Proof.
  intros H; unfold cden, nden, nden', relabel; cbn [fst snd]; f_equal.
  rewrite usum_map; apply usum_ext; intros m Hm; unfold relabel_m, mden', ρ0; cbn [mc ma mt mk ρT].
  rewrite Nat2N.id, (akey_idx_nth _ _ (H m Hm)); unfold akey; cbn [fst snd].
  f_equal; f_equal; apply resid_perm, msort_perm.
Qed.

Lemma nlabels_relabel T N : nlabels (relabel T N) = nlabels N.
Proof.
  unfold nlabels, relabel; cbn [fst snd]; f_equal.
  induction (fst N) as [|m l IH]; cbn [map flat_map]; [reflexivity|rewrite IH; reflexivity].
Qed.

Lemma kwords_tr T b l :
  kwords b (map (fun it => (tr_key T (fst it), snd it)) l) = map (fun kw => (tr_key T (fst kw), snd kw)) (tkwords b l).
Proof.
  unfold kwords, tkwords; induction l as [|it l IH]; [reflexivity|]; cbn [map flat_map fst snd].
  rewrite map_app, IH; f_equal; destruct (Bool.eqb _ _); [rewrite !map_map; reflexivity|reflexivity].
Qed.

Lemma fast_items_relabel T N1 N2 :
  fast_items (relabel T N1) (relabel T N2) = map (fun it => (tr_key T (fst it), snd it)) (tfast_items N1 N2).
Proof.
  unfold fast_items, tfast_items, relabel; cbn [fst snd]; rewrite !map_app, !map_map; f_equal; f_equal.
  assert (Tm : tag_monos (map (relabel_m T) (fst N1), snd N1) (map (relabel_m T) (fst N2), snd N2) =
               map (fun p => (fst p, relabel_m T (snd p))) (tag_monos N1 N2))
    by (unfold tag_monos; cbn [fst]; rewrite !map_app, !map_map; reflexivity).
  rewrite Tm; clear Tm; generalize (tag_monos N1 N2); intros l.
  induction l as [|[b m] l IH]; [reflexivity|].
  cbn [map flat_map fst snd]; rewrite map_app, IH, map_map; f_equal.
  unfold mono_items; cbn [map fst snd mc ma mk relabel_m]; rewrite !map_map; reflexivity.
Qed.

Lemma tfast_rel T N1 N2 : tfast_ok F N1 N2 = true -> fast_rel (relabel T N1) (relabel T N2).
Proof.
  unfold tfast_ok, fast_rel; cbv zeta; intros H; apply andb_prop in H as [_ H].
  rewrite fast_items_relabel, !kwords_tr; apply Permutation_map.
  apply list_eqb_eq in H.
  - etransitivity; [apply Permutation_sym, msort_perm|]; rewrite H; apply msort_perm.
  - intros [[k τ] w] [[k' τ'] w'] E; unfold tkw_eqb in E; cbn [fst snd] in E.
    apply andb_prop in E as [E E3]; apply andb_prop in E as [E1 E2].
    apply (keqb_iff ckey_cmp ckey_cmp_ok) in E1; apply lexp_list_eqb_eq in E2; apply (list_eqb_eq _ sa_eqb_eq) in E3.
    subst; reflexivity.
Qed.

Section TFast.

Variable rr : R -> R -> Prop.
Hypothesis rr_refl : forall a, rr a a.
Hypothesis rr_add : forall a a' b b', rr a a' -> rr b b' -> rr (radd a b) (radd a' b').
Hypothesis rr_mulr : forall a a' c, rr a a' -> rr (rmul a c) (rmul a' c).

(** When [tfast_ok] passes, the forms are related pointwise. *)
Theorem tfast_sound N1 N2 : tfast_ok F N1 N2 = true -> forall z i, rr (vget (nden N1) z i) (vget (nden N2) z i).
Proof.
  intros H z i.
  set (T := map akey (fst N1 ++ fst N2)).
  assert (Hd : decided F (nlabels (relabel T N1) ++ nlabels (relabel T N2)) = true).
  { rewrite !nlabels_relabel; apply decided_fast_ok; unfold tfast_ok in H; apply andb_prop in H as [H _]; exact H. }
  assert (C : rr (vget (cden (ρT T) (relabel T N1)) z i) (vget (cden (ρT T) (relabel T N2)) z i)).
  { apply (conds_suff rr rr_refl rr_add rr_mulr _ _ Hd); apply fast_holds_rel; try exact rr_refl; apply tfast_rel, H. }
  rewrite !cden_relabel in C; [exact C| |];
    intros m Hm; apply in_map; apply in_or_app; [right|left]; exact Hm.
Qed.

End TFast.

End Den.

(** ** Display

    A normal form shown as an expression: scalars as sums of products,
    vectors as [ucons]es over a sum of monomials and entries.  A shown
    vector is checked by the normaliser itself ([vshow]): equal to the
    expression for every value of the atoms. *)

Definition batom_show (a : batom) : vexp := match a with BV n => VAtom n | BD n => VDelta (XA n) end.

Definition sa_show (s : satom) : sexp :=
  match s with SA n => SAtom n | SH a y k => SHead y (Nat.iter k (VTail y) (batom_show a)) end.

Fixpoint wshow (w : word) : sexp :=
  match w with [] => SOne | [s] => sa_show s | s :: w' => SMul (sa_show s) (wshow w') end.

Fixpoint pshow (p : poly) : sexp :=
  match p with [] => SZero | [w] => wshow w | w :: p' => SAdd (wshow w) (pshow p') end.

Definition show_conds (cs : list (poly * poly)) : list (sexp * sexp) := map (fun c => (pshow (fst c), pshow (snd c))) cs.

Section Show.

Variable F : order.

(** Lexicographic comparison of lists. *)
Fixpoint list_cmp {A} (c : A -> A -> comparison) (l m : list A) : comparison :=
  match l, m with
  | [], [] => Eq
  | [], _ => Lt
  | _, [] => Gt
  | x :: l', y :: m' => match c x y with Eq => list_cmp c l' m' | o => o end
  end.

(** The elements of a list put back in the order of their positions. *)
Definition pos_sort {A} (l : list (N * A)) : list A := map snd (msort (fun p q => N.leb (fst p) (fst q)) l).

Definition gmin {A} (l : list (N * A)) : N :=
  match l with [] => 0%N | p :: l' => fold_left (fun a q => N.min a (fst q)) l' (fst p) end.

(** The coefficients of a group summed (one is kept as it is). *)
Definition gsum (l : list poly) : poly := match l with [c] => c | _ => psum l end.

(** The elements of [l] with equal keys made one, its coefficient the
    sum, at the place of the first. *)
Definition gather {A K} (kcmp : K -> K -> comparison) (key : A -> K) (mk : K -> poly -> A) (coef : A -> poly)
    (l : list A) : list A :=
  pos_sort (map (fun kg => (gmin (snd kg), mk (fst kg) (gsum (map (fun ia => coef (snd ia)) (snd kg)))))
                (kgroup kcmp (fun ia => key (snd ia)) (index_from 0%N l))).

Definition group (N : nf) : nf :=
  (filter (fun m => negb (poly_eqb (mc m) []))
     (gather (prod_cmp batom_cmp (prod_cmp (list_cmp lexp_cmp) (list_cmp lexp_cmp))) (fun m => (ma m, (mt m, mk m)))
             (fun k c => Mono c (fst k) (fst (snd k)) (snd (snd k))) mc (fst N)),
   filter (fun e => negb (poly_eqb (ec e) []))
     (gather (prod_cmp lexp_cmp Nat.compare) (fun e => (ex e, ei e)) (fun k c => Ent (fst k) (snd k) c) ec (snd N))).

Definition scale_show (c : poly) (v : vexp) : vexp := if poly_eqb c [[]] then v else VScale (pshow c) v.

Definition mono_show (m : mono) : vexp :=
  scale_show (mc m) (fold_right (fun y v => VCons v y SZero) (fold_right VTail (batom_show (ma m)) (mt m)) (mk m)).

Definition ent_show (e : ent) : vexp := scale_show (ec e) (VDelta (XF (ex e) (N.of_nat (ei e)))).

Fixpoint vsum (l : list vexp) : vexp := match l with [] => VZero | [v] => v | v :: l' => VAdd v (vsum l') end.

(** *** The outer [ucons]

    With monomials, the labels every monomial is shifted along are taken
    out, the greatest first, as often as each is in all of them; with
    none, the entries' labels, in the order of the entries, each as far
    as its first entry left goes.  An [ucons] at [y] taken out the [j]-th
    time has the entries at [(y, j)] as its scalar. *)

(** The labels of [l], each with its number of occurrences, sorted. *)
Definition lcounts (l : list lexp) : list (lexp * nat) :=
  map (fun kg => (fst kg, List.length (snd kg))) (kgroup lexp_cmp (fun y => y) l).

(** The intersection of two sorted lists of counted labels. *)
Fixpoint cinter (l1 l2 : list (lexp * nat)) {struct l1} : list (lexp * nat) :=
  match l1 with
  | [] => []
  | (x, a) :: l1' =>
      (fix go (l2 : list (lexp * nat)) : list (lexp * nat) :=
         match l2 with
         | [] => []
         | (y, b) :: l2' =>
             match lexp_cmp x y with
             | Lt => cinter l1' l2
             | Eq => (x, Nat.min a b) :: cinter l1' l2'
             | Gt => go l2'
             end
         end) l2
  end.

(** The labels in every monomial's shifts, as often as in all. *)
Definition common (ms : list mono) : list (lexp * nat) :=
  match ms with [] => [] | m :: ms' => fold_left (fun acc m' => cinter acc (lcounts (mk m'))) ms' (lcounts (mk m)) end.

(** Each group of a sorted list of groups with the count of its label in
    the sorted [C] (0 if none). *)
Fixpoint with_counts {A} (C : list (lexp * nat)) (G : list (lexp * A)) {struct G} : list (nat * A) :=
  match G with
  | [] => []
  | (y, g) :: G' =>
      (fix go (C : list (lexp * nat)) : list (nat * A) :=
         match C with
         | [] => (0, g) :: with_counts [] G'
         | (x, c) :: C' =>
             match lexp_cmp x y with
             | Lt => go C'
             | Eq => (c, g) :: with_counts C' G'
             | Gt => (0, g) :: with_counts C G'
             end
         end) C
  end.

Definition lpcmp : lexp * N -> lexp * N -> comparison := prod_cmp lexp_cmp N.compare.

(** [k] without the first [c] occurrences of each [(y, c)] of [C]. *)
Definition kdrop (C : list (lexp * nat)) (k : list lexp) : list lexp :=
  let S := msort (fun p q => le_of lpcmp (snd p, fst p) (snd q, fst q)) (index_from 0%N k) in
  pos_sort (List.concat (map (fun cg => skipn (fst cg) (snd cg)) (with_counts C (runs lexp_cmp snd S)))).

(** The entries with [c] levels of each [(y, c)] of [C] taken out. *)
Definition edrop (C : list (lexp * nat)) (es : list ent) : list ent :=
  pos_sort (flat_map (fun cg => flat_map (fun ie => let e := snd ie in
                                               if Nat.ltb (ei e) (fst cg) then []
                                               else [(fst ie, Ent (ex e) (ei e - fst cg) (ec e))]) (snd cg))
                     (with_counts C (kgroup lexp_cmp (fun ie => ex (snd ie)) (index_from 0%N es)))).

(** For each key of the sorted [K] (keys distinct), the sum of the
    coefficients of its group in the sorted [E]. *)
Fixpoint kmerge {P} (cmp : lexp * nat -> lexp * nat -> comparison) (K : list (P * (lexp * nat)))
    (E : list ((lexp * nat) * list ent)) {struct K} : list (P * ((lexp * nat) * poly)) :=
  match K with
  | [] => []
  | (p, k) :: K' =>
      (fix go (E : list ((lexp * nat) * list ent)) : list (P * ((lexp * nat) * poly)) :=
         match E with
         | [] => (p, (k, psum [])) :: kmerge cmp K' []
         | (k', g) :: E' =>
             match cmp k' k with
             | Lt => go E'
             | Eq => (p, (k, psum (map ec g))) :: kmerge cmp K' E'
             | Gt => (p, (k, psum [])) :: kmerge cmp K' E
             end
         end) E
  end.

(** [ucons] taken out at the [(y, j, s)] of [S], the last innermost. *)
Definition wrap (base : vexp) (S : list ((lexp * nat) * poly)) : vexp :=
  fold_left (fun acc ks => VCons acc (fst (fst ks)) (pshow (snd ks))) S base.

(** The levels of [y] the entries [g] (in order) take out: an entry left
    at level [d] or more, those up to its own. *)
Fixpoint echunks (y : lexp) (d : nat) (g : list (N * ent)) : list (N * list (lexp * nat)) :=
  match g with
  | [] => []
  | (p, e) :: g' =>
      if Nat.leb d (ei e) then (p, map (fun j => (y, j)) (seq d (S (ei e) - d))) :: echunks y (S (ei e)) g'
      else echunks y d g'
  end.

Definition disp (N : nf) : vexp :=
  match fst N with
  | _ :: _ =>
      let C := common (fst N) in
      let dcmp := prod_cmp lexp_cmp (fun i j => Nat.compare j i) in
      let K := flat_map (fun yc => map (fun j => (tt, (fst yc, j))) (rev_append (seq 0 (snd yc)) [])) C in
      let S := kmerge dcmp K (kgroup dcmp (fun e => (ex e, ei e)) (snd N)) in
      let ms := map (fun m => Mono (mc m) (ma m) (mt m) (kdrop C (mk m))) (fst N) in
      wrap (vsum (map mono_show ms ++ map ent_show (edrop C (snd N)))) (map snd S)
  | [] =>
      let acmp := prod_cmp lexp_cmp Nat.compare in
      let G := runs lexp_cmp (fun ie => ex (snd ie))
                 (msort (fun p q => le_of lpcmp (ex (snd p), fst p) (ex (snd q), fst q)) (index_from 0%N (snd N))) in
      let X := index_from 0%N (List.concat (pos_sort (flat_map (fun kg => echunks (fst kg) 0 (snd kg)) G))) in
      let S := kmerge acmp (msort (fun p q => le_of acmp (snd p) (snd q)) X) (kgroup acmp (fun e => (ex e, ei e)) (snd N)) in
      wrap VZero (rev_append (pos_sort S) [])
  end.

Fixpoint xsize (v : xexp) : nat := match v with XS _ v => S (xsize v) | _ => 1 end.

Fixpoint vsize (e : vexp) : nat :=
  match e with
  | VAtom _ | VZero => 1
  | VAdd a b => S (vsize a + vsize b)
  | VScale s e => S (ssize s + vsize e)
  | VCons e _ s => S (vsize e + ssize s)
  | VTail _ e => S (vsize e)
  | VDelta v => S (xsize v)
  end
with ssize (s : sexp) : nat :=
  match s with
  | SAtom _ | SZero | SOne => 1
  | SAdd a b | SMul a b => S (ssize a + ssize b)
  | SHead _ e => S (vsize e)
  end.

(** A vector shown in normal form, when that is smaller. *)
Definition vshow (e : vexp) : option vexp :=
  match vnorm F e with
  | Some N =>
      match canon F (taus (fst N)) N with
      | Some C =>
          let G := group C in
          let D := disp G in
          if Nat.ltb (vsize D) (vsize e) then match vconds F e D with Some [] => Some D | _ => None end else None
      | None => None
      end
  | None => None
  end.

End Show.

Section Main.

Context {R : Type} {RS : PoSemiring R} {RL : PoSemiringLaws R}.
Variables (le : list label) (ve : list (@use R RS)) (xe : list (var 0)) (se : list R).

Local Abbreviation vden := (vden le ve xe se).
Local Abbreviation sden := (sden le ve xe se).
Local Abbreviation pden := (pden le ve xe se).
Local Abbreviation cden := (cden le ve xe se).

Lemma vden_iter_tail y k v : vden (Nat.iter k (VTail y) v) = Nat.iter k (utail (lab le y)) (vden v).
Proof. induction k as [|k IH]; [reflexivity|rewrite !Nat.iter_succ; cbn [UsageNorm.vden]; rewrite IH; reflexivity]. Qed.

Lemma sden_wshow w : sden (wshow w) = wden le ve xe se w.
Proof.
  assert (Ha : forall s, sden (sa_show s) = saden le ve xe se s).
  { intros [n|a y k]; cbn [sa_show UsageNorm.sden saden]; [reflexivity|]; rewrite vden_iter_tail; f_equal; f_equal; destruct a; reflexivity. }
  induction w as [|s w IH]; [reflexivity|]; destruct w as [|s' w'].
  - cbn [wshow wden]; rewrite Ha, rmul_one_r; reflexivity.
  - change (wshow (s :: s' :: w')) with (SMul (sa_show s) (wshow (s' :: w'))); cbn [UsageNorm.sden wden]; rewrite Ha, IH; reflexivity.
Qed.

Lemma sden_pshow p : sden (pshow p) = pden p.
Proof.
  induction p as [|w p IH]; [reflexivity|]; destruct p as [|w' p'].
  - cbn [pshow pden]; rewrite sden_wshow, radd_zero_r'; reflexivity.
  - change (pshow (w :: w' :: p')) with (SAdd (wshow w) (pshow (w' :: p'))); cbn [UsageNorm.sden pden]; rewrite sden_wshow, IH; reflexivity.
Qed.

(** The conditions as goals: one per condition, the last without [True]. *)
Fixpoint shown (rr : R -> R -> Prop) (cs : list (sexp * sexp)) : Prop :=
  match cs with
  | [] => True
  | [(s, t)] => rr (sden s) (sden t)
  | (s, t) :: cs' => rr (sden s) (sden t) /\ shown rr cs'
  end.

Lemma shown_holds rr cs : shown rr (show_conds cs) -> Forall (fun c => rr (pden (fst c)) (pden (snd c))) cs.
Proof.
  induction cs as [|[p q] cs IH]; intros H; [constructor|].
  destruct cs as [|c cs']; cbn [show_conds map shown fst snd] in H.
  - rewrite !sden_pshow in H; constructor; [exact H|constructor].
  - destruct H as [H1 H2]; rewrite !sden_pshow in H1; constructor; [exact H1|apply IH, H2].
Qed.

(** Conditions on closed scalars, decided by computation. *)
Definition shown_decb (dec : R -> R -> bool) (cs : list (sexp * sexp)) : bool :=
  forallb (fun c => dec (sden (fst c)) (sden (snd c))) cs.

Lemma shown_decide (rr : R -> R -> Prop) (dec : forall a b, {rr a b} + {~ rr a b}) cs :
  shown_decb (fun a b => if dec a b then true else false) cs = true -> shown rr cs.
Proof.
  induction cs as [|[s t] cs IH]; cbn [shown_decb forallb fst snd]; [intros; exact I|].
  destruct (dec (sden s) (sden t)) as [H|]; [|discriminate]; cbn [andb]; intros Hc.
  destruct cs as [|c cs']; [exact H|split; [exact H|apply IH, Hc]].
Qed.

Lemma vcanon_spec l e1 e2 C1 C2 : lfacts_ok le l -> vcanon (order_of l) e1 e2 = Some (C1, C2) ->
  decided (order_of l) (nlabels C1 ++ nlabels C2) = true /\
  exists ρ, vden e1 = cden ρ C1 /\ vden e2 = cden ρ C2.
Proof.
  intros Hl; pose proof (order_of_ok le l Hl) as HF; unfold vcanon, vcanon_nf.
  destruct (vnorm (order_of l) e1) as [N1|] eqn:E1; [|discriminate].
  destruct (vnorm (order_of l) e2) as [N2|] eqn:E2; [|discriminate].
  destruct (canon (order_of l) (taus (fst N1 ++ fst N2)) N1) as [D1|] eqn:G1; [|discriminate].
  destruct (canon (order_of l) (taus (fst N1 ++ fst N2)) N2) as [D2|] eqn:G2; [|discriminate].
  destruct (decided_fast _ _) eqn:Hd; [|discriminate]; intros H; injection H as <- <-;
    split; [exact (decided_fast_ok _ _ Hd)|].
  destruct (canon_sound le ve xe se _ HF _ _ _ (taus_nodup _) G1) as [S1 T1],
           (canon_sound le ve xe se _ HF _ _ _ (taus_nodup _) G2) as [S2 T2].
  eexists; split.
  - rewrite <- (vnorm_sound le ve xe se _ HF _ _ E1), <- S1; apply (cden_canon le ve xe se _ _ T1).
  - rewrite <- (vnorm_sound le ve xe se _ HF _ _ E2), <- S2; apply (cden_canon le ve xe se _ _ T2).
Qed.

(** [vconds] is [tfast_ok] on the forms, else the conditions of the
    canonical forms. *)
Lemma vconds_cases l e1 e2 cs : vconds (order_of l) e1 e2 = Some cs ->
  (exists N1 N2, vnorm (order_of l) e1 = Some N1 /\ vnorm (order_of l) e2 = Some N2 /\ tfast_ok (order_of l) N1 N2 = true) \/
  (exists C1 C2, vcanon (order_of l) e1 e2 = Some (C1, C2) /\ cs = if fast_ok C1 C2 then [] else conds C1 C2).
Proof.
  unfold vconds, vcanon.
  destruct (vnorm (order_of l) e1) as [N1|]; [|discriminate]; destruct (vnorm (order_of l) e2) as [N2|]; [|discriminate].
  destruct (tfast_ok _ N1 N2) eqn:Ht; [left; exists N1, N2; auto|].
  destruct (vcanon_nf _ N1 N2) as [[C1 C2]|]; [|discriminate]; intros H; injection H as <-; right; exists C1, C2; auto.
Qed.

Theorem ule_reduce l e1 e2 cs : lfacts_ok le l -> vconds (order_of l) e1 e2 = Some cs ->
  shown rle (show_conds cs) -> ule (vden e1) (vden e2).
Proof.
  intros Hl Hv; destruct (vconds_cases l e1 e2 cs Hv) as [[N1 [N2 [E1 [E2 Ht]]]]|[C1 [C2 [E ->]]]].
  { intros _ z i; rewrite <- (vnorm_sound le ve xe se _ (order_of_ok le l Hl) _ _ E1),
                          <- (vnorm_sound le ve xe se _ (order_of_ok le l Hl) _ _ E2).
    apply (tfast_sound le ve xe se _ (order_of_ok le l Hl) rle rle_refl radd_mono
             (fun a a' c H => rmul_mono a a' c c H (rle_refl c)) N1 N2 Ht). }
  intros Hc; destruct (vcanon_spec l e1 e2 C1 C2 Hl E) as [Hd [ρ [-> ->]]].
  intros z i; apply (conds_suff le ve xe se _ (order_of_ok le l Hl) rle rle_refl radd_mono
                       (fun a a' c H => rmul_mono a a' c c H (rle_refl c)) C1 C2 Hd).
  destruct (fast_ok C1 C2) eqn:Ef; [|apply shown_holds, Hc].
  apply (fast_holds le ve xe se rle rle_refl C1 C2 Ef).
Qed.

Theorem ueq_reduce l e1 e2 cs : lfacts_ok le l -> vconds (order_of l) e1 e2 = Some cs ->
  shown eq (show_conds cs) -> vden e1 = vden e2.
Proof.
  intros Hl Hv; destruct (vconds_cases l e1 e2 cs Hv) as [[N1 [N2 [E1 [E2 Ht]]]]|[C1 [C2 [E ->]]]].
  { intros _; rewrite <- (vnorm_sound le ve xe se _ (order_of_ok le l Hl) _ _ E1),
                     <- (vnorm_sound le ve xe se _ (order_of_ok le l Hl) _ _ E2).
    apply vmap_ext; intros z i; apply (tfast_sound le ve xe se _ (order_of_ok le l Hl) eq (@eq_refl R)
      (fun a a' b b' H1 H2 => f_equal2 radd H1 H2) (fun a a' c H => f_equal (fun x => rmul x c) H) N1 N2 Ht). }
  intros Hc; destruct (vcanon_spec l e1 e2 C1 C2 Hl E) as [Hd [ρ [-> ->]]].
  apply vmap_ext; intros z i; apply (conds_suff le ve xe se _ (order_of_ok le l Hl) eq (@eq_refl R)
    (fun a a' b b' H1 H2 => f_equal2 radd H1 H2) (fun a a' c H => f_equal (fun x => rmul x c) H) C1 C2 Hd).
  destruct (fast_ok C1 C2) eqn:Ef; [|apply shown_holds, Hc].
  apply (fast_holds le ve xe se eq (@eq_refl R) C1 C2 Ef).
Qed.

(** The conditions are exactly what makes the vectors related for every
    value of the atoms. *)
Theorem vconds_complete l e1 e2 C1 C2 : lfacts_ok le l -> vcanon (order_of l) e1 e2 = Some (C1, C2) ->
  (exists ρ, vden e1 = cden ρ C1 /\ vden e2 = cden ρ C2) /\
  ((forall ρ, ule (cden ρ C1) (cden ρ C2)) <-> Forall (fun c => rle (pden (fst c)) (pden (snd c))) (conds C1 C2)) /\
  ((forall ρ, cden ρ C1 = cden ρ C2) <-> Forall (fun c => pden (fst c) = pden (snd c)) (conds C1 C2)).
Proof.
  intros Hl E; destruct (vcanon_spec l e1 e2 C1 C2 Hl E) as [Hd Hρ]; pose proof (order_of_ok le l Hl) as HF.
  split; [exact Hρ|split; split].
  - intros H; apply (conds_nec le ve xe se _ HF rle C1 C2 Hd).
    intros ρ z i; apply H.
  - intros H ρ z i; apply (conds_suff le ve xe se _ HF rle rle_refl radd_mono (fun a a' c H => rmul_mono a a' c c H (rle_refl c)) C1 C2 Hd H).
  - intros H; apply (conds_nec le ve xe se _ HF eq C1 C2 Hd).
    intros ρ z i; rewrite H; reflexivity.
  - intros H ρ; apply vmap_ext; intros z i; apply (conds_suff le ve xe se _ HF eq (@eq_refl R)
      (fun a a' b b' H1 H2 => f_equal2 radd H1 H2) (fun a a' c H => f_equal (fun x => rmul x c) H) C1 C2 Hd H).
Qed.

Theorem vshow_sound l e D : lfacts_ok le l -> vshow (order_of l) e = Some D -> vden e = vden D.
Proof.
  intros Hl; unfold vshow; destruct (vnorm (order_of l) e) as [N|]; [|discriminate].
  destruct (canon (order_of l) (taus (fst N)) N) as [C|]; [|discriminate]; cbv zeta.
  destruct (Nat.ltb _ _); [|discriminate].
  destruct (vconds (order_of l) e _) as [[|c cs]|] eqn:E; try discriminate; intros H; injection H as <-.
  apply (ueq_reduce l _ _ [] Hl E I).
Qed.

Theorem rle_reduce l s1 s2 p q : lfacts_ok le l -> sconds (order_of l) s1 s2 = Some (p, q) ->
  rle (sden (pshow p)) (sden (pshow q)) -> rle (sden s1) (sden s2).
Proof.
  intros Hl; pose proof (order_of_ok le l Hl) as HF; unfold sconds.
  destruct (snorm (order_of l) s1) as [p1|] eqn:E1; [|discriminate].
  destruct (snorm (order_of l) s2) as [q1|] eqn:E2; [|discriminate]; intros H; injection H as <- <-.
  rewrite !sden_pshow, (snorm_sound le ve xe se _ HF _ _ E1), (snorm_sound le ve xe se _ HF _ _ E2); exact (fun H => H).
Qed.

Theorem req_reduce l s1 s2 p q : lfacts_ok le l -> sconds (order_of l) s1 s2 = Some (p, q) ->
  sden (pshow p) = sden (pshow q) -> sden s1 = sden s2.
Proof.
  intros Hl; pose proof (order_of_ok le l Hl) as HF; unfold sconds.
  destruct (snorm (order_of l) s1) as [p1|] eqn:E1; [|discriminate].
  destruct (snorm (order_of l) s2) as [q1|] eqn:E2; [|discriminate]; intros H; injection H as <- <-.
  rewrite !sden_pshow, (snorm_sound le ve xe se _ HF _ _ E1), (snorm_sound le ve xe se _ HF _ _ E2); exact (fun H => H).
Qed.

(** A scalar shown in normal form. *)
Theorem sshow_sound l s p : lfacts_ok le l -> snorm (order_of l) s = Some p -> sden s = sden (pshow p).
Proof. intros Hl E; rewrite sden_pshow; symmetry; apply (snorm_sound le ve xe se _ (order_of_ok le l Hl) _ _ E). Qed.

End Main.

(** ** Linear maps, taken apart *)

Section Lin.

Context {R : Type} {RS : PoSemiring R} {RL : PoSemiringLaws R}.

Lemma lrel_lid u w : ule w u -> lrel lid u w.
Proof. exact (fun H => H). Qed.

Lemma lrel_lunder x y Ψ u w : lrel Ψ (utail x u) (utail y w) -> rle (uhead y w) (uhead x u) -> lrel (lunder x y Ψ) u w.
Proof. intros H1 H2; split; assumption. Qed.

Lemma lrel_lsingle x p u w : ule w (uadd (utail x u) (uscale (uhead x u) p)) -> lrel (lsingle x p) u w.
Proof. exact (fun H => H). Qed.

Lemma lrel_lwk y u w : ule w (ucons u y rzero) -> lrel (lwk y) u w.
Proof. exact (fun H => H). Qed.

(** Closed scalars, decided by computation. *)
Lemma rle_decide (a b : R) : (if rle_dec a b then True else False) -> rle a b.
Proof. destruct (rle_dec a b); [intros _; assumption|intros []]. Qed.

Lemma req_decide (a b : R) : (if req_dec a b then True else False) -> a = b.
Proof. destruct (req_dec a b); [intros _; assumption|intros []]. Qed.

End Lin.

(** ** The tactic

    [use_pass] works on the goal:
    - [lrel Ψ u w] for [Ψ] the identity, [lunder], [lsingle] or [lwk]: the
      relation unfolded, and each part worked on;
    - [ule u w] and [u = w] at vectors: closed when the coefficient
      conditions are all trivial ([vconds] gives [Some nil]), else both sides
      shown in normal form.  The conditions are never left as goals: they are
      necessary for the goal to hold for all values of the atoms
      ([vconds_complete]), but with hypotheses about the atoms in context they
      may not follow from them;
    - [rle s t] and [s = t] at scalars: both sides normalised, closed when
      they are the same;
    - any other proposition: each argument that is a vector expression
      shown in normal form, when that is smaller ([vshow]).
    Labels are reified and their order facts collected as [names] does
    ([Names.reify_lab], [Names.collect_facts]). *)

From Ltac2 Require Import Ltac2.
From ShiftedNames.Core Require Names SingleNames.
Set Default Proof Mode "Classic".

Ltac2 Type uh := {
  u_zero : constr; u_add : constr; u_scale : constr; u_cons : constr; u_tail : constr; u_head : constr; u_delta : constr;
  s_zero : constr; s_one : constr; s_add : constr; s_mul : constr; x_fvar : constr; x_shift : constr;
  h_ule : constr; h_lrel : constr; h_rle : constr; h_eq : constr; h_use : constr;
  h_lid : constr; h_lunder : constr; h_lsingle : constr; h_lwk : constr }.

Ltac2 mk_uh () : uh := {
  u_zero := constr:(@uzero); u_add := constr:(@uadd); u_scale := constr:(@uscale); u_cons := constr:(@ucons);
  u_tail := constr:(@utail); u_head := constr:(@uhead); u_delta := constr:(@udelta);
  s_zero := constr:(@rzero); s_one := constr:(@rone); s_add := constr:(@radd); s_mul := constr:(@rmul);
  x_fvar := constr:(@fvar); x_shift := constr:(@vshift_free);
  h_ule := constr:(@ule); h_lrel := constr:(@lrel); h_rle := constr:(@rle); h_eq := constr:(@eq); h_use := constr:(@use);
  h_lid := constr:(@lid); h_lunder := constr:(@lunder); h_lsingle := constr:(@lsingle); h_lwk := constr:(@lwk) }.

Ltac2 Type ust := { ls : Names.st; hs : uh; rr : constr; rs : constr;
                    va : Names.tbl; xa : Names.tbl; sa : Names.tbl; ulets : ident FSet.t }.

Ltac2 new_ust (h : uh) (r : constr) (rs : constr) : ust :=
  let s := Names.new_st () in
  { ls := s; hs := h; rr := r; rs := rs; va := Names.new_tbl (); xa := Names.new_tbl (); sa := Names.new_tbl ();
    ulets := List.fold_left (fun acc (id, b, _) => match b with Some _ => FSet.add id acc | None => acc end)
               (FSet.empty FSet.Tags.ident_tag) (Control.hyps ()) }.

Ltac2 is_h (f : constr) (h : constr) (a : constr array) (n : int) : bool :=
  if Constr.equal f h then Int.equal (Array.length a) n else false.

Ltac2 lab (u : ust) (x : constr) : constr := Names.reify_lab (u.(ls)) x.

Ltac2 rec reify_x (u : ust) (v : constr) : constr :=
  let h := u.(hs) in
  let (f, a) := Names.split_app v in
  if is_h f (h.(x_fvar)) a 3 then
    (if Names.is_nat_lit (Array.get a 2) then
       Names.app constr:(XF) [lab u (Array.get a 1); Names.n_lit (Names.int_of_nat (Array.get a 2))]
     else Names.app constr:(XA) [Names.n_lit (Names.tbl_add (u.(ulets)) (u.(xa)) v)])
  else if is_h f (h.(x_shift)) a 3 then Names.app constr:(XS) [lab u (Array.get a 1); reify_x u (Array.get a 2)]
  else Names.app constr:(XA) [Names.n_lit (Names.tbl_add (u.(ulets)) (u.(xa)) v)].

Ltac2 rec reify_v (u : ust) (c : constr) : constr :=
  let h := u.(hs) in
  let (f, a) := Names.split_app c in
  if is_h f (h.(u_zero)) a 2 then constr:(VZero)
  else if is_h f (h.(u_add)) a 4 then Names.app constr:(VAdd) [reify_v u (Array.get a 2); reify_v u (Array.get a 3)]
  else if is_h f (h.(u_scale)) a 4 then Names.app constr:(VScale) [reify_s u (Array.get a 2); reify_v u (Array.get a 3)]
  else if is_h f (h.(u_cons)) a 5 then
    Names.app constr:(VCons) [reify_v u (Array.get a 2); lab u (Array.get a 3); reify_s u (Array.get a 4)]
  else if is_h f (h.(u_tail)) a 4 then Names.app constr:(VTail) [lab u (Array.get a 2); reify_v u (Array.get a 3)]
  else if is_h f (h.(u_delta)) a 3 then Names.app constr:(VDelta) [reify_x u (Array.get a 2)]
  else Names.app constr:(VAtom) [Names.n_lit (Names.tbl_add (u.(ulets)) (u.(va)) c)]
with reify_s (u : ust) (c : constr) : constr :=
  let h := u.(hs) in
  let (f, a) := Names.split_app c in
  if is_h f (h.(s_zero)) a 2 then constr:(SZero)
  else if is_h f (h.(s_one)) a 2 then constr:(SOne)
  else if is_h f (h.(s_add)) a 4 then Names.app constr:(SAdd) [reify_s u (Array.get a 2); reify_s u (Array.get a 3)]
  else if is_h f (h.(s_mul)) a 4 then Names.app constr:(SMul) [reify_s u (Array.get a 2); reify_s u (Array.get a 3)]
  else if is_h f (h.(u_head)) a 4 then Names.app constr:(SHead) [lab u (Array.get a 2); reify_v u (Array.get a 3)]
  else Names.app constr:(SAtom) [Names.n_lit (Names.tbl_add (u.(ulets)) (u.(sa)) c)].

(** The environments, the facts and their proof. *)
Ltac2 Type uenv := { e_le : constr; e_ve : constr; e_xe : constr; e_se : constr; e_l : constr; e_hl : constr;
                     a_labs : constr array; a_va : constr array; a_xa : constr array; a_sa : constr array }.

Ltac2 finish (u : ust) : uenv :=
  let s := u.(ls) in
  let fs := Names.collect_facts s in
  let labs := List.rev ((s.(Names.labs)).(Names.items)) in
  let vas := List.rev ((u.(va)).(Names.items)) in
  let xas := List.rev ((u.(xa)).(Names.items)) in
  let sas := List.rev ((u.(sa)).(Names.items)) in
  let (r, rs) := (u.(rr), u.(rs)) in
  let le := Names.list_of constr:(label) labs in
  let lty := constr:((lexp * lexp)%type) in
  let pair := constr:(@pair lexp lexp) in
  let l := Names.list_of lty (List.map (fun (x, y, _) => Names.app pair [x; y]) fs) in
  let pr := '(fun pr : lexp * lexp => let '(x, y) := pr in olabel_lt (lden $le x) (lden $le y)) in
  let hl := Names.forall_proof lty pr (List.map (fun (x, y, _) => Names.app pair [x; y]) fs) (List.map (fun (_, _, id) => Control.hyp id) fs) in
  { e_le := le; e_ve := Names.list_of (Names.app constr:(@use) [r; rs]) vas; e_xe := Names.list_of constr:(var 0) xas;
    e_se := Names.list_of r sas; e_l := l; e_hl := hl;
    a_labs := Array.of_list labs; a_va := Array.of_list vas; a_xa := Array.of_list xas; a_sa := Array.of_list sas }.

(** ** Reading back *)

Ltac2 rec nat_of (i : int) : constr := if Int.equal i 0 then constr:(O) else Names.app constr:(S) [nat_of (Int.sub i 1)].

Ltac2 rb_lab (e : uenv) (x : constr) : constr :=
  let (f, a) := Names.split_app x in
  if Constr.equal f constr:(LCon) then Array.get a 0 else Array.get (e.(a_labs)) (Names.int_of_n (Array.get a 0)).

Ltac2 rec rb_x (u : ust) (e : uenv) (c : constr) : constr :=
  let h := u.(hs) in
  let (f, a) := Names.split_app c in
  if Constr.equal f constr:(XF) then Names.app (h.(x_fvar)) [constr:(O); rb_lab e (Array.get a 0); nat_of (Names.int_of_n (Array.get a 1))]
  else if Constr.equal f constr:(XA) then Array.get (e.(a_xa)) (Names.int_of_n (Array.get a 0))
  else Names.app (h.(x_shift)) [constr:(O); rb_lab e (Array.get a 0); rb_x u e (Array.get a 1)].

Ltac2 rec rb_v (u : ust) (e : uenv) (c : constr) : constr :=
  let h := u.(hs) in
  let (r, rs) := (u.(rr), u.(rs)) in
  let (f, a) := Names.split_app c in
  if Constr.equal f constr:(VAtom) then Array.get (e.(a_va)) (Names.int_of_n (Array.get a 0))
  else if Constr.equal f constr:(VZero) then Names.app (h.(u_zero)) [r; rs]
  else if Constr.equal f constr:(VAdd) then Names.app (h.(u_add)) [r; rs; rb_v u e (Array.get a 0); rb_v u e (Array.get a 1)]
  else if Constr.equal f constr:(VScale) then Names.app (h.(u_scale)) [r; rs; rb_s u e (Array.get a 0); rb_v u e (Array.get a 1)]
  else if Constr.equal f constr:(VCons) then
    Names.app (h.(u_cons)) [r; rs; rb_v u e (Array.get a 0); rb_lab e (Array.get a 1); rb_s u e (Array.get a 2)]
  else if Constr.equal f constr:(VTail) then Names.app (h.(u_tail)) [r; rs; rb_lab e (Array.get a 0); rb_v u e (Array.get a 1)]
  else Names.app (h.(u_delta)) [r; rs; rb_x u e (Array.get a 0)]
with rb_s (u : ust) (e : uenv) (c : constr) : constr :=
  let h := u.(hs) in
  let (r, rs) := (u.(rr), u.(rs)) in
  let (f, a) := Names.split_app c in
  if Constr.equal f constr:(SAtom) then Array.get (e.(a_sa)) (Names.int_of_n (Array.get a 0))
  else if Constr.equal f constr:(SZero) then Names.app (h.(s_zero)) [r; rs]
  else if Constr.equal f constr:(SOne) then Names.app (h.(s_one)) [r; rs]
  else if Constr.equal f constr:(SAdd) then Names.app (h.(s_add)) [r; rs; rb_s u e (Array.get a 0); rb_s u e (Array.get a 1)]
  else if Constr.equal f constr:(SMul) then Names.app (h.(s_mul)) [r; rs; rb_s u e (Array.get a 0); rb_s u e (Array.get a 1)]
  else Names.app (h.(u_head)) [r; rs; rb_lab e (Array.get a 0); rb_v u e (Array.get a 1)].

Ltac2 rec pairs_of (l : constr) : (constr * constr) list :=
  lazy_match! l with
  | nil => []
  | cons (?s, ?t) ?r => (s, t) :: pairs_of r
  end.

(** ** Steps *)

Ltac2 laws (r : constr) (rs : constr) : constr := constr:(_ : @PoSemiringLaws $r $rs).

(** The goal closed by [mk ev], [ev] a new goal [g] (or no new goal), with
    no type check: [refine] would check the denotations against the
    goal's vectors by unification, superlinear in their size; the kernel
    checks them by conversion. *)
Ltac2 close_nc (g : constr option) (mk : constr -> constr) : unit :=
  match g with
  | None => Std.exact_no_check (mk constr:(I))
  | Some g =>
      let ev := Names.nocast '(_ : $g) in
      let evid := match Constr.Unsafe.kind ev with Constr.Unsafe.Evar e _ => e | _ => Control.zero Not_found end in
      Std.exact_no_check (mk ev);
      Control.new_goal evid
  end.

Ltac2 is_vop (h : uh) (c : constr) : (constr * constr) option :=
  let (f, a) := Names.split_app c in
  if List.exist (fun o => Constr.equal f o) [h.(u_add); h.(u_scale); h.(u_cons); h.(u_tail); h.(u_delta)]
  then (if Int.le 2 (Array.length a) then Some (Array.get a 0, Array.get a 1) else None) else None.

Ltac2 is_sop (h : uh) (c : constr) : (constr * constr) option :=
  let (f, a) := Names.split_app c in
  if List.exist (fun o => Constr.equal f o) [h.(s_add); h.(s_mul); h.(u_head)]
  then (if Int.le 2 (Array.length a) then Some (Array.get a 0, Array.get a 1) else None) else None.

(** The [i]th argument of the goal's proposition, a vector, shown in
    normal form when that is smaller. *)
Ltac2 in_place_arg (h : uh) (i : int) (r : constr) (rs : constr) : unit :=
  let g := Control.goal () in
  let (f, a) := Names.split_app g in
  let x := Array.get a i in
  let u := new_ust h r rs in
  let ex := reify_v u x in
  let e := finish u in
  let (l, hl) := (e.(e_l), e.(e_hl)) in
  let c := '(vshow (order_of $l) $ex) in
  let res := Std.eval_vm None c in
  let (rf, ra) := Names.split_app res in
  if Constr.equal rf constr:(@Some) then
    let d := Array.get ra 1 in
    let pf := Names.vm_eq constr:(option vexp) c res in
    let x' := rb_v u e d in
    let rl := laws r rs in
    let (le, ve, xe, se) := (e.(e_le), e.(e_ve), e.(e_xe), e.(e_se)) in
    let ty := Names.app (h.(h_use)) [r; rs] in
    let eqp := Constr.Unsafe.make (Constr.Unsafe.Cast '(@vshow_sound $r $rs $rl $le $ve $xe $se $l $ex $d $hl $pf)
                 Constr.Cast.default (Names.app constr:(@eq) [ty; x; x'])) in
    let body := Constr.Unsafe.make (Constr.Unsafe.App (Constr.Unsafe.liftn 1 1 f)
                  (Array.mapi (fun j y => if Int.equal j i then Constr.Unsafe.make (Constr.Unsafe.Rel 1) else Constr.Unsafe.liftn 1 1 y) a)) in
    let mot := Constr.Unsafe.make (Constr.Unsafe.Lambda (Constr.Binder.unsafe_make None Constr.Binder.Relevant ty) body) in
    let g' := Names.app f (Array.to_list (Array.mapi (fun j y => if Int.equal j i then x' else y) a)) in
    close_nc (Some g') (fun ev => Names.app constr:(@eq_ind_r) [ty; x'; mot; ev; x; eqp])
  else ().

(** Each vector argument of the goal's proposition shown in normal form,
    when that is smaller. *)
Ltac2 in_place (h : uh) : unit :=
  let (_, a) := Names.split_app (Control.goal ()) in
  Array.iteri (fun i x => match is_vop h x with Some (r, rs) => in_place_arg h i r rs | None => () end) a.

(** [ule u w] or [u = w] ([eqn]) at vectors: closed when it holds for
    every value of the atoms (no coefficient conditions are left);
    otherwise both sides shown in normal form.  The conditions are not
    made goals: with hypotheses about the atoms they may not hold where
    the goal does. *)
Ltac2 vec_rel (h : uh) (eqn : bool) (r : constr) (rs : constr) (x : constr) (y : constr) : unit :=
  let u := new_ust h r rs in
  let e1 := reify_v u x in
  let e2 := reify_v u y in
  let e := finish u in
  let (l, hl) := (e.(e_l), e.(e_hl)) in
  let cty := constr:(option (list (poly * poly))) in
  let c := '(vconds (order_of $l) $e1 $e2) in
  let res := Std.eval_vm None c in
  if Constr.equal res constr:(@Some (list (poly * poly)) (@nil (poly * poly))) then
    let pf := Names.vm_eq cty c res in
    let rl := laws r rs in
    let (le, ve, xe, se) := (e.(e_le), e.(e_ve), e.(e_xe), e.(e_se)) in
    let nl := constr:(@nil (poly * poly)) in
    if eqn then close_nc None (fun _ => '(@ueq_reduce $r $rs $rl $le $ve $xe $se $l $e1 $e2 $nl $hl $pf I))
    else close_nc None (fun _ => '(@ule_reduce $r $rs $rl $le $ve $xe $se $l $e1 $e2 $nl $hl $pf I))
  else
    (* conditions on closed scalars: decided by the semiring *)
    lazy_match! res with
    | Some ?cs =>
        let rl := laws r rs in
        let (le, ve, xe, se) := (e.(e_le), e.(e_ve), e.(e_xe), e.(e_se)) in
        let sc := '(show_conds $cs) in
        let dec := if eqn then '(fun a b : $r => if @req_dec $r $rs a b then true else false)
                   else '(fun a b : $r => if @rle_dec $r $rs a b then true else false) in
        let b := '(@shown_decb $r $rs $le $ve $xe $se $dec $sc) in
        if Constr.equal (Std.eval_vm None b) constr:(true) then
          let pf := Names.vm_eq cty c res in
          let hb := Names.vm_eq constr:(bool) b constr:(true) in
          if eqn then
            close_nc None (fun _ => '(@ueq_reduce $r $rs $rl $le $ve $xe $se $l $e1 $e2 $cs $hl $pf
                                        (@shown_decide $r $rs $le $ve $xe $se eq (@req_dec $r $rs) $sc $hb)))
          else
            close_nc None (fun _ => '(@ule_reduce $r $rs $rl $le $ve $xe $se $l $e1 $e2 $cs $hl $pf
                                        (@shown_decide $r $rs $le $ve $xe $se (@rle $r $rs) (@rle_dec $r $rs) $sc $hb)))
        else in_place h
    | _ => in_place h
    end.

(** A scalar goal left with both sides closed: decided by the
    semiring's [rle_dec] or [req_dec], when that computes to [left]. *)
Ltac2 sc_decide (eqn : bool) (r : constr) (rs : constr) : unit :=
  let g := Control.goal () in
  let (_, a) := Names.split_app g in
  let n := Array.length a in
  let (x, y) := (Array.get a (Int.sub n 2), Array.get a (Int.sub n 1)) in
  let c := if eqn then '(if @req_dec $r $rs $x $y then true else false)
           else '(if @rle_dec $r $rs $x $y then true else false) in
  if Constr.equal (Std.eval_vm None c) constr:(true) then
    (if eqn then Std.exact_no_check '(@req_decide $r $rs $x $y I)
     else Std.exact_no_check '(@rle_decide $r $rs $x $y I))
  else ().

(** [rle s t] or [s = t] at scalars. *)
Ltac2 sc_rel (h : uh) (eqn : bool) (r : constr) (rs : constr) (x : constr) (y : constr) : unit :=
  let u := new_ust h r rs in
  let s1 := reify_s u x in
  let s2 := reify_s u y in
  let e := finish u in
  let (l, hl) := (e.(e_l), e.(e_hl)) in
  let c := '(sconds (order_of $l) $s1 $s2) in
  lazy_match! Std.eval_vm None c with
  | Some (?p, ?q) =>
      let pf := Names.vm_eq constr:(option (poly * poly)) c '(Some ($p, $q)) in
      let rl := laws r rs in
      let (le, ve, xe, se) := (e.(e_le), e.(e_ve), e.(e_xe), e.(e_se)) in
      let ps := Std.eval_vm None '(pshow $p) in
      let qs := Std.eval_vm None '(pshow $q) in
      let x' := rb_s u e ps in
      let y' := rb_s u e qs in
      if Constr.equal p q then
        (if eqn then close_nc None (fun _ => '(@req_reduce $r $rs $rl $le $ve $xe $se $l $s1 $s2 $p $q $hl $pf eq_refl))
         else close_nc None (fun _ => '(@rle_reduce $r $rs $rl $le $ve $xe $se $l $s1 $s2 $p $q $hl $pf (@rle_refl $r $rs $rl _))))
      else if Bool.and (Constr.equal x x') (Constr.equal y y') then sc_decide eqn r rs
      else
        let rel := if eqn then Names.app constr:(@eq) [r] else Names.app (h.(h_rle)) [r; rs] in
        let g := Names.app rel [x'; y'] in
        let rd := if eqn then '(@req_reduce $r $rs $rl $le $ve $xe $se $l $s1 $s2 $p $q $hl $pf)
                  else '(@rle_reduce $r $rs $rl $le $ve $xe $se $l $s1 $s2 $p $q $hl $pf) in
        close_nc (Some g) (fun ev => Names.app rd [ev]);
        Control.enter (fun () => sc_decide eqn r rs)
  | None => sc_decide eqn r rs
  end.

Ltac2 rec use_goal (h : uh) : unit :=
  let g := Control.goal () in
  let (f, a) := Names.split_app g in
  if is_h f (h.(h_lrel)) a 5 then
    let (pf, _) := Names.split_app (Array.get a 2) in
    if Constr.equal pf (h.(h_lid)) then (apply lrel_lid; Control.enter (fun () => use_goal h))
    else if Constr.equal pf (h.(h_lunder)) then (apply lrel_lunder; Control.enter (fun () => use_goal h))
    else if Constr.equal pf (h.(h_lsingle)) then (apply lrel_lsingle; Control.enter (fun () => use_goal h))
    else if Constr.equal pf (h.(h_lwk)) then (apply lrel_lwk; Control.enter (fun () => use_goal h))
    else in_place h
  else if is_h f (h.(h_ule)) a 4 then vec_rel h false (Array.get a 0) (Array.get a 1) (Array.get a 2) (Array.get a 3)
  else if is_h f (h.(h_rle)) a 4 then sc_rel h false (Array.get a 0) (Array.get a 1) (Array.get a 2) (Array.get a 3)
  else if is_h f (h.(h_eq)) a 3 then
    (let (tf, ta) := Names.split_app (Array.get a 0) in
     if is_h tf (h.(h_use)) ta 2 then vec_rel h true (Array.get ta 0) (Array.get ta 1) (Array.get a 1) (Array.get a 2)
     else match is_sop h (Array.get a 1) with
          | Some (r, rs) => sc_rel h true r rs (Array.get a 1) (Array.get a 2)
          | None => match is_sop h (Array.get a 2) with
                    | Some (r, rs) => sc_rel h true r rs (Array.get a 1) (Array.get a 2)
                    | None => ()
                    end
          end)
  else in_place h.

(** Whether the goal is one [use_goal] works on, looked at shallowly. *)
Ltac2 use_relevant (h : uh) : bool :=
  let (f, a) := Names.split_app (Control.goal ()) in
  if List.exist (fun o => Constr.equal f o) [h.(h_ule); h.(h_lrel); h.(h_rle)] then true
  else Array.exist (fun x => match is_vop h x with Some _ => true | None => match is_sop h x with Some _ => true | None => false end end) a.

Ltac2 use_pass () : unit :=
  let h := mk_uh () in
  if use_relevant h then use_goal h else ().

(** Loading this file makes [names] run [use_pass] on each goal it leaves. *)
#[global] Ltac2 Set SingleNames.names_hook := fun () => Control.enter use_pass.
