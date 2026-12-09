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
    coefficients hold ([vconds_complete], [vconds_sound]).  Scalars are
    normalised as polynomials in non-commuting atoms (sound; the
    coefficient conditions are left as goals unless both sides are the
    same). *)
From Stdlib Require Import List String Bool NArith Arith Lia Permutation.
From ShiftedNames.Core Require Import Strict Label Var Indexed VMap Normalise Usage.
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

Fixpoint insert_by {A} (leb : A -> A -> bool) (x : A) (l : list A) : list A :=
  match l with
  | [] => [x]
  | y :: l' => if leb x y then x :: l else y :: insert_by leb x l'
  end.

Definition sort_by {A} (leb : A -> A -> bool) (l : list A) : list A := fold_right (insert_by leb) [] l.

Lemma insert_by_perm {A} leb (x : A) l : Permutation (insert_by leb x l) (x :: l).
Proof.
  induction l as [|y l IH]; cbn; [reflexivity|].
  destruct (leb x y); [reflexivity|]; rewrite IH; apply perm_swap.
Qed.

Lemma sort_by_perm {A} leb (l : list A) : Permutation (sort_by leb l) l.
Proof. induction l as [|x l IH]; cbn; [reflexivity|]; rewrite insert_by_perm, IH; reflexivity. Qed.

Definition psort : poly -> poly := sort_by (le_of w_cmp).
Definition padd (p q : poly) : poly := psort (p ++ q).
Definition pmul (p q : poly) : poly := psort (flat_map (fun w => map (fun v => w ++ v) q) p).
Definition psum (l : list poly) : poly := fold_right padd [] l.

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

Definition ldec (a b : lexp) : option bool :=
  match a, b with
  | LNone, _ | _, LNone => None
  | _, _ => match lcmp F a b with Some Eq => Some true | Some _ => Some false | None => None end
  end.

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
      match ldec y x with
      | Some true => Some (Some κ')
      | Some false => match kremove y κ' with Some (Some r) => Some (Some (x :: r)) | Some None => Some None | None => None end
      | None => None
      end
  end.

Fixpoint kmem (y : lexp) (κ : list lexp) : option bool :=
  match κ with
  | [] => Some false
  | x :: κ' => match ldec y x with Some true => Some true | Some false => kmem y κ' | None => None end
  end.

Fixpoint kcount (y : lexp) (κ : list lexp) : option nat :=
  match κ with
  | [] => Some 0
  | x :: κ' => match ldec y x, kcount y κ' with Some b, Some n => Some (if b then S n else n) | _, _ => None end
  end.

(** *** The operations on normal forms *)

Definition nadd (A B : nf) : nf := (fst A ++ fst B, snd A ++ snd B).

Definition nscale (p : poly) (N : nf) : nf :=
  (map (fun m => Mono (pmul p (mc m)) (ma m) (mt m) (mk m)) (fst N),
   map (fun e => Ent (ex e) (ei e) (pmul p (ec e))) (snd N)).

Definition ent_shift (y : lexp) (e : ent) : option ent :=
  match ldec y (ex e) with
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
  match ldec y (ex e) with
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
  match ldec y (ex e) with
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

Fixpoint vnorm (e : vexp) : option nf :=
  match e with
  | VAtom n => Some ([Mono [[]] (BV n) [] []], [])
  | VZero => Some ([], [])
  | VAdd a b => match vnorm a, vnorm b with Some A, Some B => Some (nadd A B) | _, _ => None end
  | VScale s e => match snorm s, vnorm e with Some p, Some N => Some (nscale p N) | _, _ => None end
  | VCons e x s => match vnorm e, snorm s with Some N, Some p => ncons N x p | _, _ => None end
  | VTail x e => match vnorm e with Some N => ntail N x | None => None end
  | VDelta v => xnorm v
  end
with snorm (s : sexp) : option poly :=
  match s with
  | SAtom n => Some [[SA n]]
  | SZero => Some []
  | SOne => Some [[]]
  | SAdd a b => match snorm a, snorm b with Some p, Some q => Some (padd p q) | _, _ => None end
  | SMul a b => match snorm a, snorm b with Some p, Some q => Some (pmul p q) | _, _ => None end
  | SHead x e => match vnorm e with Some N => nhead N x | None => None end
  end.

(** *** Independent atoms

    Each base atom is given the same tails [τs a] in every monomial:
    [utail y] of it is split off as [ucons (utail y (…)) y (uhead y (…))],
    the head becoming an entry. *)

Definition lsort : list lexp -> list lexp := sort_by (le_of lexp_cmp).

Fixpoint lremove1 (y : lexp) (l : list lexp) : list lexp :=
  match l with [] => [] | x :: l' => if lexp_eqb y x then l' else x :: lremove1 y l' end.

(** [l1] less [l2], as multisets. *)
Fixpoint msdiff (l1 l2 : list lexp) : list lexp :=
  match l2 with [] => l1 | y :: l2' => msdiff (lremove1 y l1) l2' end.

Definition msunion (l1 l2 : list lexp) : list lexp := l1 ++ msdiff l2 l1.

Fixpoint batom_find (a : batom) (l : list (batom * list lexp)) : list lexp :=
  match l with [] => [] | (b, τ) :: l' => if batom_eqb a b then τ else batom_find a l' end.

Fixpoint batom_set (a : batom) (τ : list lexp) (l : list (batom * list lexp)) : list (batom * list lexp) :=
  match l with
  | [] => [(a, τ)]
  | (b, σ) :: l' => if batom_eqb a b then (a, τ) :: l' else (b, σ) :: batom_set a τ l'
  end.

(** The tails each atom is given: the union of its monomials'. *)
Definition taus (ms : list mono) : list (batom * list lexp) :=
  map (fun '(a, τ) => (a, lsort τ))
    (fold_left (fun acc m => batom_set (ma m) (msunion (batom_find (ma m) acc) (mt m)) acc) ms []).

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

Definition sort_mono (m : mono) : mono := Mono (mc m) (ma m) (lsort (mt m)) (lsort (mk m)).

Definition canon_mono (ts : list (batom * list lexp)) (m : mono) : option (mono * list ent) :=
  match expand (msdiff (batom_find (ma m) ts) (mt m)) m with
  | Some (m', es) =>
      let m'' := sort_mono m' in
      if list_eqb lexp_eqb (mt m'') (batom_find (ma m) ts) then Some (m'', es) else None
  | None => None
  end.

Definition canon (ts : list (batom * list lexp)) (N : nf) : option nf :=
  match omap (canon_mono ts) (fst N) with
  | Some l => Some (map fst l, flat_map snd l ++ snd N)
  | None => None
  end.

(** *** The coefficient conditions *)

Fixpoint lcount (y : lexp) (l : list lexp) : nat :=
  match l with [] => 0 | x :: l' => if lexp_eqb y x then S (lcount y l') else lcount y l' end.

Fixpoint dedup {A} (eqb : A -> A -> bool) (l : list A) : list A :=
  match l with [] => [] | x :: l' => if existsb (eqb x) l' then dedup eqb l' else x :: dedup eqb l' end.

Definition coef_ent (N : nf) (x : lexp) (i : nat) : poly :=
  psum (map ec (filter (fun e => lexp_eqb (ex e) x && Nat.eqb (ei e) i) (snd N))).

Definition coef_C (N : nf) (a : batom) (y : lexp) (n : nat) : poly :=
  psum (map mc (filter (fun m => batom_eqb (ma m) a && Nat.eqb (lcount y (mk m)) n) (fst N))).

Definition coef_T (N : nf) (a : batom) : poly :=
  psum (map mc (filter (fun m => batom_eqb (ma m) a) (fst N))).

(** The labels the forms mention, the positions of their entries, and
    their atoms. *)
Definition nlabels (N : nf) : list lexp := flat_map mk (fst N) ++ map ex (snd N).
Definition npos (N : nf) : list (lexp * nat) := map (fun e => (ex e, ei e)) (snd N).
Definition natoms (N : nf) : list batom := map ma (fst N).
Definition nmaxk (N : nf) : nat := fold_right (fun m acc => Nat.max (List.length (mk m)) acc) 0 (fst N).

Definition all_conds (N1 N2 : nf) : list (poly * poly) :=
  let M := dedup lexp_eqb (nlabels N1 ++ nlabels N2) in
  let A := dedup batom_eqb (natoms N1 ++ natoms N2) in
  let ns := seq 0 (S (Nat.max (nmaxk N1) (nmaxk N2))) in
  map (fun '(x, i) => (coef_ent N1 x i, coef_ent N2 x i)) (npos N1 ++ npos N2)
  ++ flat_map (fun a => flat_map (fun y => map (fun n => (coef_C N1 a y n, coef_C N2 a y n)) ns) M) A
  ++ map (fun a => (coef_T N1 a, coef_T N2 a)) A.

Definition pair_eqb (c d : poly * poly) : bool := poly_eqb (fst c) (fst d) && poly_eqb (snd c) (snd d).

Lemma pair_eqb_iff c d : pair_eqb c d = true <-> c = d.
Proof.
  destruct c as [a b], d as [c d]; unfold pair_eqb; cbn [fst snd]; rewrite andb_true_iff; split.
  - intros [E1 E2]; apply poly_eqb_eq in E1, E2; subst; reflexivity.
  - intros Ec; injection Ec as <- <-; split; apply poly_eqb_refl.
Qed.

Definition conds (N1 N2 : nf) : list (poly * poly) :=
  dedup pair_eqb (filter (fun '(p, q) => negb (poly_eqb p q)) (all_conds N1 N2)).

Definition is_some {A} (o : option A) : bool := match o with Some _ => true | None => false end.

Definition decided (l : list lexp) : bool := forallb (fun a => forallb (fun b => is_some (ldec a b)) l) l.

(** The canonical forms of two vectors, their atoms made independent. *)
Definition vcanon (e1 e2 : vexp) : option (nf * nf) :=
  match vnorm e1, vnorm e2 with
  | Some N1, Some N2 =>
      let ts := taus (fst N1 ++ fst N2) in
      match canon ts N1, canon ts N2 with
      | Some C1, Some C2 => if decided (nlabels C1 ++ nlabels C2) then Some (C1, C2) else None
      | _, _ => None
      end
  | _, _ => None
  end.

Definition vconds (e1 e2 : vexp) : option (list (poly * poly)) :=
  match vcanon e1 e2 with Some (C1, C2) => Some (conds C1 C2) | None => None end.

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

Definition lab (x : lexp) : label := match lden le x with Some s => s | None => EmptyString end.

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
Proof. apply pden_perm, sort_by_perm. Qed.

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
  induction l as [|p l IH]; [reflexivity|].
  change (psum (p :: l)) with (padd p (psum l)); rewrite pden_padd, IH; reflexivity.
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


Lemma vnorm_sound_both :
  (forall e N, vnorm F e = Some N -> nden N = vden e) /\ (forall s p, snorm F s = Some p -> pden p = sden s).
Proof.
  apply (vexp_mutual
           (fun e => forall N, vnorm F e = Some N -> nden N = vden e)
           (fun s => forall p, snorm F s = Some p -> pden p = sden s));
    cbn [vnorm snorm vden sden].
  - intros n N H; injection H as <-; unfold nden, nden', mden', ρ0; cbn [fst snd usum mc ma mt mk shifts resid bden]; rewrite !uadd_zero_r, pden_one, uscale_one; reflexivity.
  - intros N H; injection H as <-; unfold nden, nden'; cbn [fst snd usum]; apply uadd_zero_l.
  - intros a IHa b IHb N; destruct (vnorm F a) as [A|], (vnorm F b) as [B|]; try discriminate; intros H; injection H as <-.
    unfold nden; rewrite nadd_sound; f_equal; [apply IHa|apply IHb]; reflexivity.
  - intros s IHs e IHe N; destruct (snorm F s) as [p|], (vnorm F e) as [M|]; try discriminate; intros H; injection H as <-.
    unfold nden; rewrite nscale_sound; f_equal; [apply IHs|apply IHe]; reflexivity.
  - intros e IHe x s IHs N; destruct (vnorm F e) as [M|], (snorm F s) as [p|]; try discriminate; intros H.
    unfold nden; rewrite (ncons_sound _ _ _ _ _ H); fold (nden M); f_equal; [apply IHe|apply IHs]; reflexivity.
  - intros x e IHe N; destruct (vnorm F e) as [M|]; [|discriminate]; intros H.
    rewrite (ntail_sound _ _ _ H), (IHe M eq_refl); reflexivity.
  - intros v N H; apply xnorm_sound, H.
  - intros n p H; injection H as <-; apply pden_atom.
  - intros p H; injection H as <-; reflexivity.
  - intros p H; injection H as <-; apply pden_one.
  - intros a IHa b IHb p; destruct (snorm F a) as [q|], (snorm F b) as [r|]; try discriminate; intros H; injection H as <-.
    rewrite pden_padd, (IHa q eq_refl), (IHb r eq_refl); reflexivity.
  - intros a IHa b IHb p; destruct (snorm F a) as [q|], (snorm F b) as [r|]; try discriminate; intros H; injection H as <-.
    rewrite pden_pmul, (IHa q eq_refl), (IHb r eq_refl); reflexivity.
  - intros x e IHe p; destruct (vnorm F e) as [M|]; [|discriminate]; intros H.
    rewrite (nhead_sound _ _ _ H), (IHe M eq_refl); reflexivity.
Qed.

Lemma vnorm_sound e N : vnorm F e = Some N -> nden N = vden e.
Proof. apply vnorm_sound_both. Qed.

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
  rewrite (resid_perm (lsort (mt m)) (mt m)) by apply sort_by_perm.
  rewrite (shifts_perm (lsort (mk m)) (mk m)) by apply sort_by_perm; reflexivity.
Qed.

Lemma canon_mono_sound ts m m' es :
  canon_mono F ts m = Some (m', es) -> mden m = uadd (mden m') (usum eden es) /\ mt m' = batom_find (ma m') ts.
Proof.
  unfold canon_mono; destruct (expand F _ m) as [[m1 es1]|] eqn:E; [|discriminate].
  destruct (list_eqb lexp_eqb (mt (sort_mono m1)) (batom_find (ma m) ts)) eqn:Eq; [|discriminate].
  intros H; injection H as <- <-; destruct (expand_sound _ _ _ _ E) as [H1 H2].
  rewrite H1, <- sort_mono_sound; split; [reflexivity|].
  apply (list_eqb_eq _ (fun a b H => proj1 (lexp_eqb_eq a b) H)) in Eq; rewrite Eq; cbn [ma sort_mono]; rewrite H2; reflexivity.
Qed.

Lemma canon_sound ts N C :
  canon F ts N = Some C -> nden C = nden N /\ forall m, In m (fst C) -> mt m = batom_find (ma m) ts.
Proof.
  unfold canon; destruct (omap (canon_mono F ts) (fst N)) as [l|] eqn:E; [|discriminate].
  intros H; injection H as <-; unfold nden, nden'; cbn [fst snd]; rewrite usum_app.
  assert (G : usum mden (fst N) = uadd (usum mden (map fst l)) (usum eden (flat_map snd l))
              /\ forall m, In m (map fst l) -> mt m = batom_find (ma m) ts).
  { revert l E; induction (fst N) as [|m ms IH]; intros l; cbn [omap].
    - intros H; injection H as <-; cbn; rewrite uadd_zero_l; split; [reflexivity|intros _ []].
    - destruct (canon_mono F ts m) as [[m' es]|] eqn:Em; [|discriminate].
      destruct (omap (canon_mono F ts) ms) as [r|]; [|discriminate]; intros H; injection H as <-.
      destruct (IH r eq_refl) as [IH1 IH2]; destruct (canon_mono_sound _ _ _ _ Em) as [H1 H2].
      cbn [usum map flat_map fst snd]; rewrite usum_app, H1, IH1; split.
      + rewrite <- !uadd_assoc; f_equal; rewrite !uadd_assoc; f_equal; apply uadd_comm.
      + intros m0 [<-|Hm]; [exact H2|apply IH2, Hm]. }
  destruct G as [G1 G2]; fold mden; rewrite G1, <- uadd_assoc; split; [reflexivity|exact G2].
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

Lemma filter_none {X} (p : X -> bool) l : (forall x, In x l -> p x = false) -> filter p l = [].
Proof.
  induction l as [|x l IH]; cbn [filter In]; intros H; [reflexivity|].
  rewrite H by (left; reflexivity); apply IH; intros y Hy; apply H; right; exact Hy.
Qed.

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

Lemma lexp_eqb_sym a b : lexp_eqb a b = lexp_eqb b a.
Proof.
  destruct (lexp_eqb a b) eqn:E, (lexp_eqb b a) eqn:E2; try reflexivity.
  - apply lexp_eqb_eq in E; subst; rewrite (proj2 (lexp_eqb_eq b b) eq_refl) in E2; discriminate.
  - apply lexp_eqb_eq in E2; subst; rewrite (proj2 (lexp_eqb_eq a a) eq_refl) in E; discriminate.
Qed.

Lemma lcount_le y κ : lcount y κ <= List.length κ.
Proof. induction κ as [|x κ IH]; cbn; [lia|destruct (lexp_eqb y x); lia]. Qed.

Definition nmaxi (N : nf) : nat := fold_right (fun e acc => Nat.max (ei e) acc) 0 (snd N).

Lemma nmaxi_le N e : In e (snd N) -> ei e <= nmaxi N.
Proof. unfold nmaxi; induction (snd N) as [|e' l IH]; cbn; [intros []|intros [<-|H]; [lia|specialize (IH H); lia]]. Qed.

Lemma nmaxk_le N m : In m (fst N) -> List.length (mk m) <= nmaxk N.
Proof. unfold nmaxk; induction (fst N) as [|m' l IH]; cbn; [intros []|intros [<-|H]; [lia|specialize (IH H); lia]]. Qed.

Lemma string_length_app s t : String.length (s ++ t) = String.length s + String.length t.
Proof. induction s as [|a s IH]; cbn; [reflexivity|rewrite IH; reflexivity]. Qed.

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
Let M := dedup lexp_eqb L.
Let A := dedup batom_eqb (natoms N1 ++ natoms N2).
Let ns := seq 0 (S (Nat.max (nmaxk N1) (nmaxk N2))).

Lemma lab_eqb_syn a b : In a L -> In b L -> String.eqb (lab a) (lab b) = lexp_eqb a b.
Proof.
  intros Ha Hb; unfold decided in Hd; rewrite forallb_forall in Hd.
  specialize (Hd a Ha); rewrite forallb_forall in Hd; specialize (Hd b Hb).
  destruct (ldec F a b) as [c|] eqn:E; [|discriminate]; rewrite (ldec_spec _ _ _ E).
  destruct c; [apply ldec_true in E; subst; symmetry; apply lexp_eqb_eq; reflexivity|].
  destruct (lexp_eqb a b) eqn:E2; [|reflexivity]; apply lexp_eqb_eq in E2; subst.
  apply ldec_spec in E; rewrite String.eqb_refl in E; discriminate.
Qed.

Lemma in_M y : In y M <-> In y L.
Proof. apply dedup_in, lexp_eqb_eq. Qed.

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
  unfold conds; apply dedup_in; [apply pair_eqb_iff|apply filter_In; split; [exact Hin|rewrite E; reflexivity]].
Qed.

Lemma npos_labels N x i : In (x, i) (npos N) -> In x (nlabels N).
Proof. unfold npos; intros H; apply in_map_iff in H as [e [Eq He]]; injection Eq as <- _; apply nlabels_ex, He. Qed.

Theorem conds_suff : holds (conds N1 N2) -> forall ρ z i, rr (vget (cden ρ N1) z i) (vget (cden ρ N2) z i).
Proof.
  intros H ρ z i; rewrite !vget_cden.
  destruct (in_dec string_dec z (map lab L)) as [Hz|Hz].
  - apply in_map_iff in Hz as [y [<- Hy]].
    rewrite (mpart_lab N1 side1_labels side1_atoms side1_k ρ y i Hy), (mpart_lab N2 side2_labels side2_atoms side2_k ρ y i Hy).
    rewrite (epart_lab N1 side1_labels y i Hy), (epart_lab N2 side2_labels y i Hy).
    apply rr_add.
    + apply rr_rsum; intros a Ha; apply rr_rsum; intros n Hn; apply rr_mulr, all_conds_holds; [exact H|].
      unfold all_conds; apply in_or_app; right; apply in_or_app; left.
      apply in_flat_map; exists a; split; [exact Ha|]; apply in_flat_map; exists y; split; [apply in_M, Hy|].
      apply in_map_iff; exists n; split; [reflexivity|exact Hn].
    + destruct (existsb (fun '(x, j) => lexp_eqb x y && Nat.eqb j i) (npos N1 ++ npos N2)) eqn:Ep.
      * apply existsb_exists in Ep as [[x j] [Hp Ep]]; apply andb_prop in Ep as [E1 E2].
        apply lexp_eqb_eq in E1; apply Nat.eqb_eq in E2; subst.
        apply all_conds_holds; [exact H|]; unfold all_conds; apply in_or_app; left; apply in_map_iff; exists (y, i); split; [reflexivity|exact Hp].
      * assert (Hn : forall (N : nf) e, In e (snd N) -> In (ex e, ei e) (npos N1 ++ npos N2) -> (ex e, ei e) <> (y, i)).
        { intros N e _ Hp Eq; rewrite Eq in Hp.
          assert (existsb (fun '(x, j) => lexp_eqb x y && Nat.eqb j i) (npos N1 ++ npos N2) = true) as Ht.
          { apply existsb_exists; exists (y, i); split; [exact Hp|rewrite (proj2 (lexp_eqb_eq y y) eq_refl), Nat.eqb_refl; reflexivity]. }
          congruence. }
        assert (E1 : coef_ent N1 y i = []) by (apply epart_none; intros e He; apply (Hn N1 e He); apply in_or_app; left;
          unfold npos; apply in_map_iff; exists e; split; [reflexivity|exact He]).
        assert (E2 : coef_ent N2 y i = []) by (apply epart_none; intros e He; apply (Hn N2 e He); apply in_or_app; right;
          unfold npos; apply in_map_iff; exists e; split; [reflexivity|exact He]).
        rewrite E1, E2; apply rr_refl.
  - rewrite (mpart_fresh N1 side1_labels side1_atoms ρ z i Hz), (mpart_fresh N2 side2_labels side2_atoms ρ z i Hz).
    rewrite (epart_fresh N1 side1_labels z i Hz), (epart_fresh N2 side2_labels z i Hz).
    apply rr_add; [|apply rr_refl].
    apply rr_rsum; intros a Ha; apply rr_mulr, all_conds_holds; [exact H|].
    unfold all_conds; apply in_or_app; right; apply in_or_app; right; apply in_map_iff; exists a; split; [reflexivity|exact Ha].
Qed.

Lemma mpart_zero (N : nf) z i : rsum (mval (fun _ => uzero) z i) (fst N) = rzero.
Proof. apply rsum_zero; intros m _; unfold mval; rewrite vget_uzero; destruct (Nat.leb _ _); apply rmul_zero_r. Qed.

Theorem conds_nec : (forall ρ z i, rr (vget (cden ρ N1) z i) (vget (cden ρ N2) z i)) -> holds (conds N1 N2).
Proof.
  intros H; unfold holds; rewrite Forall_forall; intros [p q] Hc; cbn [fst snd].
  unfold conds in Hc; apply dedup_in in Hc; [|apply pair_eqb_iff]; apply filter_In in Hc as [Hc _].
  unfold all_conds in Hc; apply in_app_or in Hc as [Hc|Hc]; [|apply in_app_or in Hc as [Hc|Hc]].
  - apply in_map_iff in Hc as [[x i] [Eq Hp]]; injection Eq as <- <-.
    assert (Hx : In x L) by (apply in_app_or in Hp as [Hp|Hp]; apply npos_labels in Hp; apply in_or_app; [left|right]; exact Hp).
    specialize (H (fun _ => uzero) (lab x) i); rewrite !vget_cden, !mpart_zero in H.
    rewrite (epart_lab N1 side1_labels x i Hx), (epart_lab N2 side2_labels x i Hx), !radd_zero_l in H; exact H.
  - apply in_flat_map in Hc as [a [Ha Hc]]; apply in_flat_map in Hc as [y [Hy Hc]].
    apply in_map_iff in Hc as [n [Eq Hn]]; injection Eq as <- <-; apply in_M in Hy.
    set (j := S (Nat.max (Nat.max (nmaxi N1) (nmaxi N2)) (Nat.max (nmaxk N1) (nmaxk N2)))).
    set (ρ := fun b => if batom_eqb b a then udelta (fvar (lab y) j) else uzero).
    specialize (H ρ (lab y) (j + n)); rewrite !vget_cden in H.
    rewrite (mpart_lab N1 side1_labels side1_atoms side1_k ρ y _ Hy), (mpart_lab N2 side2_labels side2_atoms side2_k ρ y _ Hy) in H.
    rewrite (epart_lab N1 side1_labels y _ Hy), (epart_lab N2 side2_labels y _ Hy) in H.
    assert (Hj : forall (N : nf), nmaxi N <= Nat.max (nmaxi N1) (nmaxi N2) -> coef_ent N y (j + n) = []).
    { intros N HN; apply epart_none; intros e He Eq; injection Eq as _ Ei; pose proof (nmaxi_le N e He); lia. }
    rewrite (Hj N1), (Hj N2) in H by lia; cbn [pden] in H; rewrite !radd_zero_r' in H.
    apply in_seq in Hn.
    assert (Pick : forall N, rsum (fun b => rsum (fun n' => rmul (pden (coef_C N b y n')) (Xv ρ (lab y) (j + n) b n')) ns) A
                             = pden (coef_C N a y n)).
    { intros N; rewrite (rsum_ext _ (fun b => if batom_eqb a b then pden (coef_C N b y n) else rzero)).
      - apply (rsum_single batom_eqb batom_eqb_iff (fun b => pden (coef_C N b y n))); [apply nodup_A|exact Ha].
      - intros b _; unfold Xv, ρ; destruct (batom_eqb b a) eqn:Eb.
        + apply batom_eqb_eq in Eb; subst b; rewrite batom_eqb_refl.
          rewrite (rsum_ext _ (fun n' => if Nat.eqb n n' then pden (coef_C N a y n') else rzero)).
          * apply (rsum_single Nat.eqb (fun a b => Nat.eqb_eq a b)); [apply nodup_ns|apply in_seq; lia].
          * intros n' Hn'; apply in_seq in Hn'.
            rewrite (proj2 (Nat.leb_le n' (j + n))) by lia; rewrite vget_udelta, String.eqb_refl; cbn [andb].
            destruct (Nat.eqb_spec n n') as [<-|Hne]; [rewrite (proj2 (Nat.eqb_eq _ _)) by lia; apply rmul_one_r|].
            rewrite (proj2 (Nat.eqb_neq _ _)) by lia; apply rmul_zero_r.
        + destruct (batom_eqb a b) eqn:Eb'; [apply batom_eqb_eq in Eb'; subst; rewrite batom_eqb_refl in Eb; discriminate|].
          apply rsum_zero; intros n' _; rewrite vget_uzero; destruct (Nat.leb _ _); apply rmul_zero_r. }
    rewrite !Pick in H; exact H.
  - apply in_map_iff in Hc as [a [Eq Ha]]; injection Eq as <- <-.
    destruct (fresh_label (map lab L)) as [z Hz].
    set (ρ := fun b => if batom_eqb b a then udelta (fvar z 0) else uzero).
    specialize (H ρ z 0); rewrite !vget_cden in H.
    rewrite (mpart_fresh N1 side1_labels side1_atoms ρ z 0 Hz), (mpart_fresh N2 side2_labels side2_atoms ρ z 0 Hz) in H.
    rewrite (epart_fresh N1 side1_labels z 0 Hz), (epart_fresh N2 side2_labels z 0 Hz), !radd_zero_r' in H.
    assert (Pick : forall N, rsum (fun b => rmul (pden (coef_T N b)) (vget (ρ b) z 0)) A = pden (coef_T N a)).
    { intros N; rewrite (rsum_ext _ (fun b => if batom_eqb a b then pden (coef_T N b) else rzero)).
      - apply (rsum_single batom_eqb batom_eqb_iff (fun b => pden (coef_T N b))); [apply nodup_A|exact Ha].
      - intros b _; unfold ρ; destruct (batom_eqb b a) eqn:Eb.
        + apply batom_eqb_eq in Eb; subst b; rewrite batom_eqb_refl, vget_udelta, String.eqb_refl; apply rmul_one_r.
        + destruct (batom_eqb a b) eqn:Eb'; [apply batom_eqb_eq in Eb'; subst; rewrite batom_eqb_refl in Eb; discriminate|].
          rewrite vget_uzero; apply rmul_zero_r. }
    rewrite !Pick in H; exact H.
Qed.

End Exact.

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

Fixpoint add_mono (m : mono) (ms : list mono) : list mono :=
  match ms with
  | [] => [m]
  | m' :: ms' =>
      if batom_eqb (ma m) (ma m') && list_eqb lexp_eqb (mt m) (mt m') && list_eqb lexp_eqb (mk m) (mk m')
      then Mono (padd (mc m') (mc m)) (ma m') (mt m') (mk m') :: ms'
      else m' :: add_mono m ms'
  end.

Fixpoint add_ent (e : ent) (es : list ent) : list ent :=
  match es with
  | [] => [e]
  | e' :: es' =>
      if lexp_eqb (ex e) (ex e') && Nat.eqb (ei e) (ei e')
      then Ent (ex e') (ei e') (padd (ec e') (ec e)) :: es'
      else e' :: add_ent e es'
  end.

Definition group (N : nf) : nf :=
  (filter (fun m => negb (poly_eqb (mc m) [])) (fold_left (fun acc m => add_mono m acc) (fst N) []),
   filter (fun e => negb (poly_eqb (ec e) [])) (fold_left (fun acc e => add_ent e acc) (snd N) [])).

Definition scale_show (c : poly) (v : vexp) : vexp := if poly_eqb c [[]] then v else VScale (pshow c) v.

Definition mono_show (m : mono) : vexp :=
  scale_show (mc m) (fold_right (fun y v => VCons v y SZero) (fold_right VTail (batom_show (ma m)) (mt m)) (mk m)).

Definition ent_show (e : ent) : vexp := scale_show (ec e) (VDelta (XF (ex e) (N.of_nat (ei e)))).

Fixpoint vsum (l : list vexp) : vexp := match l with [] => VZero | [v] => v | v :: l' => VAdd v (vsum l') end.

Definition lmax (l : list lexp) : option lexp :=
  fold_left (fun acc y => match acc with Some x => if le_of lexp_cmp y x then Some x else Some y | None => Some y end) l None.

(** The label to take out as the outer [ucons]: one every monomial is
    shifted along (the greatest), or, with no monomials, an entry's. *)
Definition pick_label (N : nf) : option lexp :=
  match fst N with
  | m :: _ => lmax (filter (fun y => forallb (fun m' => existsb (lexp_eqb y) (mk m')) (fst N)) (mk m))
  | [] => match snd N with e :: _ => Some (ex e) | [] => None end
  end.

Definition extract (y : lexp) (N : nf) : nf * poly :=
  ((map (fun m => Mono (mc m) (ma m) (mt m) (lremove1 y (mk m))) (fst N),
    flat_map (fun e => if lexp_eqb (ex e) y then match ei e with 0 => [] | S i => [Ent y i (ec e)] end else [e]) (snd N)),
   psum (map ec (filter (fun e => lexp_eqb (ex e) y && Nat.eqb (ei e) 0) (snd N)))).

Fixpoint disp (fuel : nat) (N : nf) : vexp :=
  match fuel with
  | 0 => vsum (map mono_show (fst N) ++ map ent_show (snd N))
  | S fuel' =>
      match pick_label N with
      | Some y => let '(N', s) := extract y N in VCons (disp fuel' N') y (pshow s)
      | None => vsum (map mono_show (fst N) ++ map ent_show (snd N))
      end
  end.

Definition nsize (N : nf) : nat :=
  fold_right (fun m acc => List.length (mk m) + acc) 0 (fst N) + fold_right (fun e acc => S (ei e) + acc) 0 (snd N).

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
          let D := disp (nsize G) G in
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

Lemma vcanon_spec l e1 e2 C1 C2 : lfacts_ok le l -> vcanon (order_of l) e1 e2 = Some (C1, C2) ->
  decided (order_of l) (nlabels C1 ++ nlabels C2) = true /\
  exists ρ, vden e1 = cden ρ C1 /\ vden e2 = cden ρ C2.
Proof.
  intros Hl; pose proof (order_of_ok le l Hl) as HF; unfold vcanon.
  destruct (vnorm (order_of l) e1) as [N1|] eqn:E1; [|discriminate].
  destruct (vnorm (order_of l) e2) as [N2|] eqn:E2; [|discriminate].
  destruct (canon (order_of l) (taus (fst N1 ++ fst N2)) N1) as [D1|] eqn:G1; [|discriminate].
  destruct (canon (order_of l) (taus (fst N1 ++ fst N2)) N2) as [D2|] eqn:G2; [|discriminate].
  destruct (decided _ _) eqn:Hd; [|discriminate]; intros H; injection H as <- <-; split; [exact Hd|].
  destruct (canon_sound le ve xe se _ HF _ _ _ G1) as [S1 T1], (canon_sound le ve xe se _ HF _ _ _ G2) as [S2 T2].
  eexists; split.
  - rewrite <- (vnorm_sound le ve xe se _ HF _ _ E1), <- S1; apply (cden_canon le ve xe se _ _ T1).
  - rewrite <- (vnorm_sound le ve xe se _ HF _ _ E2), <- S2; apply (cden_canon le ve xe se _ _ T2).
Qed.

Theorem ule_reduce l e1 e2 cs : lfacts_ok le l -> vconds (order_of l) e1 e2 = Some cs ->
  shown rle (show_conds cs) -> ule (vden e1) (vden e2).
Proof.
  intros Hl; unfold vconds; destruct (vcanon _ e1 e2) as [[C1 C2]|] eqn:E; [|discriminate]; intros H; injection H as <-.
  intros Hc; destruct (vcanon_spec l e1 e2 C1 C2 Hl E) as [Hd [ρ [-> ->]]].
  intros z i; apply (conds_suff le ve xe se _ (order_of_ok le l Hl) rle rle_refl radd_mono
                       (fun a a' c H => rmul_mono a a' c c H (rle_refl c)) C1 C2 Hd), shown_holds, Hc.
Qed.

Theorem ueq_reduce l e1 e2 cs : lfacts_ok le l -> vconds (order_of l) e1 e2 = Some cs ->
  shown eq (show_conds cs) -> vden e1 = vden e2.
Proof.
  intros Hl; unfold vconds; destruct (vcanon _ e1 e2) as [[C1 C2]|] eqn:E; [|discriminate]; intros H; injection H as <-.
  intros Hc; destruct (vcanon_spec l e1 e2 C1 C2 Hl E) as [Hd [ρ [-> ->]]].
  apply vmap_ext; intros z i; apply (conds_suff le ve xe se _ (order_of_ok le l Hl) eq (@eq_refl R)
    (fun a a' b b' H1 H2 => f_equal2 radd H1 H2) (fun a a' c H => f_equal (fun x => rmul x c) H) C1 C2 Hd), shown_holds, Hc.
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
    Control.refine (fun () => '(@eq_ind_r $ty $x' $mot (_ : $g') $x $eqp))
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
    if eqn then Control.refine (fun () => '(@ueq_reduce $r $rs $rl $le $ve $xe $se $l $e1 $e2 $nl $hl $pf I))
    else Control.refine (fun () => '(@ule_reduce $r $rs $rl $le $ve $xe $se $l $e1 $e2 $nl $hl $pf I))
  else in_place h.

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
        (if eqn then Control.refine (fun () => '(@req_reduce $r $rs $rl $le $ve $xe $se $l $s1 $s2 $p $q $hl $pf eq_refl))
         else Control.refine (fun () => '(@rle_reduce $r $rs $rl $le $ve $xe $se $l $s1 $s2 $p $q $hl $pf (@rle_refl $r $rs $rl _))))
      else if Bool.and (Constr.equal x x') (Constr.equal y y') then ()
      else
        let rel := if eqn then Names.app constr:(@eq) [r] else Names.app (h.(h_rle)) [r; rs] in
        let g := Names.app rel [x'; y'] in
        (if eqn then Control.refine (fun () => '(@req_reduce $r $rs $rl $le $ve $xe $se $l $s1 $s2 $p $q $hl $pf (_ : $g)))
         else Control.refine (fun () => '(@rle_reduce $r $rs $rl $le $ve $xe $se $l $s1 $s2 $p $q $hl $pf (_ : $g))))
  | None => ()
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
