(** * Two sorts: the commuting law of a pair, at any positions

    The law of a pair of sorts (the first's substitution moves past the
    second's) is stated at a two-hole zipper: the first sort's zipper,
    with the second sort's scope inserted at a position [q] of its right
    part, held apart.  Every definition is generic in the number of sorts
    around and between the two: the second sort's Kleisli function and
    variables are moved to the first's zipper one sort at a time
    ([tr_kl], [tr_var]), each move the same vector by computation.

    The first sort's function is taken without the second sort ([IKl]):
    its carrier does not have it, so its morphisms are at the zipper
    without it, whatever the second sort's scope.

    This file replaces [Commute.v]'s law (fixed orientation, distance
    known only at registration); the weakening and [names] move to it
    next. *)

From Stdlib Require Import Arith List StrictProp.
From ShiftedNames.Core Require Import Label Var Adjustment Scoped Indexed Sorts.
From ShiftedNames.Core Require Syntax.
Import Syntax (ext, ext_here, ext_under, ext_depth, ext_app).

Fixpoint ext_inp {N M K L} (e : ext N M K L) : ext N N K K :=
  match e in ext _ _ K0 L0 return ext N N K0 K0 with ext_here => ext_here | ext_under e => ext_under (ext_inp e) end.
Fixpoint ext_out {N M K L} (e : ext N M K L) : ext M M L L :=
  match e in ext _ _ K0 L0 return ext M M L0 L0 with ext_here => ext_here | ext_under e => ext_under (ext_out e) end.

Definition tg : Type := both nat nat.

(** ** One entry inserted in a vector

    [ins b q y r]: [y] at position [q] of [r] (at its end when [q] is
    past it). *)
Fixpoint ins (b q y : nat) {struct q} : vec b -> vec (S b) :=
  match q with
  | 0 => fun r => pair y r
  | S q => match b as b0 return vec b0 -> vec (S b0) with
           | 0 => fun r => pair y r
           | S b => fun r => pair (first r) (ins b q y (second r))
           end
  end.

(** Witnesses with the inserted entry two-sided: its input side, its
    output side, and under a binder at [p] (the inserted entry's, or
    another's). *)
Fixpoint wq_in (b q : nat) {struct q} : forall (B K : vec b) (Bq Mq Kq Lq : nat),
    wit (S b) (ins b q Bq B) (ins b q Mq B) (ins b q Kq K) (ins b q Lq K) ->
    wit (S b) (ins b q Bq B) (ins b q Bq B) (ins b q Kq K) (ins b q Kq K).
Proof.
  destruct q as [|q]; intros B K Bq Mq Kq Lq w.
  - exact (pair (ext_inp (first w)) (second w)).
  - destruct b as [|b]; [exact (pair (ext_inp (first w)) (second w))|].
    exact (pair (first w) (wq_in b q _ _ _ _ _ _ (second w))).
Defined.

Fixpoint wq_out (b q : nat) {struct q} : forall (B K : vec b) (Bq Mq Kq Lq : nat),
    wit (S b) (ins b q Bq B) (ins b q Mq B) (ins b q Kq K) (ins b q Lq K) ->
    wit (S b) (ins b q Mq B) (ins b q Mq B) (ins b q Lq K) (ins b q Lq K).
Proof.
  destruct q as [|q]; intros B K Bq Mq Kq Lq w.
  - exact (pair (ext_out (first w)) (second w)).
  - destruct b as [|b]; [exact (pair (ext_out (first w)) (second w))|].
    exact (pair (first w) (wq_out b q _ _ _ _ _ _ (second w))).
Defined.

(** Under a binder at position [p] of the whole vector: the inserted
    entry's ([qbump]) or one of [r]'s ([kbump]). *)
Fixpoint qbump (b q p y : nat) {struct q} : nat :=
  match q, p with
  | 0, 0 => S y
  | 0, S _ => y
  | S q, 0 => match b with 0 => S y | S _ => y end
  | S q, S p => match b with 0 => y | S b => qbump b q p y end
  end.

Fixpoint kbump (b q p : nat) {struct q} : vec b -> vec b :=
  match q, p with
  | 0, 0 => fun r => r
  | 0, S p => fun r => upd b p (S (get b p r)) r
  | S q, 0 => match b as b0 return vec b0 -> vec b0 with 0 => fun r => r | S b => fun r => pair (S (first r)) (second r) end
  | S q, S p => match b as b0 return vec b0 -> vec b0 with 0 => fun r => r | S b => fun r => pair (first r) (kbump b q p (second r)) end
  end.

Fixpoint wunder2 (b q : nat) {struct q} : forall (p : nat) (B K : vec b) (Bq Mq Kq Lq : nat),
    wit (S b) (ins b q Bq B) (ins b q Mq B) (ins b q Kq K) (ins b q Lq K) ->
    wit (S b) (ins b q Bq B) (ins b q Mq B) (ins b q (qbump b q p Kq) (kbump b q p K)) (ins b q (qbump b q p Lq) (kbump b q p K)).
Proof.
  destruct q as [|q]; intros p B K Bq Mq Kq Lq w; destruct p as [|p].
  - exact (pair (ext_under (first w)) (second w)).
  - exact (pair (first w) (wunder b p _ _ _ _ (second w))).
  - destruct b as [|b]; [exact (pair (ext_under (first w)) (second w))|].
    exact (pair (ext_under (first w)) (second w)).
  - destruct b as [|b]; [exact w|].
    exact (pair (first w) (wunder2 b q p _ _ _ _ _ _ (second w))).
Defined.

(** ** Two holes

    The first sort is the focus of a zipper; the second is inserted at
    position [q] of its right part ([b] other sorts there).  The two
    outputs are [M]: [first M] the first sort's, [second M] the
    second's. *)
Section Right.

Context {a b : nat} (q : nat).

Definition two : Type := both (scopes a b) nat.

(** The first sort's view. *)
Definition zi (Z : two) : scopes a (S b) :=
  pair (zleft (first Z)) (pair (focus (first Z)) (ins b q (second Z) (zright (first Z)))).
Definition setx (Z : two) (k : nat) : two := pair (refocus (first Z) k) (second Z).
Definition sety (Z : two) (k : nat) : two := pair (first Z) k.

Definition step2 (B : two) (M : tg) (K : two) (L : tg) : Type :=
  both (wit a (zleft (first B)) (zleft (first B)) (zleft (first K)) (zleft (first K)))
    (both (ext (focus (first B)) (first M) (focus (first K)) (first L))
          (wit (S b) (ins b q (second B) (zright (first B))) (ins b q (second M) (zright (first B)))
                     (ins b q (second K) (zright (first K))) (ins b q (second L) (zright (first K))))).

(** The second sort's descent: its entry two-sided, the focus one-sided. *)
Definition jstep (B : two) (Mq : nat) (K : two) (Lq : nat) : Type :=
  both (wit a (zleft (first B)) (zleft (first B)) (zleft (first K)) (zleft (first K)))
    (both (ext (focus (first B)) (focus (first B)) (focus (first K)) (focus (first K)))
          (wit (S b) (ins b q (second B) (zright (first B))) (ins b q Mq (zright (first B)))
                     (ins b q (second K) (zright (first K))) (ins b q Lq (zright (first K))))).

(** The four views: each sort's descent, the other at its input side or
    its output side. *)
Definition viL {B M K L} (X : step2 B M K L) : descent a (S b) (zi B) (first M) (zi K) (first L) :=
  pair (first X) (pair (first (second X)) (wq_in b q _ _ _ _ _ _ (second (second X)))).
Definition viR {B M K L} (X : step2 B M K L)
    : descent a (S b) (zi (sety B (second M))) (first M) (zi (sety K (second L))) (first L) :=
  pair (first X) (pair (first (second X)) (wq_out b q _ _ _ _ _ _ (second (second X)))).
Definition vjL {B M K L} (X : step2 B M K L) : jstep B (second M) K (second L) :=
  pair (first X) (pair (ext_inp (first (second X))) (second (second X))).
Definition vjR {B M K L} (X : step2 B M K L) : jstep (setx B (first M)) (second M) (setx K (first L)) (second L) :=
  pair (first X) (pair (ext_out (first (second X))) (second (second X))).

(** Under a binder of sort [t] (numbered from the left). *)
Definition z2up (t : nat) (K : two) : two :=
  match Nat.compare t a with
  | Lt => pair (pair (upd a (a - S t) (S (get a (a - S t) (zleft (first K)))) (zleft (first K))) (second (first K))) (second K)
  | Eq => pair (pair (zleft (first K)) (pair (S (focus (first K))) (zright (first K)))) (second K)
  | Gt => pair (pair (zleft (first K)) (pair (focus (first K)) (kbump b q (t - S a) (zright (first K)))))
               (qbump b q (t - S a) (second K))
  end.

Definition l2up (t : nat) (L : tg) : tg :=
  match Nat.compare t a with
  | Lt => L
  | Eq => pair (S (first L)) (second L)
  | Gt => pair (first L) (qbump b q (t - S a) (second L))
  end.

Definition under2 (t : nat) {B M K L} (X : step2 B M K L) : step2 B M (z2up t K) (l2up t L).
Proof.
  unfold z2up, l2up; destruct (Nat.compare t a).
  - exact (pair (first X) (pair (ext_under (first (second X))) (second (second X)))).
  - exact (pair (wunder a (a - S t) _ _ _ _ (first X)) (second X)).
  - exact (pair (first X) (pair (first (second X)) (wunder2 b q (t - S a) _ _ _ _ _ _ (second (second X))))).
Defined.

Definition shere2 {B M} : step2 B M B M := pair (whome a _ _) (pair ext_here (whome (S b) _ _)).

End Right.

Arguments two : clear implicits.
Arguments zi {a b} q Z.
Arguments jstep {a b} q B Mq K Lq.
Arguments step2 {a b} q B M K L.

(** ** The second sort's function, seen from the first

    The second sort's morphisms and Kleisli function on [T] (its payloads
    [P]), at two-hole zippers. *)
Definition ymorph {a b : nat} (q : nat) (P : two a b -> Type) (B : two a b) (Mq : nat) : Type :=
  forall K L, jstep q B Mq K L -> var (second K) -> P (sety K L).

Definition jkl {a b : nat} (q : nat) (T : arity (radd a (S (S b)))) (P : two a b -> Type) : Type :=
  forall B Mq (f : ymorph q P B Mq) K L, jstep q B Mq K L -> T @ zi q K -> T @ zi q (sety K L).

(** The class of the second sort's Kleisli function on [T], [q + 1]
    sorts right of the first: found by search through [JKl]'s
    instances, one sort at a time. *)
Fixpoint jview_kl (q : nat) : forall (a b : nat), arity (radd a (S (S b))) -> Type.
Proof.
  destruct q as [|q]; intros a b T; [exact (SortKleisli (S a) b T)|].
  destruct b as [|b]; [exact (SortKleisli (S a) 0 T) | exact (jview_kl q (S a) b T)].
Defined.

Fixpoint jview_var (q : nat) : forall (a b : nat), arity (radd a (S (S b))) -> Type.
Proof.
  destruct q as [|q]; intros a b T; [exact (forall K : scopes (S a) b, var (focus K) -> T @ K)|].
  destruct b as [|b]; [exact (forall K : scopes (S a) 0, var (focus K) -> T @ K) | exact (jview_var q (S a) b T)].
Defined.

(** Moving the first sort's zipper one sort right. *)
Definition zmv {a b} (Z : two a (S b)) : two (S a) b :=
  pair (pair (pair (focus (first Z)) (zleft (first Z))) (pair (first (zright (first Z))) (second (zright (first Z))))) (second Z).
Definition zunmv {a b} (Z : two (S a) b) : two a (S b) :=
  pair (pair (second (zleft (first Z))) (pair (first (zleft (first Z))) (pair (focus (first Z)) (zright (first Z))))) (second Z).

(** The second sort's view, when it is next. *)
Definition zj0 {a b} (Z : two a b) : scopes (S a) b :=
  pair (pair (focus (first Z)) (zleft (first Z))) (pair (second Z) (zright (first Z))).
Definition zunj0 {a b} (K : scopes (S a) b) : two a b :=
  pair (pair (second (zleft K)) (pair (first (zleft K)) (zright K))) (focus K).

(** The second sort's descent, seen from it, when it is next. *)
Definition jto0 {a b} {B : two a b} {Mq} {K : two a b} {Lq} (y : jstep 0 B Mq K Lq) : descent (S a) b (zj0 B) Mq (zj0 K) Lq :=
  pair (pair (first (second y)) (first y)) (pair (first (second (second y))) (second (second (second y)))).

(** The second sort's descent, the first's zipper moved one sort right. *)
Definition jmv {a b} (q : nat) {B : two a (S b)} {Mq} {K : two a (S b)} {Lq} (y : jstep (S q) B Mq K Lq)
    : jstep q (zmv B) Mq (zmv K) Lq :=
  pair (pair (first (second y)) (first y)) (pair (first (second (second y))) (second (second (second y)))).

Fixpoint tr_kl (q : nat) : forall (a b : nat) (T : arity (radd a (S (S b)))), jview_kl q a b T -> jkl (a := a) (b := b) q T (fun K => T @ zi q K).
Proof.
  destruct q as [|q]; intros a b T kj.
  - exact (fun B Mq f K L y t =>
      kj (zj0 B) Mq
         (fun K' L' x' v => f (zunj0 K') L' (pair (second (first x')) (pair (first (first x')) (pair (first (second x')) (second (second x'))))) v)
         (zj0 K) L
         (pair (pair (first (second y)) (first y)) (pair (first (second (second y))) (second (second (second y)))))
         t).
  - destruct b as [|b]; cbn in kj.
    + exact (fun B Mq f K L y t =>
        kj (zj0 B) Mq
           (fun K' L' x' v => f (zunj0 K') L' (pair (second (first x')) (pair (first (first x')) (pair (first (second x')) (second (second x'))))) v)
           (zj0 K) L
           (pair (pair (first (second y)) (first y)) (pair (first (second (second y))) (second (second (second y)))))
           t).
    + exact (fun B Mq f K L y t =>
        tr_kl q (S a) b T kj (zmv B) Mq
           (fun K' L' y' v => f (zunmv K') L' (pair (second (first y')) (pair (first (first y')) (pair (first (second y')) (second (second y'))))) v)
           (zmv K) L
           (pair (pair (first (second y)) (first y)) (pair (first (second (second y))) (second (second (second y)))))
           t).
Defined.

Fixpoint tr_var (q : nat) : forall (a b : nat) (T : arity (radd a (S (S b)))), jview_var q a b T ->
    forall K : two a b, var (second K) -> T @ zi q K.
Proof.
  destruct q as [|q]; intros a b T tv.
  - exact (fun K v => tv (zj0 K) v).
  - destruct b as [|b]; cbn in tv; [exact (fun K v => tv (zj0 K) v)|].
    exact (fun K v => tr_var q (S a) b T tv (zmv K) v).
Defined.

Class JKl (q a b : nat) (T : arity (radd a (S (S b)))) := jkl_of : jview_kl q a b T.
#[export] Instance jkl_0 {a b T} {kp : SortKleisli (S a) b T} : JKl 0 a b T := kp.
#[export] Instance jkl_S0 {a q T} {kp : SortKleisli (S a) 0 T} : JKl (S q) a 0 T := kp.
#[export] Instance jkl_SS {a b q T} {k : JKl q (S a) b T} : JKl (S q) a (S b) T := k.

(** ** The first sort's function, without the second sort

    Its carrier [C] does not have the second sort: its morphisms are at
    the zipper without it ([first B], the sorts [s] keeps), whatever the
    second sort's scope.  From the user's Kleisli function (whose mask
    skips the second sort) by conversion, at the user's sorts
    ([ikl_of]). *)
Definition ikl {a b : nat} (q : nat) (s : mask) (C : arity (radd (lkept s a) (S (rkept s a b)))) (T : arity (radd a (S (S b)))) : Type :=
  forall (B : two a b) mx (g : morph_in s (first B) mx C) K L, descent a (S b) (zi q B) mx (zi q K) L -> T @ zi q K -> T @ zi q (setx K L).

Class IKl {a b : nat} (q : nat) (s : mask) (C : arity (radd (lkept s a) (S (rkept s a b)))) (T : arity (radd a (S (S b)))) :=
  ikl_of : ikl q s C T.

(** ** The law of a pair: the first sort past the second's own family *)
Section Law.

Context {a b : nat} (q : nat) {s : mask} {C : arity (radd (lkept s a) (S (rkept s a b)))} {T : arity (radd a (S (S b)))}.
Context (kx : ikl q s C T) (ky : jkl q T (fun K => T @ zi q K)) (yv : forall K : two a b, var (second K) -> T @ zi q K).

Record commute_own : Prop := {
  c_var : forall B mx (g : morph_in s (first B) mx C) K L (x : descent a (S b) (zi q B) mx (zi q K) L) v,
    kx B mx g K L x (yv K v) = yv (setx K L) v;
  c_move : forall B M (g : morph_in s (first B) (first M) C) (f : ymorph q (fun K => T @ zi q K) B (second M))
      (f' : ymorph q (fun K => T @ zi q K) (setx B (first M)) (second M)),
    (forall K L (X : step2 q B M K L) v,
       kx (sety B (second M)) (first M) g _ _ (viR q X) (f _ _ (vjL q X) v) = f' _ _ (vjR q X) v) ->
    forall K L (X : step2 q B M K L) t,
      kx (sety B (second M)) (first M) g _ _ (viR q X) (ky B (second M) f _ _ (vjL q X) t)
      = ky _ _ f' _ _ (vjR q X) (kx B (first M) g _ _ (viL q X) t) }.

End Law.

(** The class: the first sort (the focus of [kx]) past the second, [q +
    1] sorts to its right, whose Kleisli function on [T] is found by
    search and whose variables are [tv]. *)
Class Commute {a b : nat} (q : nat) {s C} (T : arity (radd a (S (S b)))) {kx : IKl q s C T} {kj : JKl q a b T} (tv : jview_var q a b T) : Prop :=
  commute_ok : commute_own q kx (tr_kl q a b T kj) (tr_var q a b T tv).

(** The law's proof: [g] keeps the variables by computation; the move by
    recursion on the term.  At a variable the hypothesis; under a binder
    of sort [t] the witness goes under it; at a family inside, the two
    sides' restricted witnesses are the same by computation. *)
Ltac commute_ih IH X :=
  first [ exact (IH _ _ (under2 _ 0 X) _) | exact (IH _ _ (under2 _ 1 X) _) | exact (IH _ _ (under2 _ 2 X) _)
        | exact (IH _ _ (under2 _ 3 X) _) | exact (IH _ _ (under2 _ 4 X) _) | exact (IH _ _ X _) ].

Ltac path_eq X :=
  clear - X; cbv [viL viR vjL vjR restrict restrict_lr srestrict_lr zi sety setx wq_in wq_out zsub zrestr];
  cbn [first second wrestr ins]; reflexivity.

Ltac commute_proof :=
  let IH := fresh "IH" in let X := fresh "X" in let t := fresh "t" in let Hf := fresh "Hf" in
  unfold Commute; constructor;
  [ intros; reflexivity
  | intros ? ? ? ? ? Hf; fix IH 4; intros ? ? X t; destruct t; cbn;
    first [ exact (Hf _ _ X _) | f_equal; first [ reflexivity | commute_ih IH X | path_eq X | f_equal; path_eq X ] ] ].

(** ** The first sort's function: its descents without the second sort,
    and its laws *)

(** A witness without the inserted entry. *)
Fixpoint wdel (b q : nat) {struct q} : forall (B K : vec b) (Bq Kq : nat),
    wit (S b) (ins b q Bq B) (ins b q Bq B) (ins b q Kq K) (ins b q Kq K) -> wit b B B K K.
Proof.
  destruct q as [|q]; intros B K Bq Kq w; [exact (second w)|].
  destruct b as [|b]; [exact (second w)|].
  exact (pair (first w) (wdel b q _ _ _ _ (second w))).
Defined.

Definition jfree {a b} (q : nat) {B : two a b} {M} {K : two a b} {L} (x : descent a (S b) (zi q B) M (zi q K) L)
    : descent a b (first B) M (first K) L :=
  pair (first x) (pair (first (second x)) (wdel b q _ _ _ _ (second (second x)))).

Section IklLaws.

Context {a b : nat} (q : nat) {s : mask} {C : arity (radd (lkept s a) (S (rkept s a b)))} {T : arity (radd a (S (S b)))}.
Context (kx : ikl q s C T) {kc : SortKleisli (lkept s a) (rkept s a b) C} {sc : SortSyntax (lkept s a) (rkept s a b) C}.

(** The family laws of the first sort's function ([fam_laws]), at the
    two-hole zippers. *)
Record ikl_laws : Prop := {
  il_ext : forall B M (f g : morph_in s (first B) M C), (forall K L x v, f K L x v = g K L x v) ->
    forall K L (x : descent a (S b) (zi q B) M (zi q K) L) t, kx B M f K L x t = kx B M g K L x t;
  il_rebase : forall B M (f : morph_in s (first B) M C) K1 L1 (x1 : descent a (S b) (zi q B) M (zi q K1) L1)
      K L (x : descent a (S b) (zi q K1) L1 (zi q K) L) t,
    kx K1 L1 (rebase_m _ _ (restrict s (jfree q x1)) f) K L x t = kx B M f K L (fapp x1 x) t;
  il_unit : forall B K (x : descent a (S b) (zi q B) (focus (first B)) (zi q K) (focus (first K))) t,
    kx B (focus (first B)) (unit_m _ _ C svar (B := zsub s (first B))) K (focus (first K)) x t = t;
  il_assoc : forall B M Mi (g : morph_in s (refocus (first B) Mi) M C) (f : morph_in s (first B) Mi C)
      K L (x : descent a (S b) (zi q B) M (zi q K) L) t,
    kx B M (comp_m _ _ C skleisli (B := zsub s (first B)) (M := M) Mi g f) K L x t
    = kx (setx B Mi) M g (setx K (fmid Mi x)) L (fright Mi x) (kx B Mi f K (fmid Mi x) (fleft Mi x) t) }.

End IklLaws.

Class IKlLaws {a b : nat} (q : nat) {s : mask} {C : arity (radd (lkept s a) (S (rkept s a b)))} {T : arity (radd a (S (S b)))}
    (kx : IKl q s C T) {kc : SortKleisli (lkept s a) (rkept s a b) C} {sc : SortSyntax (lkept s a) (rkept s a b) C} : Prop :=
  ikl_ok : ikl_laws q kx.

(** ** Found from the user's instances

    The first sort's function without the second sort, and its laws, are
    the user's [FamKleisli] and [FamSyntax] at the user's sorts, by
    conversion: the mask without the second sort's entry ([mdrop]). *)
Fixpoint mdrop (p : nat) (s : mask) : mask :=
  match s with nil => nil | cons c s' => match p with 0 => s' | S p => cons c (mdrop p s') end end.

Ltac ikl_from_fam :=
  lazymatch goal with |- @IKl ?a ?b ?q ?s ?C ?T =>
    let k := constr:(_ : FamKleisli a (S b) _ _ T) in
    lazymatch type of k with FamKleisli _ _ ?sf ?Cf _ =>
      unify s (mdrop (a + S q) sf); unify C Cf;
      exact (fun B mx g K L x t => @fkleisli a (S b) sf Cf T k (zi q B) mx g (zi q K) L x t)
    end
  end.

Ltac ikl_laws_from_fam :=
  lazymatch goal with |- @IKlLaws ?a ?b ?q ?s ?C ?T ?kx ?kc ?sc =>
    let k := constr:(_ : FamKleisli a (S b) _ _ T) in
    lazymatch type of k with FamKleisli _ _ ?sf ?Cf _ =>
    (* the function, as [ikl_from_fam] gives it, if not yet found *)
    unify s (mdrop (a + S q) sf); unify C Cf;
    unify kx (fun B mx g K L x t => @fkleisli a (S b) sf Cf T k (zi q B) mx g (zi q K) L x t);
    let fx := constr:(_ : FamSyntax a (S b) sf Cf T) in
    unfold IKlLaws; constructor;
    [ intros B M f g E K L x t; exact (fk_ext fx (B := zi q B) (M := M) f g E x t)
    | intros B M f K1 L1 x1 K L x t; exact (fk_rebase fx (B := zi q B) (M := M) f x1 x t)
    | intros B K x t; exact (fk_unit fx (B := zi q B) x t)
    | intros B M Mi g f K L x t; exact (fk_assoc fx (B := zi q B) (M := M) Mi g f x t) ]
    end
  end.

#[export] Hint Extern 1 (IKl _ _ _ _) => ikl_from_fam : typeclass_instances.
#[export] Hint Extern 1 (IKlLaws _ _) => ikl_laws_from_fam : typeclass_instances.

(** ** The law of a pair on a family that is neither sort's own

    The second sort's function on [T] is a family's ([kt], its carrier
    [Cy] over the sorts [sy] keeps), next to the first sort (for now).
    The hypothesis is the pair's law on that carrier, at the views
    restricted to it: [FHyp], written at the user's sorts (by search),
    where the restrictions compute; the first sort leaves the carrier
    alone when the carrier does not have it. *)
Section LawF.

Context {a b : nat} {s : mask} {C : arity (radd (lkept s a) (S (rkept s a b)))} {T : arity (radd a (S (S b)))}.
Context (kx : ikl 0 s C T) {sy : mask} {Cy : arity (radd (lkept sy (S a)) (S (rkept sy (S a) b)))} (kt : FamKleisli (S a) b sy Cy T).

(** The second sort's function, seen from the first. *)
Definition kyF (B : two a b) Mq (f : morph_in sy (zj0 B) Mq Cy) (K : two a b) L (y : jstep 0 B Mq K L) (t : T @ zi 0 K)
    : T @ zi 0 (sety K L) :=
  fkleisli (kt := kt) (zj0 B) Mq f (jto0 y) t.

Definition fhyp_ty : Type :=
  forall (B : two a b) (M : tg), morph_in s (first B) (first M) C -> morph_in sy (zj0 B) (second M) Cy ->
    morph_in sy (zj0 (setx B (first M))) (second M) Cy -> Prop.

Definition commute_fam (H : fhyp_ty) : Prop :=
  forall B M g f f', H B M g f f' ->
    forall K L (X : step2 0 B M K L) t,
      kx (sety B (second M)) (first M) g _ _ (viR 0 X) (kyF B (second M) f _ _ (vjL 0 X) t)
      = kyF (setx B (first M)) (second M) f' (setx K (first L)) (second L) (vjR 0 X) (kx B (first M) g _ _ (viL 0 X) t).

End LawF.

Class FHyp {a b : nat} {s C T} (kx : IKl (a := a) (b := b) 0 s C T) {sy Cy} (kt : FamKleisli (S a) b sy Cy T) :=
  fhyp : @fhyp_ty a b s C sy Cy.

Class CommuteF {a b : nat} {s C T} {kx : IKl (a := a) (b := b) 0 s C T} {sy Cy} (kt : FamKleisli (S a) b sy Cy T)
    {fh : FHyp kx kt} : Prop :=
  commuteF_ok : commute_fam kx kt fh.

(** The hypothesis, at the user's sorts: the first sort's function on
    the carrier, if it has one (else the carrier is left alone), and the
    carrier's own Kleisli function, along the views restricted to the
    carrier. *)
Ltac fhyp_build :=
  lazymatch goal with |- @FHyp ?a ?b ?s ?C ?T ?kx ?sy ?Cy ?kt =>
    first
      [ let la := eval compute in (lkept sy a) in let lb := eval compute in (rkept sy a (S b)) in
        let ya := eval compute in (lkept sy (S a)) in let yb := eval compute in (rkept sy (S a) b) in
        let kc := constr:(_ : FamKleisli la lb _ _ Cy) in
        let kp := constr:(_ : SortKleisli ya yb Cy) in
        exact (fun B M g f f' => forall K L (X : step2 0 B M K L) A,
                 fkleisli (kt := kc) (zsub sy (zi 0 (sety B (second M)))) (first M) g (restrict sy (viR 0 X))
                   (skleisli (kp := kp) (zsub sy (zj0 B)) (second M) f (restrict sy (jto0 (vjL 0 X))) A)
                 = skleisli (kp := kp) (zsub sy (zj0 (setx B (first M)))) (second M) f' (restrict sy (jto0 (vjR 0 X)))
                     (fkleisli (kt := kc) (zsub sy (zi 0 B)) (first M) g (restrict sy (viL 0 X)) A))
      | let ya := eval compute in (lkept sy (S a)) in let yb := eval compute in (rkept sy (S a) b) in
        let kp := constr:(_ : SortKleisli ya yb Cy) in
        exact (fun B M g f f' => forall K L (X : step2 0 B M K L) A,
                 skleisli (kp := kp) (zsub sy (zj0 B)) (second M) f (restrict sy (jto0 (vjL 0 X))) A
                 = skleisli (kp := kp) (zsub sy (zj0 (setx B (first M)))) (second M) f' (restrict sy (jto0 (vjR 0 X))) A) ]
  end.

#[export] Hint Extern 1 (FHyp _ _) => fhyp_build : typeclass_instances.

(** The law's proof: by recursion on the term; at the carrier inside, the
    hypothesis; under a binder, the witness goes under it. *)
Ltac commuteF_proof :=
  let IH := fresh "IH" in let X := fresh "X" in let t := fresh "t" in let Hf := fresh "Hf" in
  unfold CommuteF, commute_fam; intros ? ? ? ? ? Hf; fix IH 4; intros ? ? X t; destruct t; cbn;
  first [ reflexivity | f_equal; first [ reflexivity | exact (Hf _ _ X _) | commute_ih IH X | path_eq X | f_equal; path_eq X ] ].
