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
    without it, whatever the second sort's scope. *)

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
    position [q] of one of its two parts: its left part ([SL]: [a] other
    sorts there, nearest first) or its right part ([SR]: [b] other sorts
    there).  Everything below is written once, by cases on the side, so
    nothing depends on the order of the two sorts.  The two outputs are
    [M]: [first M] the first sort's, [second M] the second's. *)

Inductive side : Type := SL | SR.

(** The zipper's sizes, the second sort inserted. *)
Definition szl (d : side) (a : nat) : nat := match d with SL => S a | SR => a end.
Definition szr (d : side) (b : nat) : nat := match d with SL => b | SR => S b end.

Definition two (a b : nat) : Type := both (scopes a b) nat.

(** The first sort's view: its two parts, the second sort inserted in
    one; its focus the same on both sides. *)
Definition zl {a b} (d : side) (q : nat) (Z : two a b) : vec (szl d a) :=
  match d as d0 return vec (szl d0 a) with
  | SL => ins a q (second Z) (zleft (first Z))
  | SR => zleft (first Z)
  end.
Definition zr {a b} (d : side) (q : nat) (Z : two a b) : vec (szr d b) :=
  match d as d0 return vec (szr d0 b) with
  | SL => zright (first Z)
  | SR => ins b q (second Z) (zright (first Z))
  end.
Definition zi {a b} (d : side) (q : nat) (Z : two a b) : scopes (szl d a) (szr d b) :=
  pair (zl d q Z) (pair (focus (first Z)) (zr d q Z)).
Definition setx {a b} (Z : two a b) (k : nat) : two a b := pair (refocus (first Z) k) (second Z).
Definition sety {a b} (Z : two a b) (k : nat) : two a b := pair (first Z) k.

(** A step of both: the two sorts' entries two-sided, every other sort's
    one-sided. *)
Definition step2 {a b} (d : side) (q : nat) (B : two a b) (M : tg) (K : two a b) (L : tg) : Type :=
  match d with
  | SL =>
      both (wit (S a) (ins a q (second B) (zleft (first B))) (ins a q (second M) (zleft (first B)))
                      (ins a q (second K) (zleft (first K))) (ins a q (second L) (zleft (first K))))
        (both (ext (focus (first B)) (first M) (focus (first K)) (first L))
              (wit b (zright (first B)) (zright (first B)) (zright (first K)) (zright (first K))))
  | SR =>
      both (wit a (zleft (first B)) (zleft (first B)) (zleft (first K)) (zleft (first K)))
        (both (ext (focus (first B)) (first M) (focus (first K)) (first L))
              (wit (S b) (ins b q (second B) (zright (first B))) (ins b q (second M) (zright (first B)))
                         (ins b q (second K) (zright (first K))) (ins b q (second L) (zright (first K)))))
  end.

(** The second sort's descent: its entry two-sided, the first's one-sided. *)
Definition jstep {a b} (d : side) (q : nat) (B : two a b) (Mq : nat) (K : two a b) (Lq : nat) : Type :=
  match d with
  | SL =>
      both (wit (S a) (ins a q (second B) (zleft (first B))) (ins a q Mq (zleft (first B)))
                      (ins a q (second K) (zleft (first K))) (ins a q Lq (zleft (first K))))
        (both (ext (focus (first B)) (focus (first B)) (focus (first K)) (focus (first K)))
              (wit b (zright (first B)) (zright (first B)) (zright (first K)) (zright (first K))))
  | SR =>
      both (wit a (zleft (first B)) (zleft (first B)) (zleft (first K)) (zleft (first K)))
        (both (ext (focus (first B)) (focus (first B)) (focus (first K)) (focus (first K)))
              (wit (S b) (ins b q (second B) (zright (first B))) (ins b q Mq (zright (first B)))
                         (ins b q (second K) (zright (first K))) (ins b q Lq (zright (first K)))))
  end.

(** The four views: each sort's descent, the other at its input side or
    its output side. *)
Definition viL {a b} (d : side) (q : nat) {B M K L} : step2 (a := a) (b := b) d q B M K L ->
    descent (szl d a) (szr d b) (zi d q B) (first M) (zi d q K) (first L) :=
  match d as d0 return step2 d0 q B M K L -> descent (szl d0 a) (szr d0 b) (zi d0 q B) (first M) (zi d0 q K) (first L) with
  | SL => fun X => pair (wq_in a q _ _ _ _ _ _ (first X)) (pair (first (second X)) (second (second X)))
  | SR => fun X => pair (first X) (pair (first (second X)) (wq_in b q _ _ _ _ _ _ (second (second X))))
  end.

Definition viR {a b} (d : side) (q : nat) {B M K L} : step2 (a := a) (b := b) d q B M K L ->
    descent (szl d a) (szr d b) (zi d q (sety B (second M))) (first M) (zi d q (sety K (second L))) (first L) :=
  match d as d0 return step2 d0 q B M K L ->
                       descent (szl d0 a) (szr d0 b) (zi d0 q (sety B (second M))) (first M) (zi d0 q (sety K (second L))) (first L) with
  | SL => fun X => pair (wq_out a q _ _ _ _ _ _ (first X)) (pair (first (second X)) (second (second X)))
  | SR => fun X => pair (first X) (pair (first (second X)) (wq_out b q _ _ _ _ _ _ (second (second X))))
  end.

Definition vjL {a b} (d : side) (q : nat) {B M K L} : step2 (a := a) (b := b) d q B M K L -> jstep d q B (second M) K (second L) :=
  match d as d0 return step2 d0 q B M K L -> jstep d0 q B (second M) K (second L) with
  | SL => fun X => pair (first X) (pair (ext_inp (first (second X))) (second (second X)))
  | SR => fun X => pair (first X) (pair (ext_inp (first (second X))) (second (second X)))
  end.

Definition vjR {a b} (d : side) (q : nat) {B M K L} : step2 (a := a) (b := b) d q B M K L ->
    jstep d q (setx B (first M)) (second M) (setx K (first L)) (second L) :=
  match d as d0 return step2 d0 q B M K L -> jstep d0 q (setx B (first M)) (second M) (setx K (first L)) (second L) with
  | SL => fun X => pair (first X) (pair (ext_out (first (second X))) (second (second X)))
  | SR => fun X => pair (first X) (pair (ext_out (first (second X))) (second (second X)))
  end.

(** Under a binder of sort [t] (numbered from the left over all the
    family's sorts). *)
Definition z2up {a b} (d : side) (q : nat) (t : nat) (K : two a b) : two a b :=
  match d with
  | SL =>
      match Nat.compare t (S a) with
      | Lt => pair (pair (kbump a q (a - t) (zleft (first K))) (second (first K))) (qbump a q (a - t) (second K))
      | Eq => pair (pair (zleft (first K)) (pair (S (focus (first K))) (zright (first K)))) (second K)
      | Gt => pair (pair (zleft (first K)) (pair (focus (first K))
                     (upd b (t - S (S a)) (S (get b (t - S (S a)) (zright (first K)))) (zright (first K))))) (second K)
      end
  | SR =>
      match Nat.compare t a with
      | Lt => pair (pair (upd a (a - S t) (S (get a (a - S t) (zleft (first K)))) (zleft (first K))) (second (first K))) (second K)
      | Eq => pair (pair (zleft (first K)) (pair (S (focus (first K))) (zright (first K)))) (second K)
      | Gt => pair (pair (zleft (first K)) (pair (focus (first K)) (kbump b q (t - S a) (zright (first K)))))
                   (qbump b q (t - S a) (second K))
      end
  end.

Definition l2up {a b : nat} (d : side) (q : nat) (t : nat) (L : tg) : tg :=
  match d with
  | SL =>
      match Nat.compare t (S a) with
      | Lt => pair (first L) (qbump a q (a - t) (second L))
      | Eq => pair (S (first L)) (second L)
      | Gt => L
      end
  | SR =>
      match Nat.compare t a with
      | Lt => L
      | Eq => pair (S (first L)) (second L)
      | Gt => pair (first L) (qbump b q (t - S a) (second L))
      end
  end.

Definition under2 {a b} (d : side) (q : nat) (t : nat) {B M K L} (X : step2 (a := a) (b := b) d q B M K L)
    : step2 d q B M (z2up d q t K) (l2up (a := a) (b := b) d q t L).
Proof.
  destruct d; cbn [step2 z2up l2up] in *.
  - destruct (Nat.compare t (S a)).
    + exact (pair (first X) (pair (ext_under (first (second X))) (second (second X)))).
    + exact (pair (wunder2 a q (a - t) _ _ _ _ _ _ (first X)) (second X)).
    + exact (pair (first X) (pair (first (second X)) (wunder b (t - S (S a)) _ _ _ _ (second (second X))))).
  - destruct (Nat.compare t a).
    + exact (pair (first X) (pair (ext_under (first (second X))) (second (second X)))).
    + exact (pair (wunder a (a - S t) _ _ _ _ (first X)) (second X)).
    + exact (pair (first X) (pair (first (second X)) (wunder2 b q (t - S a) _ _ _ _ _ _ (second (second X))))).
Defined.

Definition shere2 {a b} (d : side) (q : nat) {B M} : step2 (a := a) (b := b) d q B M B M :=
  match d as d0 return step2 d0 q B M B M with
  | SL => pair (whome (S a) _ _) (pair ext_here (whome b _ _))
  | SR => pair (whome a _ _) (pair ext_here (whome (S b) _ _))
  end.

(** ** The second sort's function, seen from the first

    The second sort's morphisms and Kleisli function on [T] (its payloads
    [P]), at two-hole zippers. *)
Definition ymorph {a b : nat} (d : side) (q : nat) (P : two a b -> Type) (B : two a b) (Mq : nat) : Type :=
  forall K L, jstep d q B Mq K L -> var (second K) -> P (sety K L).

Definition jkl {a b : nat} (d : side) (q : nat) (T : arity (radd (szl d a) (S (szr d b)))) (P : two a b -> Type) : Type :=
  forall B Mq (f : ymorph d q P B Mq) K L, jstep d q B Mq K L -> T @ zi d q K -> T @ zi d q (sety K L).

(** Moving the first sort's zipper one sort right, and one sort left. *)
Definition zmv {a b} (Z : two a (S b)) : two (S a) b :=
  pair (pair (pair (focus (first Z)) (zleft (first Z))) (pair (first (zright (first Z))) (second (zright (first Z))))) (second Z).
Definition zunmv {a b} (Z : two (S a) b) : two a (S b) :=
  pair (pair (second (zleft (first Z))) (pair (first (zleft (first Z))) (pair (focus (first Z)) (zright (first Z))))) (second Z).

(** The second sort's zipper, when it is next to the first: to its right
    ([zj0]), to its left ([zjL0]). *)
Definition zj0 {a b} (Z : two a b) : scopes (S a) b :=
  pair (pair (focus (first Z)) (zleft (first Z))) (pair (second Z) (zright (first Z))).
Definition zunj0 {a b} (K : scopes (S a) b) : two a b :=
  pair (pair (second (zleft K)) (pair (first (zleft K)) (zright K))) (focus K).
Definition zjL0 {a b} (Z : two a b) : scopes a (S b) :=
  pair (zleft (first Z)) (pair (second Z) (pair (focus (first Z)) (zright (first Z)))).
Definition zunjL0 {a b} (K : scopes a (S b)) : two a b :=
  pair (pair (zleft K) (pair (first (zright K)) (second (zright K)))) (focus K).

(** The second sort's descent, seen from it, when it is next. *)
Definition jto0 {a b} {B : two a b} {Mq} {K : two a b} {Lq} (y : jstep SR 0 B Mq K Lq) : descent (S a) b (zj0 B) Mq (zj0 K) Lq :=
  pair (pair (first (second y)) (first y)) (pair (first (second (second y))) (second (second (second y)))).
Definition jtoL0 {a b} {B : two a b} {Mq} {K : two a b} {Lq} (y : jstep SL 0 B Mq K Lq) : descent a (S b) (zjL0 B) Mq (zjL0 K) Lq :=
  pair (second (first y)) (pair (first (first y)) (pair (first (second y)) (second (second y)))).

(** The second sort's descent, the first's zipper moved one sort toward
    it. *)
Definition jmv {a b} (q : nat) {B : two a (S b)} {Mq} {K : two a (S b)} {Lq} (y : jstep SR (S q) B Mq K Lq)
    : jstep SR q (zmv B) Mq (zmv K) Lq :=
  pair (pair (first (second y)) (first y)) (pair (first (second (second y))) (second (second (second y)))).
Definition jmvL {a b} (q : nat) {B : two (S a) b} {Mq} {K : two (S a) b} {Lq} (y : jstep SL (S q) B Mq K Lq)
    : jstep SL q (zunmv B) Mq (zunmv K) Lq :=
  pair (second (first y)) (pair (first (first y)) (pair (first (second y)) (second (second y)))).

(** Where the second sort is: its zipper's sizes, its zipper, its
    descent (by the same moves). *)
Fixpoint yaR (q a b : nat) : nat := match q with 0 => S a | S q => match b with 0 => S a | S b => yaR q (S a) b end end.
Fixpoint ybR (q a b : nat) : nat := match q with 0 => b | S q => match b with 0 => 0 | S b => ybR q (S a) b end end.
Fixpoint yaL (q a b : nat) : nat := match q with 0 => a | S q => match a with 0 => 0 | S a => yaL q a (S b) end end.
Fixpoint ybL (q a b : nat) : nat := match q with 0 => S b | S q => match a with 0 => S b | S a => ybL q a (S b) end end.
Definition ya (d : side) : nat -> nat -> nat -> nat := match d with SL => yaL | SR => yaR end.
Definition yb (d : side) : nat -> nat -> nat -> nat := match d with SL => ybL | SR => ybR end.

Fixpoint yzR (q : nat) : forall a b, two a b -> scopes (yaR q a b) (ybR q a b).
Proof.
  destruct q as [|q]; intros a b Z; [exact (zj0 Z)|].
  destruct b as [|b]; [exact (zj0 Z)|exact (yzR q (S a) b (zmv Z))].
Defined.

Fixpoint yzL (q : nat) : forall a b, two a b -> scopes (yaL q a b) (ybL q a b).
Proof.
  destruct q as [|q]; intros a b Z; [exact (zjL0 Z)|].
  destruct a as [|a]; [exact (zjL0 Z)|exact (yzL q a (S b) (zunmv Z))].
Defined.

Definition yz {a b} (d : side) (q : nat) : two a b -> scopes (ya d q a b) (yb d q a b) :=
  match d as d0 return two a b -> scopes (ya d0 q a b) (yb d0 q a b) with SL => yzL q a b | SR => yzR q a b end.

Fixpoint ydescR (q : nat) : forall a b (B : two a b) Mq (K : two a b) Lq, jstep SR q B Mq K Lq ->
    descent (yaR q a b) (ybR q a b) (yzR q a b B) Mq (yzR q a b K) Lq.
Proof.
  destruct q as [|q]; intros a b B Mq K Lq y; [exact (jto0 y)|].
  destruct b as [|b]; [exact (jto0 y)|exact (ydescR q (S a) b _ _ _ _ (jmv q y))].
Defined.

Fixpoint ydescL (q : nat) : forall a b (B : two a b) Mq (K : two a b) Lq, jstep SL q B Mq K Lq ->
    descent (yaL q a b) (ybL q a b) (yzL q a b B) Mq (yzL q a b K) Lq.
Proof.
  destruct q as [|q]; intros a b B Mq K Lq y; [exact (jtoL0 y)|].
  destruct a as [|a]; [exact (jtoL0 y)|exact (ydescL q a (S b) _ _ _ _ (jmvL q y))].
Defined.

Definition ydesc {a b} (d : side) (q : nat) {B Mq K Lq} : jstep (a := a) (b := b) d q B Mq K Lq ->
    descent (ya d q a b) (yb d q a b) (yz d q B) Mq (yz d q K) Lq :=
  match d as d0 return jstep d0 q B Mq K Lq -> descent (ya d0 q a b) (yb d0 q a b) (yz d0 q B) Mq (yz d0 q K) Lq with
  | SL => ydescL q a b B Mq K Lq
  | SR => ydescR q a b B Mq K Lq
  end.

(** The class of the second sort's Kleisli function on [T]: found by
    search through [JKl]'s instances, one sort at a time. *)
Fixpoint jview_klR (q : nat) : forall (a b : nat), arity (radd a (S (S b))) -> Type.
Proof.
  destruct q as [|q]; intros a b T; [exact (SortKleisli (S a) b T)|].
  destruct b as [|b]; [exact (SortKleisli (S a) 0 T) | exact (jview_klR q (S a) b T)].
Defined.

Fixpoint jview_klL (q : nat) : forall (a b : nat), arity (radd (S a) (S b)) -> Type.
Proof.
  destruct q as [|q]; intros a b T; [exact (SortKleisli a (S b) T)|].
  destruct a as [|a]; [exact (SortKleisli 0 (S b) T) | exact (jview_klL q a (S b) T)].
Defined.

Definition jview_kl (d : side) : forall (q a b : nat), arity (radd (szl d a) (S (szr d b))) -> Type :=
  match d with SL => jview_klL | SR => jview_klR end.

Fixpoint jview_varR (q : nat) : forall (a b : nat), arity (radd a (S (S b))) -> Type.
Proof.
  destruct q as [|q]; intros a b T; [exact (forall K : scopes (S a) b, var (focus K) -> T @ K)|].
  destruct b as [|b]; [exact (forall K : scopes (S a) 0, var (focus K) -> T @ K) | exact (jview_varR q (S a) b T)].
Defined.

Fixpoint jview_varL (q : nat) : forall (a b : nat), arity (radd (S a) (S b)) -> Type.
Proof.
  destruct q as [|q]; intros a b T; [exact (forall K : scopes a (S b), var (focus K) -> T @ K)|].
  destruct a as [|a]; [exact (forall K : scopes 0 (S b), var (focus K) -> T @ K) | exact (jview_varL q a (S b) T)].
Defined.

Definition jview_var (d : side) : forall (q a b : nat), arity (radd (szl d a) (S (szr d b))) -> Type :=
  match d with SL => jview_varL | SR => jview_varR end.

Fixpoint tr_klR (q : nat) : forall (a b : nat) (T : arity (radd a (S (S b)))), jview_klR q a b T -> jkl (a := a) (b := b) SR q T (fun K => T @ zi SR q K).
Proof.
  destruct q as [|q]; intros a b T kj.
  - exact (fun B Mq f K L y t =>
      kj (zj0 B) Mq
         (fun K' L' x' v => f (zunj0 K') L' (pair (second (first x')) (pair (first (first x')) (pair (first (second x')) (second (second x'))))) v)
         (zj0 K) L (jto0 y) t).
  - destruct b as [|b]; cbn in kj.
    + exact (fun B Mq f K L y t =>
        kj (zj0 B) Mq
           (fun K' L' x' v => f (zunj0 K') L' (pair (second (first x')) (pair (first (first x')) (pair (first (second x')) (second (second x'))))) v)
           (zj0 K) L (jto0 y) t).
    + exact (fun B Mq f K L y t =>
        tr_klR q (S a) b T kj (zmv B) Mq
           (fun K' L' y' v => f (zunmv K') L' (pair (second (first y')) (pair (first (first y')) (pair (first (second y')) (second (second y'))))) v)
           (zmv K) L (jmv q y) t).
Defined.

Fixpoint tr_klL (q : nat) : forall (a b : nat) (T : arity (radd (S a) (S b))), jview_klL q a b T -> jkl (a := a) (b := b) SL q T (fun K => T @ zi SL q K).
Proof.
  destruct q as [|q]; intros a b T kj.
  - exact (fun B Mq f K L y t =>
      kj (zjL0 B) Mq
         (fun K' L' x' v => f (zunjL0 K') L' (pair (pair (first (second x')) (first x')) (pair (first (second (second x'))) (second (second (second x'))))) v)
         (zjL0 K) L (jtoL0 y) t).
  - destruct a as [|a]; cbn in kj.
    + exact (fun B Mq f K L y t =>
        kj (zjL0 B) Mq
           (fun K' L' x' v => f (zunjL0 K') L' (pair (pair (first (second x')) (first x')) (pair (first (second (second x'))) (second (second (second x'))))) v)
           (zjL0 K) L (jtoL0 y) t).
    + exact (fun B Mq f K L y t =>
        tr_klL q a (S b) T kj (zunmv B) Mq
           (fun K' L' y' v => f (zmv K') L' (pair (pair (first (second y')) (first y')) (pair (first (second (second y'))) (second (second (second y'))))) v)
           (zunmv K) L (jmvL q y) t).
Defined.

Definition tr_kl (d : side) : forall (q a b : nat) (T : arity (radd (szl d a) (S (szr d b)))), jview_kl d q a b T ->
    jkl (a := a) (b := b) d q T (fun K => T @ zi d q K) :=
  match d with SL => tr_klL | SR => tr_klR end.

Fixpoint tr_varR (q : nat) : forall (a b : nat) (T : arity (radd a (S (S b)))), jview_varR q a b T ->
    forall K : two a b, var (second K) -> T @ zi SR q K.
Proof.
  destruct q as [|q]; intros a b T tv.
  - exact (fun K v => tv (zj0 K) v).
  - destruct b as [|b]; cbn in tv; [exact (fun K v => tv (zj0 K) v)|].
    exact (fun K v => tr_varR q (S a) b T tv (zmv K) v).
Defined.

Fixpoint tr_varL (q : nat) : forall (a b : nat) (T : arity (radd (S a) (S b))), jview_varL q a b T ->
    forall K : two a b, var (second K) -> T @ zi SL q K.
Proof.
  destruct q as [|q]; intros a b T tv.
  - exact (fun K v => tv (zjL0 K) v).
  - destruct a as [|a]; cbn in tv; [exact (fun K v => tv (zjL0 K) v)|].
    exact (fun K v => tr_varL q a (S b) T tv (zunmv K) v).
Defined.

Definition tr_var (d : side) : forall (q a b : nat) (T : arity (radd (szl d a) (S (szr d b)))), jview_var d q a b T ->
    forall K : two a b, var (second K) -> T @ zi d q K :=
  match d with SL => tr_varL | SR => tr_varR end.

Class JKl (d : side) (q a b : nat) (T : arity (radd (szl d a) (S (szr d b)))) := jkl_of : jview_kl d q a b T.
#[export] Instance jkl_0 {a b} {T : arity (radd a (S (S b)))} {kp : SortKleisli (S a) b T} : JKl SR 0 a b T := kp.
#[export] Instance jkl_S0 {a q} {T : arity (radd a 2)} {kp : SortKleisli (S a) 0 T} : JKl SR (S q) a 0 T := kp.
#[export] Instance jkl_SS {a b q} {T : arity (radd a (S (S (S b))))} {k : JKl SR q (S a) b T} : JKl SR (S q) a (S b) T := k.
#[export] Instance jklL_0 {a b} {T : arity (radd (S a) (S b))} {kp : SortKleisli a (S b) T} : JKl SL 0 a b T := kp.
#[export] Instance jklL_S0 {b q} {T : arity (radd 1 (S b))} {kp : SortKleisli 0 (S b) T} : JKl SL (S q) 0 b T := kp.
#[export] Instance jklL_SS {a b q} {T : arity (radd (S (S a)) (S b))} {k : JKl SL q a (S b) T} : JKl SL (S q) (S a) b T := k.

(** ** The first sort's function, without the second sort

    Its carrier [C] does not have the second sort: its morphisms are at
    the zipper without it ([first B], the sorts [s] keeps), whatever the
    second sort's scope.  From the user's Kleisli function (whose mask
    skips the second sort) by conversion, at the user's sorts. *)
Definition ikl {a b : nat} (d : side) (q : nat) (s : mask) (C : arity (radd (lkept s a) (S (rkept s a b))))
    (T : arity (radd (szl d a) (S (szr d b)))) : Type :=
  forall (B : two a b) mx (g : morph_in s (first B) mx C) K L,
    descent (szl d a) (szr d b) (zi d q B) mx (zi d q K) L -> T @ zi d q K -> T @ zi d q (setx K L).

Class IKl {a b : nat} (d : side) (q : nat) (s : mask) (C : arity (radd (lkept s a) (S (rkept s a b))))
    (T : arity (radd (szl d a) (S (szr d b)))) :=
  ikl_of : ikl d q s C T.

(** ** The law of a pair: the first sort past the second's own family *)
Section Law.

Context {a b : nat} (d : side) (q : nat) {s : mask} {C : arity (radd (lkept s a) (S (rkept s a b)))}
  {T : arity (radd (szl d a) (S (szr d b)))}.
Context (kx : ikl d q s C T) (ky : jkl d q T (fun K => T @ zi d q K)) (yv : forall K : two a b, var (second K) -> T @ zi d q K).

Record commute_own : Prop := {
  c_var : forall B mx (g : morph_in s (first B) mx C) K L (x : descent (szl d a) (szr d b) (zi d q B) mx (zi d q K) L) v,
    kx B mx g K L x (yv K v) = yv (setx K L) v;
  c_move : forall B M (g : morph_in s (first B) (first M) C) (f : ymorph d q (fun K => T @ zi d q K) B (second M))
      (f' : ymorph d q (fun K => T @ zi d q K) (setx B (first M)) (second M)),
    (forall K L (X : step2 d q B M K L) v,
       kx (sety B (second M)) (first M) g _ _ (viR d q X) (f _ _ (vjL d q X) v) = f' _ _ (vjR d q X) v) ->
    forall K L (X : step2 d q B M K L) t,
      kx (sety B (second M)) (first M) g _ _ (viR d q X) (ky B (second M) f _ _ (vjL d q X) t)
      = ky _ _ f' _ _ (vjR d q X) (kx B (first M) g _ _ (viL d q X) t) }.

End Law.

(** The class: the first sort (the focus of [kx]) past the second,
    inserted at [q] on side [d] of it, whose Kleisli function on [T] is
    found by search and whose variables are [tv]. *)
Class Commute {a b : nat} (d : side) (q : nat) {s C} (T : arity (radd (szl d a) (S (szr d b))))
    {kx : IKl d q s C T} {kj : JKl d q a b T} (tv : jview_var d q a b T) : Prop :=
  commute_ok : commute_own d q kx (tr_kl d q a b T kj) (tr_var d q a b T tv).

(** The law's proof: [g] keeps the variables by computation; the move by
    recursion on the term.  At a variable the hypothesis; under a binder
    of sort [t] the witness goes under it; at a family inside, the two
    sides' restricted witnesses are the same by computation. *)
Ltac commute_ih IH X :=
  first [ exact (IH _ _ (under2 _ _ 0 X) _) | exact (IH _ _ (under2 _ _ 1 X) _) | exact (IH _ _ (under2 _ _ 2 X) _)
        | exact (IH _ _ (under2 _ _ 3 X) _) | exact (IH _ _ (under2 _ _ 4 X) _) | exact (IH _ _ X _) ].

Ltac path_eq X :=
  clear - X; cbv [viL viR vjL vjR restrict restrict_lr srestrict_lr zi zl zr sety setx wq_in wq_out zsub zrestr szl szr];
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

Definition jfree {a b} (d : side) (q : nat) {B : two a b} {M} {K : two a b} {L}
    : descent (szl d a) (szr d b) (zi d q B) M (zi d q K) L -> descent a b (first B) M (first K) L :=
  match d as d0 return descent (szl d0 a) (szr d0 b) (zi d0 q B) M (zi d0 q K) L -> descent a b (first B) M (first K) L with
  | SL => fun x => pair (wdel a q _ _ _ _ (first x)) (pair (first (second x)) (second (second x)))
  | SR => fun x => pair (first x) (pair (first (second x)) (wdel b q _ _ _ _ (second (second x))))
  end.

Section IklLaws.

Context {a b : nat} (d : side) (q : nat) {s : mask} {C : arity (radd (lkept s a) (S (rkept s a b)))}
  {T : arity (radd (szl d a) (S (szr d b)))}.
Context (kx : ikl d q s C T) {kc : SortKleisli (lkept s a) (rkept s a b) C} {sc : SortSyntax (lkept s a) (rkept s a b) C}.

(** The family laws of the first sort's function ([fam_laws]), at the
    two-hole zippers. *)
Record ikl_laws : Prop := {
  il_ext : forall B M (f g : morph_in s (first B) M C), (forall K L x v, f K L x v = g K L x v) ->
    forall K L (x : descent (szl d a) (szr d b) (zi d q B) M (zi d q K) L) t, kx B M f K L x t = kx B M g K L x t;
  il_rebase : forall B M (f : morph_in s (first B) M C) K1 L1 (x1 : descent (szl d a) (szr d b) (zi d q B) M (zi d q K1) L1)
      K L (x : descent (szl d a) (szr d b) (zi d q K1) L1 (zi d q K) L) t,
    kx K1 L1 (rebase_m _ _ (restrict s (jfree d q x1)) f) K L x t = kx B M f K L (fapp x1 x) t;
  il_unit : forall B K (x : descent (szl d a) (szr d b) (zi d q B) (focus (first B)) (zi d q K) (focus (first K))) t,
    kx B (focus (first B)) (unit_m _ _ C svar (B := zsub s (first B))) K (focus (first K)) x t = t;
  il_assoc : forall B M Mi (g : morph_in s (refocus (first B) Mi) M C) (f : morph_in s (first B) Mi C)
      K L (x : descent (szl d a) (szr d b) (zi d q B) M (zi d q K) L) t,
    kx B M (comp_m _ _ C skleisli (B := zsub s (first B)) (M := M) Mi g f) K L x t
    = kx (setx B Mi) M g (setx K (fmid Mi x)) L (fright Mi x) (kx B Mi f K (fmid Mi x) (fleft Mi x) t) }.

End IklLaws.

Class IKlLaws {a b : nat} (d : side) (q : nat) {s : mask} {C : arity (radd (lkept s a) (S (rkept s a b)))}
    {T : arity (radd (szl d a) (S (szr d b)))}
    (kx : IKl d q s C T) {kc : SortKleisli (lkept s a) (rkept s a b) C} {sc : SortSyntax (lkept s a) (rkept s a b) C} : Prop :=
  ikl_ok : ikl_laws d q kx.

(** ** Found from the user's instances

    The first sort's function without the second sort, and its laws, are
    the user's [FamKleisli] and [FamSyntax] at the user's sorts, by
    conversion: the mask without the second sort's entry ([mdrop]). *)
Fixpoint mdrop (p : nat) (s : mask) : mask :=
  match s with nil => nil | cons c s' => match p with 0 => s' | S p => cons c (mdrop p s') end end.

(** The second sort's place among all the family's sorts. *)
Definition ypos (d : side) (q a b : nat) : nat :=
  match d with SL => a - Nat.min q a | SR => a + S (Nat.min q b) end.

Ltac ikl_fam_term d q a b :=
  let a' := eval cbv in (szl d a) in let b' := eval cbv in (szr d b) in
  constr:(_ : FamKleisli a' b' _ _ _).

Ltac ikl_from_fam :=
  lazymatch goal with |- @IKl ?a ?b ?d ?q ?s ?C ?T =>
    let a' := eval cbv in (szl d a) in let b' := eval cbv in (szr d b) in
    let k := constr:(_ : FamKleisli a' b' _ _ T) in
    lazymatch type of k with FamKleisli _ _ ?sf ?Cf _ =>
      let p := eval cbv in (ypos d q a b) in
      unify s (mdrop p sf); unify C Cf;
      exact (fun B mx g K L x t => @fkleisli a' b' sf Cf T k (zi d q B) mx g (zi d q K) L x t)
    end
  end.

Ltac ikl_laws_from_fam :=
  lazymatch goal with |- @IKlLaws ?a ?b ?d ?q ?s ?C ?T ?kx ?kc ?sc =>
    let a' := eval cbv in (szl d a) in let b' := eval cbv in (szr d b) in
    let k := constr:(_ : FamKleisli a' b' _ _ T) in
    lazymatch type of k with FamKleisli _ _ ?sf ?Cf _ =>
    (* the function, as [ikl_from_fam] gives it, if not yet found *)
    let p := eval cbv in (ypos d q a b) in
    unify s (mdrop p sf); unify C Cf;
    unify kx (fun B mx g K L x t => @fkleisli a' b' sf Cf T k (zi d q B) mx g (zi d q K) L x t);
    let fx := constr:(_ : FamSyntax a' b' sf Cf T) in
    (* (terms, not [intros]: the goal's hypotheses may have these names) *)
    abstract (unfold IKlLaws; constructor;
    [ exact (fun B M f g E K L x t => fk_ext fx (B := zi d q B) (M := M) f g E x t)
    | exact (fun B M f K1 L1 x1 K L x t => fk_rebase fx (B := zi d q B) (M := M) f x1 x t)
    | exact (fun B K x t => fk_unit fx (B := zi d q B) x t)
    | exact (fun B M Mi g f K L x t => fk_assoc fx (B := zi d q B) (M := M) Mi g f x t) ])
    end
  end.

#[export] Hint Extern 1 (IKl _ _ _ _ _) => ikl_from_fam : typeclass_instances.
#[export] Hint Extern 1 (IKlLaws _ _ _) => ikl_laws_from_fam : typeclass_instances.

(** ** The law of a pair on a family that is neither sort's own

    The second sort's function on [T] is a family's ([kt], its carrier
    [Cy] over the sorts [sy] keeps), at its place.  The hypothesis is the
    pair's law on that carrier, at the views restricted to it: [FHyp],
    written at the user's sorts (by search), where the restrictions
    compute; the first sort leaves the carrier alone when the carrier
    does not have it. *)

(** The class of the second sort's family function, at its place. *)
Fixpoint jviewF_R (q : nat) : forall (a b : nat) (sy : mask), arity (radd (lkept sy (yaR q a b)) (S (rkept sy (yaR q a b) (ybR q a b)))) ->
    arity (radd a (S (S b))) -> Type.
Proof.
  destruct q as [|q]; intros a b sy Cy T; [exact (FamKleisli (S a) b sy Cy T)|].
  destruct b as [|b]; [exact (FamKleisli (S a) 0 sy Cy T) | exact (jviewF_R q (S a) b sy Cy T)].
Defined.

Fixpoint jviewF_L (q : nat) : forall (a b : nat) (sy : mask), arity (radd (lkept sy (yaL q a b)) (S (rkept sy (yaL q a b) (ybL q a b)))) ->
    arity (radd (S a) (S b)) -> Type.
Proof.
  destruct q as [|q]; intros a b sy Cy T; [exact (FamKleisli a (S b) sy Cy T)|].
  destruct a as [|a]; [exact (FamKleisli 0 (S b) sy Cy T) | exact (jviewF_L q a (S b) sy Cy T)].
Defined.

Definition jviewF (d : side) : forall (q a b : nat) (sy : mask),
    arity (radd (lkept sy (ya d q a b)) (S (rkept sy (ya d q a b) (yb d q a b)))) -> arity (radd (szl d a) (S (szr d b))) -> Type :=
  match d with SL => jviewF_L | SR => jviewF_R end.

(** The second sort's function, seen from the first. *)
Fixpoint kyF_R (q : nat) : forall (a b : nat) (sy : mask) (Cy : arity (radd (lkept sy (yaR q a b)) (S (rkept sy (yaR q a b) (ybR q a b)))))
    (T : arity (radd a (S (S b)))), jviewF_R q a b sy Cy T ->
    forall (B : two a b) Mq (f : morph_in sy (yzR q a b B) Mq Cy) (K : two a b) L, jstep SR q B Mq K L -> T @ zi SR q K -> T @ zi SR q (sety K L).
Proof.
  destruct q as [|q]; intros a b sy Cy T kt.
  - exact (fun B Mq f K L y t => fkleisli (kt := kt) (zj0 B) Mq f (jto0 y) t).
  - destruct b as [|b]; cbn in kt.
    + exact (fun B Mq f K L y t => fkleisli (kt := kt) (zj0 B) Mq f (jto0 y) t).
    + exact (fun B Mq f K L y t => kyF_R q (S a) b sy Cy T kt (zmv B) Mq f (zmv K) L (jmv q y) t).
Defined.

Fixpoint kyF_L (q : nat) : forall (a b : nat) (sy : mask) (Cy : arity (radd (lkept sy (yaL q a b)) (S (rkept sy (yaL q a b) (ybL q a b)))))
    (T : arity (radd (S a) (S b))), jviewF_L q a b sy Cy T ->
    forall (B : two a b) Mq (f : morph_in sy (yzL q a b B) Mq Cy) (K : two a b) L, jstep SL q B Mq K L -> T @ zi SL q K -> T @ zi SL q (sety K L).
Proof.
  destruct q as [|q]; intros a b sy Cy T kt.
  - exact (fun B Mq f K L y t => fkleisli (kt := kt) (zjL0 B) Mq f (jtoL0 y) t).
  - destruct a as [|a]; cbn in kt.
    + exact (fun B Mq f K L y t => fkleisli (kt := kt) (zjL0 B) Mq f (jtoL0 y) t).
    + exact (fun B Mq f K L y t => kyF_L q a (S b) sy Cy T kt (zunmv B) Mq f (zunmv K) L (jmvL q y) t).
Defined.

Definition kyF (d : side) : forall (q a b : nat) (sy : mask) (Cy : arity (radd (lkept sy (ya d q a b)) (S (rkept sy (ya d q a b) (yb d q a b)))))
    (T : arity (radd (szl d a) (S (szr d b)))), jviewF d q a b sy Cy T ->
    forall (B : two a b) Mq (f : morph_in sy (yz d q B) Mq Cy) (K : two a b) L, jstep d q B Mq K L -> T @ zi d q K -> T @ zi d q (sety K L) :=
  match d with SL => kyF_L | SR => kyF_R end.

Section LawF.

Context {a b : nat} (d : side) (q : nat) {s : mask} {C : arity (radd (lkept s a) (S (rkept s a b)))}
  {T : arity (radd (szl d a) (S (szr d b)))}.
Context (kx : ikl d q s C T) {sy : mask} {Cy : arity (radd (lkept sy (ya d q a b)) (S (rkept sy (ya d q a b) (yb d q a b))))}
  (kt : jviewF d q a b sy Cy T).

Definition fhyp_ty : Type :=
  forall (B : two a b) (M : tg), morph_in s (first B) (first M) C -> morph_in sy (yz d q B) (second M) Cy ->
    morph_in sy (yz d q (setx B (first M))) (second M) Cy -> Prop.

Definition commute_fam (H : fhyp_ty) : Prop :=
  forall B M g f f', H B M g f f' ->
    forall K L (X : step2 d q B M K L) t,
      kx (sety B (second M)) (first M) g _ _ (viR d q X) (kyF d q a b sy Cy T kt B (second M) f _ _ (vjL d q X) t)
      = kyF d q a b sy Cy T kt (setx B (first M)) (second M) f' (setx K (first L)) (second L) (vjR d q X)
          (kx B (first M) g _ _ (viL d q X) t).

End LawF.

Class FHyp {a b : nat} {d : side} {q : nat} {s C T} (kx : IKl (a := a) (b := b) d q s C T) {sy Cy} (kt : jviewF d q a b sy Cy T) :=
  fhyp : @fhyp_ty a b d q s C sy Cy.

Class CommuteF {a b : nat} {d : side} {q : nat} {s C T} {kx : IKl (a := a) (b := b) d q s C T} {sy Cy}
    (kt : jviewF d q a b sy Cy T) {fh : FHyp kx kt} : Prop :=
  commuteF_ok : commute_fam d q kx kt fh.

(** The hypothesis, at the user's sorts: the first sort's function on
    the carrier, if it has one (else the carrier is left alone), and the
    carrier's own Kleisli function, along the views restricted to the
    carrier. *)
Ltac fhyp_build :=
  lazymatch goal with |- @FHyp ?a ?b ?d ?q ?s ?C ?T ?kx ?sy ?Cy ?kt =>
    let xa := eval cbv in (szl d a) in let xb := eval cbv in (szr d b) in
    let ya' := eval cbv in (ya d q a b) in let yb' := eval cbv in (yb d q a b) in
    let ca := eval compute in (lkept sy ya') in let cb := eval compute in (rkept sy ya' yb') in
    first
      [ let la := eval compute in (lkept sy xa) in let lb := eval compute in (rkept sy xa xb) in
        let kc := constr:(_ : FamKleisli la lb _ _ Cy) in
        let kp := constr:(_ : SortKleisli ca cb Cy) in
        exact (fun B M g f f' => forall K L (X : step2 d q B M K L) A,
                 fkleisli (kt := kc) (zsub sy (zi d q (sety B (second M)))) (first M) g (restrict sy (viR d q X))
                   (skleisli (kp := kp) (zsub sy (yz d q B)) (second M) f (restrict sy (ydesc d q (vjL d q X))) A)
                 = skleisli (kp := kp) (zsub sy (yz d q (setx B (first M)))) (second M) f' (restrict sy (ydesc d q (vjR d q X)))
                     (fkleisli (kt := kc) (zsub sy (zi d q B)) (first M) g (restrict sy (viL d q X)) A))
      | let kp := constr:(_ : SortKleisli ca cb Cy) in
        exact (fun B M g f f' => forall K L (X : step2 d q B M K L) A,
                 skleisli (kp := kp) (zsub sy (yz d q B)) (second M) f (restrict sy (ydesc d q (vjL d q X))) A
                 = skleisli (kp := kp) (zsub sy (yz d q (setx B (first M)))) (second M) f' (restrict sy (ydesc d q (vjR d q X))) A) ]
  end.

#[export] Hint Extern 1 (FHyp _ _) => fhyp_build : typeclass_instances.

(** The law's proof: by recursion on the term; at the carrier inside, the
    hypothesis; under a binder, the witness goes under it. *)
Ltac commuteF_proof :=
  let IH := fresh "IH" in let X := fresh "X" in let t := fresh "t" in let Hf := fresh "Hf" in
  unfold CommuteF, commute_fam; intros ? ? ? ? ? Hf; fix IH 4; intros ? ? X t; destruct t; cbn;
  first [ reflexivity | f_equal; first [ reflexivity | exact (Hf _ _ X _) | commute_ih IH X | path_eq X | f_equal; path_eq X ] ].
