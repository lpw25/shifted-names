(** * Prototype: a substitution is focused on its sort

    Substituting sort [i] of a family over [a + 1 + b] sorts, the scopes
    are a zipper ([scopes a b]): the sorts to the left of [i] (nearest
    first), [i]'s scope (the focus), and the sorts to the right.  The
    family is at the zipper plugged back ([plug]).  The witness
    ([descent]) is a path of steps, in the order the binders were gone
    under; a step is a zipper of [ext]s: the focus's input and output
    scopes, and for each other sort its scope and the one on the other
    side of a substitution of it.  A Kleisli function goes from the input zipper to
    the same zipper with the focus's output scope ([out]): the other sorts
    are the same on both sides, so nothing containing only them is
    visited.  Nothing is cut out of a vector or put back, so there are no
    casts.

    For the user ([What the user writes] below): [F @ K], the family at a
    zipper; [under t x], going under a binder of sort [t] (counted from the
    left); [x‹+ -›], the witness for a family inside another, saying which
    of the sorts (in order) it has, whichever sort is focused.  The sorts are concrete there, so all of them compute away.
    The laws of a Kleisli function are proved by induction on the term.
    Build with
      rocq compile -R theories ShiftedNames -Q proto/sorts Proto proto/sorts/Focus.v *)

From Stdlib Require Import Arith Lia StrictProp.
From ShiftedNames.Core Require Import Strict Label Var Scoped Indexed.
From ShiftedNames.Core Require Syntax.
Import Syntax (ext, ext_here, ext_under, ext_app, ext_mid, ext_left, ext_right, ext_var, ext_var_same).

Set Primitive Projections.
Record both (A B : Type) : Type := pair { first : A; second : B }.
Unset Primitive Projections.
Arguments pair {A B} first second.
Arguments first {A B} _.
Arguments second {A B} _.

(** ** Vectors and zippers of scopes *)

Fixpoint vec (n : nat) : Type := match n with 0 => unit | S n => both nat (vec n) end.

Fixpoint get (n p : nat) : vec n -> nat :=
  match n as n0 return vec n0 -> nat with
  | 0 => fun _ => 0
  | S n => fun x => match p with 0 => first x | S p => get n p (second x) end
  end.

Fixpoint upd (n p k : nat) : vec n -> vec n :=
  match n as n0 return vec n0 -> vec n0 with
  | 0 => fun x => x
  | S n => fun x => match p with 0 => pair k (second x) | S p => pair (first x) (upd n p k (second x)) end
  end.

(** [a + b], counted so that moving one sort across is no change. *)
Fixpoint radd (a b : nat) : nat := match a with 0 => b | S a => radd a (S b) end.

(** The left part (nearest first) put back onto the right. *)
Fixpoint rev_app (a b : nat) : vec a -> vec b -> vec (radd a b) :=
  match a as a0 return vec a0 -> vec b -> vec (radd a0 b) with
  | 0 => fun _ r => r
  | S a => fun l r => rev_app a (S b) (second l) (pair (first l) r)
  end.

(** A zipper: the left part (nearest first), the focus, the right part. *)
Definition scopes (a b : nat) : Type := both (vec a) (both nat (vec b)).

Definition focus {a b} (z : scopes a b) : nat := first (second z).
Definition zleft {a b} (z : scopes a b) : vec a := first z.
Definition zright {a b} (z : scopes a b) : vec b := second (second z).

Definition plug {a b} (z : scopes a b) : vec (radd a (S b)) := rev_app a (S b) (zleft z) (second z).

(** The zipper [z] with focus [k]. *)
Definition refocus {a b} (z : scopes a b) (k : nat) : scopes a b := pair (zleft z) (pair k (zright z)).

(** Moving the focus one sort to the right: the same vector, by
    computation, whatever the number of sorts. *)
Definition zright1 {a b} (z : scopes a (S b)) : scopes (S a) b :=
  pair (pair (focus z) (zleft z)) (zright z).

Lemma plug_right1 {a b} (z : scopes a (S b)) : plug (zright1 z) = plug z.
Proof. reflexivity. Qed.

(** ** Families *)

Fixpoint arity (n : nat) : Type := match n with 0 => Type | S n => nat -> arity n end.

Fixpoint uncurry (n : nat) : arity n -> vec n -> Type :=
  match n as n0 return arity n0 -> vec n0 -> Type with
  | 0 => fun F _ => F
  | S n => fun F x => uncurry n (F (first x)) (second x)
  end.

(** The user's family at a zipper. *)
Definition fam {a b} (K : scopes a b) (F : arity (radd a (S b))) : Type := uncurry _ F (plug K).
Notation "F @ K" := (fam K F) (at level 11, K at level 10, no associativity).

(** Some of [n] sorts, in order. *)
Inductive thin : nat -> nat -> Type :=
| tid {n} : thin n n
| tkeep {m n} : thin m n -> thin (S m) (S n)
| tskip {m n} : thin m n -> thin m (S n).

(** Keeping one more: still [tid] if [th] is, so a thinning keeping
    everything is [tid] by computation. *)
Definition tkeep' {m n} (th : thin m n) : thin (S m) (S n) :=
  match th in thin m0 n0 return thin (S m0) (S n0) with
  | tid => tid
  | th => tkeep th
  end.

Fixpoint restr {m n} (th : thin m n) : vec n -> vec m :=
  match th in thin m0 n0 return vec n0 -> vec m0 with
  | tid => fun x => x
  | tkeep th => fun x => pair (first x) (restr th (second x))
  | tskip th => fun x => restr th (second x)
  end.

(** A zipper over some of the sorts around the focus. *)
Definition zrestr {a b aT bT} (tl : thin a aT) (tr : thin b bT) (z : scopes aT bT) : scopes a b :=
  pair (restr tl (zleft z)) (pair (focus z) (restr tr (zright z))).

(** ** Thinnings for the user: which sorts, all at once

    A mask: of the sorts in order, which to keep ([x‹+ -›] below: keep the
    first, skip the second; types inside terms).  Whatever sort is focused, the left part (nearest
    first) and the right part are read off it ([tl_of], [tr_of]); the
    focus is always kept. *)

From Stdlib Require Import List.

Declare Custom Entry sorts.
Notation "›" := nil (in custom sorts at level 0).
Notation "+ m" := (cons true m) (in custom sorts at level 2, m custom sorts at level 2, format "+ m").
Notation "- m" := (cons false m) (in custom sorts at level 2, m custom sorts at level 2, format "- m").

Definition mask : Type := list bool.

Fixpoint nthb (p : nat) (s : mask) : bool :=
  match s with nil => false | cons c s => match p with 0 => c | S p => nthb p s end end.

(** How many of the [a] sorts left of the focus are kept, and which. *)
Fixpoint lkept (s : mask) (a : nat) : nat :=
  match a with 0 => 0 | S a => if nthb a s then S (lkept s a) else lkept s a end.

Fixpoint tl_of (s : mask) (a : nat) : thin (lkept s a) a :=
  match a as a0 return thin (lkept s a0) a0 with
  | 0 => tid
  | S a =>
      match nthb a s as c return thin (if c then S (lkept s a) else lkept s a) (S a) with
      | true => tkeep' (tl_of s a)
      | false => tskip (tl_of s a)
      end
  end.


(** The same for the [b] sorts right of the focus at [a]. *)
Fixpoint rkept (s : mask) (a b : nat) : nat :=
  match b with 0 => 0 | S b => if nthb (S a) s then S (rkept s (S a) b) else rkept s (S a) b end.


Fixpoint tr_of (s : mask) (a b : nat) : thin (rkept s a b) b :=
  match b as b0 return thin (rkept s a b0) b0 with
  | 0 => tid
  | S b =>
      match nthb (S a) s as c return thin (if c then S (rkept s (S a) b) else rkept s (S a) b) (S b) with
      | true => tkeep' (tr_of s (S a) b)
      | false => tskip (tr_of s (S a) b)
      end
  end.

(** A zipper over the sorts [s] keeps. *)
Definition zsub {a b} (s : mask) (z : scopes a b) : scopes (lkept s a) (rkept s a b) := zrestr (tl_of s a) (tr_of s a b) z.
(** Unfolded by [cbn], as is [restrict] below: a family's laws then meet
    its carrier's (stated over [zrestr], [restrict_lr]) as they are. *)
Arguments zsub {a b} s z /.

(** ** Witnesses *)

Fixpoint ext_flip {N M K L} (e : ext N M K L) : ext M N L K :=
  match e with Syntax.ext_here => ext_here | Syntax.ext_under e => ext_under (ext_flip e) end.

Lemma ext_flip_flip {N M K L} (e : ext N M K L) : ext_flip (ext_flip e) = e.
Proof. induction e; cbn; congruence. Qed.

(** An [ext] for each of [n] sorts. *)
Fixpoint wit (n : nat) : vec n -> vec n -> vec n -> vec n -> Type :=
  match n with
  | 0 => fun _ _ _ _ => unit
  | S n => fun B M K L => both (ext (first B) (first M) (first K) (first L)) (wit n (second B) (second M) (second K) (second L))
  end.

Fixpoint whome (n : nat) : forall B M, wit n B M B M :=
  match n with 0 => fun _ _ => tt | S n => fun B M => pair ext_here (whome n (second B) (second M)) end.

Fixpoint wunder (n p : nat) : forall B M K L, wit n B M K L ->
    wit n B M (upd n p (S (get n p K)) K) (upd n p (S (get n p L)) L) :=
  match n with
  | 0 => fun _ _ _ _ w => w
  | S n => fun B M K L w =>
      match p with
      | 0 => pair (ext_under (first w)) (second w)
      | S p => pair (first w) (wunder n p _ _ _ _ (second w))
      end
  end.

Fixpoint wapp (n : nat) : forall B M K L K' L', wit n B M K L -> wit n K L K' L' -> wit n B M K' L' :=
  match n with
  | 0 => fun _ _ _ _ _ _ _ _ => tt
  | S n => fun B M K L K' L' w1 w2 => pair (ext_app (first w1) (first w2)) (wapp n _ _ _ _ _ _ (second w1) (second w2))
  end.

Fixpoint wrestr {m n} (th : thin m n) : forall B M K L, wit n B M K L ->
    wit m (restr th B) (restr th M) (restr th K) (restr th L) :=
  match th as th0 in thin m0 n0 return forall B M K L, wit n0 B M K L -> wit m0 (restr th0 B) (restr th0 M) (restr th0 K) (restr th0 L) with
  | tid => fun _ _ _ _ w => w
  | tkeep th => fun B M K L w => pair (first w) (wrestr th _ _ _ _ (second w))
  | tskip th => fun B M K L w => wrestr th _ _ _ _ (second w)
  end.

(** One step of a descent, from [K] (the scopes, all sorts) and [L] (the
    focus's output scope): the focus's [ext], and for each other sort the
    [ext] of its scope (its other side is the same: it is not
    substituted). *)
Definition step (a b : nat) (B : scopes a b) (M : nat) (K : scopes a b) (L : nat) : Type :=
  both (wit a (zleft B) (zleft B) (zleft K) (zleft K))
       (both (ext (focus B) M (focus K) L) (wit b (zright B) (zright B) (zright K) (zright K))).

Definition smain {a b B M K L} (x : step a b B M K L) : ext (focus B) M (focus K) L := first (second x).

Definition swith_main {a b B M K L} Bi Mi Ki Li (x : step a b B M K L) (e : ext Bi Mi Ki Li)
    : step a b (refocus B Bi) Mi (refocus K Ki) Li :=
  pair (first x) (pair e (second (second x))).

Definition shere {a b} {B : scopes a b} {M} : step a b B M B M := pair (whome a _ _) (pair ext_here (whome b _ _)).

(** Sort [t]'s scope one up (counted from the left); the focus's output
    scope, one up if [t] is the focus. *)
Definition zup {a b} (t : nat) (z : scopes a b) : scopes a b :=
  match Nat.compare t a with
  | Lt => pair (upd a (a - S t) (S (get a (a - S t) (zleft z))) (zleft z)) (second z)
  | Eq => pair (zleft z) (pair (S (focus z)) (zright z))
  | Gt => pair (zleft z) (pair (focus z) (upd b (t - S a) (S (get b (t - S a) (zright z))) (zright z)))
  end.

Definition lup (a t l : nat) : nat := match Nat.compare t a with Eq => S l | _ => l end.

(** A step under a binder of sort [t]. *)
Definition sunder {a b} (t : nat) {B M K L} (x : step a b B M K L) : step a b B M (zup t K) (lup a t L) :=
  match Nat.compare t a as c return
    step a b B M
      (match c with
       | Lt => pair (upd a (a - S t) (S (get a (a - S t) (zleft K))) (zleft K)) (second K)
       | Eq => pair (zleft K) (pair (S (focus K)) (zright K))
       | Gt => pair (zleft K) (pair (focus K) (upd b (t - S a) (S (get b (t - S a) (zright K))) (zright K)))
       end)
      (match c with Eq => S L | _ => L end)
  with
  | Lt => pair (wunder a (a - S t) _ _ _ _ (first x)) (second x)
  | Eq => pair (first x) (pair (ext_under (smain x)) (second (second x)))
  | Gt => pair (first x) (pair (smain x) (wunder b (t - S a) _ _ _ _ (second (second x))))
  end.

Definition srestrict_lr {a b aT bT} (tl : thin a aT) (tr : thin b bT) {B M K L} (x : step aT bT B M K L)
    : step a b (zrestr tl tr B) M (zrestr tl tr K) L :=
  pair (wrestr tl _ _ _ _ (first x)) (pair (smain x) (wrestr tr _ _ _ _ (second (second x)))).

(** Through a middle base [Mi] of the focus (assoc). *)
Definition smid {a b B M K L} Mi (x : step a b B M K L) : nat := ext_mid Mi (smain x).

Definition sleft {a b B M K L} Mi (x : step a b B M K L) : step a b B Mi K (smid Mi x) :=
  swith_main (focus B) Mi (focus K) _ x (ext_left Mi (smain x)).

Definition sright {a b B M K L} Mi (x : step a b B M K L) : step a b (refocus B Mi) M (refocus K (smid Mi x)) L :=
  swith_main _ _ _ _ x (ext_right Mi (smain x)).

(** A path of steps, in order. *)
Inductive path {Z W : Type} (St : Z -> W -> Z -> W -> Type) (B : Z) (M : W) : Z -> W -> Type :=
| pnil : path St B M B M
| psnoc {K L K' L'} : path St B M K L -> St K L K' L' -> path St B M K' L'.

Arguments pnil {Z W St B M}.
Arguments psnoc {Z W St B M K L K' L'} x s.

(** One path after another. *)
Fixpoint papp {Z W St} {B : Z} {M : W} {K L K' L'} (x1 : path St B M K L) (x2 : path St K L K' L') : path St B M K' L' :=
  match x2 in path _ _ _ K0 L0 return path St B M K0 L0 with
  | pnil => x1
  | psnoc x2 s => psnoc (papp x1 x2) s
  end.

(** Step by step, the scopes mapped. *)
Fixpoint pmap {Z W Z' W' St St'} (gK : Z -> W -> Z') (gL : Z -> W -> W')
    (h : forall K L K' L', St K L K' L' -> St' (gK K L) (gL K L) (gK K' L') (gL K' L')) {B M K L}
    (x : path St B M K L) : path St' (gK B M) (gL B M) (gK K L) (gL K L) :=
  match x in path _ _ _ K0 L0 return path St' (gK B M) (gL B M) (gK K0 L0) (gL K0 L0) with
  | pnil => pnil
  | psnoc x s => psnoc (pmap gK gL h x) (h _ _ _ _ s)
  end.

Lemma pmap_papp {Z W Z' W' : Type} {St : Z -> W -> Z -> W -> Type} {St' : Z' -> W' -> Z' -> W' -> Type} gK gL h
    {B M K L K' L'} (x1 : path St B M K L) (x2 : path St K L K' L') :
  pmap (St' := St') gK gL h (papp x1 x2) = papp (pmap gK gL h x1) (pmap gK gL h x2).
Proof. induction x2; cbn; [reflexivity|rewrite IHx2; reflexivity]. Qed.

(** A descent: the steps gone under, in order. *)
Notation descent a b := (path (step a b)).

(** The focused sort's [ext] over the whole descent. *)
Fixpoint main {a b B M K L} (x : descent a b B M K L) : ext (focus B) M (focus K) L :=
  match x in path _ _ _ K0 L0 return ext (focus B) M (focus K0) L0 with
  | pnil => ext_here
  | psnoc x s => ext_app (main x) (smain s)
  end.

(** ** What the user writes *)

(** The scopes of a result: [K]'s, with the focus's output scope [L]. *)
Notation out K L := (refocus K L) (only parsing).

(** At the root: nothing gone under. *)
Definition here {a b} {B : scopes a b} {M} : descent a b B M B M := pnil.

(** Under a binder of sort [t]. *)
Definition under {a b} (t : nat) {B M K L} (x : descent a b B M K L) : descent a b B M (zup t K) (lup a t L) :=
  psnoc x (sunder t shere).

(** The part for a family inside another, over some of the sorts on each
    side ([tl] on the left, nearest first; [tr] on the right): step by
    step. *)
Definition restrict_map {a b aT bT} (tl : thin a aT) (tr : thin b bT) {B M K L} (x : descent aT bT B M K L)
    : descent a b (zrestr tl tr B) M (zrestr tl tr K) L :=
  pmap (fun K _ => zrestr tl tr K) (fun _ L => L) (fun _ _ _ _ s => srestrict_lr tl tr s) x.

(** Keeping every sort, the descent itself. *)
Definition restrict_lr {a b aT bT} (tl : thin a aT) (tr : thin b bT) {B M K L} (x : descent aT bT B M K L)
    : descent a b (zrestr tl tr B) M (zrestr tl tr K) L :=
  match tl as tl0 in thin a0 aT0 return forall B K, descent aT0 bT B M K L ->
      descent a0 b (zrestr tl0 tr B) M (zrestr tl0 tr K) L with
  | tid =>
      match tr as tr0 in thin b0 bT0 return forall B K, descent _ bT0 B M K L ->
          descent _ b0 (zrestr tid tr0 B) M (zrestr tid tr0 K) L with
      | tid => fun _ _ x => x
      | tr0 => fun _ _ x => restrict_map tid tr0 x
      end
  | tl0 => fun _ _ x => restrict_map tl0 tr x
  end B K x.

Lemma restrict_lr_map {a b aT bT} (tl : thin a aT) (tr : thin b bT) {B M K L} (x : descent aT bT B M K L) :
  restrict_lr tl tr x = restrict_map tl tr x.
Proof.
  destruct tl; [destruct tr|..]; cbn; try reflexivity.
  unfold restrict_map; induction x as [|K L K' L' x IH s]; cbn; [reflexivity|].
  rewrite <- IH; reflexivity.
Qed.

(** The witness for a family inside another, over the sorts [s] keeps. *)
Definition restrict {a b} (s : mask) {B M K L} (x : descent a b B M K L)
    : descent (lkept s a) (rkept s a b) (zsub s B) M (zsub s K) L :=
  restrict_lr (tl_of s a) (tr_of s a b) x.
Arguments restrict {a b} s {B M K L} x /.

(** Written after the witness: [x‹+ -›]. *)
Notation "z ‹ m" := (zsub m z) (only printing, at level 1, left associativity, m custom sorts at level 2, format "z ‹ m").
Notation "x ‹ m" := (restrict m x) (at level 1, left associativity, m custom sorts at level 2, format "x ‹ m").

(** ** Operations of the library *)

(** Composing (rebase): one descent after another. *)
Definition fapp {a b} {B : scopes a b} {M} {K L K' L'} (x1 : descent a b B M K L) (x2 : descent a b K L K' L') : descent a b B M K' L' :=
  papp x1 x2.

(** Through a middle base [Mi] of the focus (assoc): step by step. *)
Fixpoint fmid {a b B M K L} Mi (x : descent a b B M K L) : nat :=
  match x with
  | pnil => Mi
  | psnoc x s => smid (fmid Mi x) s
  end.

Fixpoint fleft {a b B M K L} Mi (x : descent a b B M K L) : descent a b B Mi K (fmid Mi x) :=
  match x in path _ _ _ K0 L0 return descent a b B Mi K0 (fmid Mi x) with
  | pnil => pnil
  | psnoc x s => psnoc (fleft Mi x) (sleft (fmid Mi x) s)
  end.

Fixpoint fright {a b B M K L} Mi (x : descent a b B M K L) : descent a b (refocus B Mi) M (refocus K (fmid Mi x)) L :=
  match x in path _ _ _ K0 L0 return descent a b (refocus B Mi) M (refocus K0 (fmid Mi x)) L0 with
  | pnil => pnil
  | psnoc x s => psnoc (fright Mi x) (sright (fmid Mi x) s)
  end.

(** Restricting commutes with composing. *)
Lemma restrict_lr_fapp {a b aT bT} (tl : thin a aT) (tr : thin b bT) {B M K L K' L'}
    (x1 : descent aT bT B M K L) (x2 : descent aT bT K L K' L') :
  restrict_lr tl tr (fapp x1 x2) = fapp (restrict_lr tl tr x1) (restrict_lr tl tr x2).
Proof. rewrite !restrict_lr_map; exact (pmap_papp _ _ _ x1 x2). Qed.

(** Restricting commutes with splitting: the two halves and their middle
    scope, as a dependent pair. *)
Lemma restrict_lr_split {a b aT bT} (tl : thin a aT) (tr : thin b bT) {B M K L} Mi (x : descent aT bT B M K L) :
  existT (fun m => (descent a b (zrestr tl tr B) Mi (zrestr tl tr K) m
                    * descent a b (refocus (zrestr tl tr B) Mi) M (refocus (zrestr tl tr K) m) L)%type)
    (fmid Mi x) (restrict_lr tl tr (fleft Mi x), restrict_lr tl tr (fright Mi x))
  = existT _ (fmid Mi (restrict_lr tl tr x)) (fleft Mi (restrict_lr tl tr x), fright Mi (restrict_lr tl tr x)).
Proof.
  rewrite !restrict_lr_map; unfold restrict_map.
  induction x as [|K L K' L' x IH s]; cbn; [reflexivity|].
  exact (f_equal (fun p : {m & (descent a b (zrestr tl tr B) Mi (zrestr tl tr K) m
                               * descent a b (refocus (zrestr tl tr B) Mi) M (refocus (zrestr tl tr K) m) L)%type} =>
                    let (m, pr) := p in
                    existT (fun m => (descent a b (zrestr tl tr B) Mi (zrestr tl tr K') m
                                      * descent a b (refocus (zrestr tl tr B) Mi) M (refocus (zrestr tl tr K') m) L')%type)
                      (smid m s) (psnoc (fst pr) (srestrict_lr tl tr (sleft m s)), psnoc (snd pr) (srestrict_lr tl tr (sright m s)))) IH).
Qed.

(** ** Morphisms, Kleisli functions and their laws *)

(** Quantifying over the scopes one sort at a time: at concrete sorts it
    computes to [forall] over numbers, so a law's term is indexed by
    variables and can be proved by [induction]. *)
Fixpoint vall (n : nat) : (vec n -> Prop) -> Prop :=
  match n with 0 => fun Q => Q tt | S n => fun Q => forall k : nat, vall n (fun v => Q (pair k v)) end.

Definition sall {a b} (Q : scopes a b -> Prop) : Prop :=
  vall a (fun l => forall k : nat, vall b (fun r => Q (pair l (pair k r)))).

Lemma vall_elim n Q : vall n Q -> forall v, Q v.
Proof.
  induction n as [|n IH]; cbn; [intros H []; exact H|].
  intros H [k v]; exact (IH _ (H k) v).
Qed.

Lemma sall_elim {a b} (Q : scopes a b -> Prop) : sall Q -> forall z, Q z.
Proof. intros H [l [k r]]; exact (vall_elim _ _ (vall_elim _ _ H l k) r). Qed.

Lemma vall_impl n (P Q : vec n -> Prop) : (forall v, P v -> Q v) -> vall n P -> vall n Q.
Proof.
  revert P Q; induction n as [|n IH]; cbn; intros P Q H; [apply H|].
  intros HP k; exact (IH _ _ (fun v => H (pair k v)) (HP k)).
Qed.

Lemma sall_impl {a b} (P Q : scopes a b -> Prop) : (forall z, P z -> Q z) -> sall P -> sall Q.
Proof.
  intros H; apply vall_impl; intros l Hl k.
  exact (vall_impl _ _ _ (fun r => H (pair l (pair k r))) (Hl k)).
Qed.

(** Halves of a conjunction, one sort at a time. *)
Lemma sall_proj1 {a b} (P Q : scopes a b -> Prop) : sall (fun K => P K /\ Q K) -> sall P.
Proof. apply sall_impl; intros z h; exact (proj1 h). Qed.
Lemma sall_proj2 {a b} (P Q : scopes a b -> Prop) : sall (fun K => P K /\ Q K) -> sall Q.
Proof. apply sall_impl; intros z h; exact (proj2 h). Qed.

Section Generic.

Context (a b : nat).
Notation n := (radd a (S b)).

(** A morphism of the focused sort into its carrier [F], from the bases
    [B] to the focus's scope [M] on the other side. *)
Definition morph (F : arity n) (B : scopes a b) (M : nat) : Type :=
  forall K L, descent a b B M K L -> var (focus K) -> F @ out K L.

Definition rebase_m {F B M K1 L1} (x1 : descent a b B M K1 L1) (f : morph F B M) : morph F K1 L1 :=
  fun K L x v => f K L (fapp x1 x) v.

Definition sort_kl (F : arity n) : Type :=
  forall B M (f : morph F B M) K L, descent a b B M K L -> F @ K -> F @ out K L.

(** A family over more sorts, focused on the same sort. *)
Definition fam_kl (F : arity n) {aT bT} (tl : thin a aT) (tr : thin b bT) (T : arity (radd aT (S bT))) : Type :=
  forall B M (f : morph F (zrestr tl tr B) M) K L, descent aT bT B M K L -> T @ K -> T @ out K L.

Section Laws.

Context (F : arity n) (tv : forall K, var (focus K) -> F @ K) (kp : sort_kl F).

Definition unit_m {B} : morph F B (focus B) := fun K L x v => tv (out K L) (ext_var (main x) v).

Definition comp_m {B M} Mi (g : morph F (refocus B Mi) M) (f : morph F B Mi) : morph F B M :=
  fun K L x v => kp _ _ g _ _ (fright Mi x) (f K _ (fleft Mi x) v).

(** The laws, each over the term's scope, the term, then the output scope
    and the witness (which vary under a binder).  The term's scope is
    given one sort at a time ([sall]), so the term is indexed by variables. *)
Record sort_laws : Prop := {
  s_var : forall B M (f : morph F B M) K L (x : descent a b B M K L) v, kp _ _ f _ _ x (tv K v) = f K L x v;
  s_ext : forall B M (f g : morph F B M), (forall K L x v, f K L x v = g K L x v) ->
    sall (fun K => forall t : F @ K, forall L (x : descent a b B M K L),
      kp _ _ f _ _ x t = kp _ _ g _ _ x t);
  s_rebase : forall B M (f : morph F B M) K1 L1 (x1 : descent a b B M K1 L1),
    sall (fun K => forall t : F @ K, forall L (x : descent a b K1 L1 K L),
      kp _ _ (rebase_m x1 f) _ _ x t = kp _ _ f _ _ (fapp x1 x) t);
  s_unit : forall B,
    sall (fun K => forall t : F @ K, forall x : descent a b B (focus B) K (focus K),
      kp B (focus B) (unit_m (B := B)) K (focus K) x t = t);
  s_assoc : forall B M Mi (g : morph F (refocus B Mi) M) (f : morph F B Mi),
    sall (fun K => forall t : F @ K, forall L (x : descent a b B M K L),
      kp _ _ (comp_m Mi g f) _ _ x t = kp _ _ g _ _ (fright Mi x) (kp _ _ f _ _ (fleft Mi x) t)) }.

(** The laws at any scopes. *)
Section Use.

Context (H : sort_laws).

Lemma kp_ext {B M} (f g : morph F B M) (E : forall K L x v, f K L x v = g K L x v) {K L} (x : descent a b B M K L) t :
  kp _ _ f _ _ x t = kp _ _ g _ _ x t.
Proof. exact (sall_elim _ (s_ext H B M f g E) K t L x). Qed.

Lemma kp_rebase {B M} (f : morph F B M) {K1 L1} (x1 : descent a b B M K1 L1) {K L} (x : descent a b K1 L1 K L) t :
  kp _ _ (rebase_m x1 f) _ _ x t = kp _ _ f _ _ (fapp x1 x) t.
Proof. exact (sall_elim _ (s_rebase H B M f K1 L1 x1) K t L x). Qed.

Lemma kp_unit {B K} (x : descent a b B (focus B) K (focus K)) t : kp B (focus B) (unit_m (B := B)) K (focus K) x t = t.
Proof. exact (sall_elim _ (s_unit H B) K t x). Qed.

Lemma kp_assoc {B M} Mi (g : morph F (refocus B Mi) M) (f : morph F B Mi) {K L} (x : descent a b B M K L) t :
  kp _ _ (comp_m Mi g f) _ _ x t = kp _ _ g _ _ (fright Mi x) (kp _ _ f _ _ (fleft Mi x) t).
Proof. exact (sall_elim _ (s_assoc H B M Mi g f) K t L x). Qed.

(** Through a restriction (a family's Kleisli function passes its
    restricted witness to its carrier's): rebase and assoc. *)
Lemma rebase_restrict {aT bT} (tl : thin a aT) (tr : thin b bT) {B : scopes aT bT} {M}
    (f : morph F (zrestr tl tr B) M) {K1 L1 K2 L2}
    (x1 : descent aT bT B M K1 L1) (x2 : descent aT bT K1 L1 K2 L2) t :
  kp _ _ (rebase_m (restrict_map tl tr x1) f) _ _ (restrict_map tl tr x2) t = kp _ _ f _ _ (restrict_map tl tr (fapp x1 x2)) t.
Proof. rewrite <- !restrict_lr_map, restrict_lr_fapp; apply kp_rebase. Qed.

Lemma unit_restrict {aT bT} (tl : thin a aT) (tr : thin b bT) {B K : scopes aT bT} (x : descent aT bT B (focus B) K (focus K)) t :
  kp (zrestr tl tr B) (focus B) (unit_m (B := zrestr tl tr B)) (zrestr tl tr K) (focus K) (restrict_map tl tr x) t = t.
Proof. exact (kp_unit (restrict_map tl tr x) t). Qed.

Lemma assoc_restrict {aT bT} (tl : thin a aT) (tr : thin b bT) {B : scopes aT bT} {M} Mi
    (g : morph F (zrestr tl tr (refocus B Mi)) M) (f : morph F (zrestr tl tr B) Mi)
    {K L} (x : descent aT bT B M K L) t :
  kp _ _ (comp_m (B := zrestr tl tr B) (M := M) Mi g f) _ _ (restrict_map tl tr x) t
  = kp _ _ g _ _ (restrict_map tl tr (fright Mi x)) (kp _ _ f _ _ (restrict_map tl tr (fleft Mi x)) t).
Proof.
  rewrite <- !restrict_lr_map, kp_assoc.
  exact (f_equal (fun p : {m & (descent a b (zrestr tl tr B) Mi (zrestr tl tr K) m
                               * descent a b (refocus (zrestr tl tr B) Mi) M (refocus (zrestr tl tr K) m) L)%type} =>
                    let (m, pr) := p in (kp _ _ g _ _ (snd pr) (kp _ _ f _ _ (fst pr) t) : F @ out (zrestr tl tr K) L))
                 (eq_sym (restrict_lr_split tl tr Mi x))).
Qed.

End Use.

End Laws.

End Generic.

Arguments kp_ext {a b F tv kp} H {B M} f g E {K L} x t.
Arguments kp_rebase {a b F tv kp} H {B M} f {K1 L1} x1 {K L} x t.
Arguments kp_unit {a b F tv kp} H {B K} x t.
Arguments kp_assoc {a b F tv kp} H {B M} Mi g f {K L} x t.
Arguments rebase_restrict {a b F tv kp} H {aT bT} tl tr {B M} f {K1 L1 K2 L2} x1 x2 t.
Arguments unit_restrict {a b F tv kp} H {aT bT} tl tr {B K} x t.
Arguments assoc_restrict {a b F tv kp} H {aT bT} tl tr {B M} Mi g f {K L} x t.

(** For a family over sorts [aT], [bT] around the focus, containing a family
    over the sorts [s] keeps: that family's morphisms and the family's
    Kleisli function along them. *)
Definition morph_in {aT bT} (s : mask) (B : scopes aT bT) (M : nat) (F : arity (radd (lkept s aT) (S (rkept s aT bT)))) : Type :=
  morph (lkept s aT) (rkept s aT bT) F (zsub s B) M.

Definition fam_kl_in (aT bT : nat) (s : mask) (F : arity (radd (lkept s aT) (S (rkept s aT bT)))) (T : arity (radd aT (S bT))) : Type :=
  fam_kl (lkept s aT) (rkept s aT bT) F (tl_of s aT) (tr_of s aT bT) T.

(** The laws of a family's Kleisli function, its carrier over the sorts
    [s] keeps; stated as the user writes the witness, [x‹…›]. *)
Section Fam.

Context (aT bT : nat) (s : mask).
Local Notation a := (lkept s aT).
Local Notation b := (rkept s aT bT).
Context (F : arity (radd a (S b))) (tv : forall K, var (focus K) -> F @ K) (kp : sort_kl a b F).

Record fam_laws (T : arity (radd aT (S bT))) (k : fam_kl_in aT bT s F T) : Prop := {
  f_ext : forall B M (f g : morph_in s B M F), (forall K L x v, f K L x v = g K L x v) ->
    sall (fun K => forall t : T @ K, forall L (x : descent aT bT B M K L),
      k _ _ f _ _ x t = k _ _ g _ _ x t);
  f_rebase : forall B M (f : morph_in s B M F) K1 L1 (x1 : descent aT bT B M K1 L1),
    sall (fun K => forall t : T @ K, forall L (x : descent aT bT K1 L1 K L),
      k _ _ (rebase_m a b (restrict s x1) f) _ _ x t = k _ _ f _ _ (fapp x1 x) t);
  f_unit : forall B,
    sall (fun K => forall t : T @ K, forall x : descent aT bT B (focus B) K (focus K),
      k B (focus B) (unit_m a b F tv (B := zsub s B)) _ _ x t = t);
  f_assoc : forall B M Mi (g : morph_in s (refocus B Mi) M F) (f : morph_in s B Mi F),
    sall (fun K => forall t : T @ K, forall L (x : descent aT bT B M K L),
      k B M (comp_m a b F kp (B := zsub s B) (M := M) Mi g f) _ _ x t = k _ _ g _ _ (fright Mi x) (k _ _ f _ _ (fleft Mi x) t)) }.

End Fam.


(** A family's laws at any scopes. *)
Section FamUse.

Context {aT bT : nat} {s : mask} {F : arity (radd (lkept s aT) (S (rkept s aT bT)))} {tv : forall K, var (focus K) -> F @ K}
  {kp : sort_kl _ _ F} {T : arity (radd aT (S bT))} {k : fam_kl_in aT bT s F T} (H : fam_laws aT bT s F tv kp T k).

Lemma fk_ext {B M} (f g : morph_in s B M F) (E : forall K L x v, f K L x v = g K L x v) {K L} (x : descent aT bT B M K L) t :
  k _ _ f _ _ x t = k _ _ g _ _ x t.
Proof. exact (sall_elim _ (f_ext _ _ _ _ _ _ _ _ H B M f g E) K t L x). Qed.

Lemma fk_unit {B K} (x : descent aT bT B (focus B) K (focus K)) t :
  k B (focus B) (unit_m _ _ F tv (B := zsub s B)) _ _ x t = t.
Proof. exact (sall_elim _ (f_unit _ _ _ _ _ _ _ _ H B) K t x). Qed.

Lemma fk_assoc {B M} Mi (g : morph_in s (refocus B Mi) M F) (f : morph_in s B Mi F) {K L} (x : descent aT bT B M K L) t :
  k B M (comp_m _ _ F kp (B := zsub s B) (M := M) Mi g f) _ _ x t = k _ _ g _ _ (fright Mi x) (k _ _ f _ _ (fleft Mi x) t).
Proof. exact (sall_elim _ (f_assoc _ _ _ _ _ _ _ _ H B M Mi g f) K t L x). Qed.

End FamUse.

(** ** Weakening along the other sorts

    A substitution's payloads are terms at the root; under binders of
    other sorts they are weakened.  How is part of the substitution's
    class ([sweak]): along one step, by the other sorts' parts of it, with
    three facts.  With no other sorts it is the identity ([weak00]); a sort
    with others builds it from their Kleisli functions on the family. *)

(** A zipper from its parts. *)
Definition zat {a b} (l : vec a) (k : nat) (r : vec b) : scopes a b := pair l (pair k r).

Section Wk.

Context {na nb : nat} {F : arity (radd na (S nb))}.

(** Along one step, by its other sorts' parts. *)
Definition wks_ty : Type :=
  forall Kl Kl' Kr Kr', wit na Kl Kl Kl' Kl' -> wit nb Kr Kr Kr' Kr' ->
    forall k, F @ zat Kl k Kr -> F @ zat Kl' k Kr'.

(** Along a descent: step by step, in order. *)
Fixpoint wk_with (w : wks_ty) {B M K L} (x : descent na nb B M K L) k : F @ refocus B k -> F @ refocus K k :=
  match x in path _ _ _ K0 L0 return F @ refocus B k -> F @ refocus K0 k with
  | pnil => fun u => u
  | psnoc x s => fun u => w _ _ _ _ (first s) (second (second s)) k (wk_with w x k u)
  end.

(** A natural morphism: along the sort's own binders [h], its result
    weakened along the others. *)
Definition wkm_with (w : wks_ty) {B : scopes na nb} {n p} (h : forall k l, ext n p k l -> var k -> F @ refocus B l)
  : morph na nb F (refocus B n) p :=
  fun K L x v => wk_with w x L (h _ _ (main x) v).

End Wk.

Record weakening (na nb : nat) (F : arity (radd na (S nb))) (tv : forall K, var (focus K) -> F @ K) (kp : sort_kl na nb F) := {
  wks : forall Kl Kl' Kr Kr', wit na Kl Kl Kl' Kl' -> wit nb Kr Kr Kr' Kr' ->
    forall k, F @ zat Kl k Kr -> F @ zat Kl' k Kr';
  (** Along no binders, nothing. *)
  wks_here : forall Kl Kr k u, wks Kl Kl Kr Kr (whome na Kl Kl) (whome nb Kr Kr) k u = u;
  (** The focused sort's variables are kept. *)
  wks_var : forall Kl Kl' Kr Kr' wl wr k v, wks Kl Kl' Kr Kr' wl wr k (tv (zat Kl k Kr) v) = tv (zat Kl' k Kr') v;
  (** A syntax map for the focused sort's substitution at the root. *)
  wks_kleisli : forall Kl Kl' Kr Kr' wl wr k l (h : forall k2 l2, ext k l k2 l2 -> var k2 -> F @ zat Kl l2 Kr) T,
    wks Kl Kl' Kr Kr' wl wr l (kp (zat Kl k Kr) l (wkm_with wks (B := zat Kl k Kr) h) _ _ here T)
    = kp (zat Kl' k Kr') l (wkm_with wks (B := zat Kl' k Kr') (fun k2 l2 e v => wks Kl Kl' Kr Kr' wl wr l2 (h k2 l2 e v))) _ _ here
        (wks Kl Kl' Kr Kr' wl wr k T) }.

Arguments wks {na nb F tv kp} w {Kl Kl' Kr Kr'} wl wr k u.
Arguments wks_here {na nb F tv kp} w Kl Kr k u.
Arguments wks_var {na nb F tv kp} w {Kl Kl' Kr Kr'} wl wr k v.
Arguments wks_kleisli {na nb F tv kp} w Kl Kl' Kr Kr' wl wr k l h T.

(** With no other sorts, nothing to weaken. *)
Section W00.
Context (F : arity (radd 0 1)) (tv : forall K, var (focus K) -> F @ K) (kp : sort_kl 0 0 F).

Definition wks00 : forall Kl Kl' Kr Kr', wit 0 Kl Kl Kl' Kl' -> wit 0 Kr Kr Kr' Kr' ->
    forall k, F @ zat Kl k Kr -> F @ zat Kl' k Kr' := fun _ _ _ _ _ _ _ u => u.

Definition weak00 : weakening 0 0 F tv kp.
Proof.
  refine {| wks := wks00; wks_here _ _ _ _ := eq_refl |};
    intros Kl Kl' Kr Kr'; destruct Kl, Kl', Kr, Kr'; reflexivity.
Defined.

End W00.

(** ** The classes

    A sort's family and its Kleisli function ([SortKleisli]); its
    variables and laws ([SortSyntax]); a family over some of the sorts of
    a carrier, its Kleisli function and laws ([FamKleisli],
    [FamSyntax]).  Keyed on the user's families and the sort's place
    ([a] sorts to its left, [b] to its right); the laws are the records
    above, so a user proves them as before ([kleisli_induction]) and
    declares the instances from them. *)
Class SortKleisli (a b : nat) (F : arity (radd a (S b))) := skleisli : sort_kl a b F.

Class SortSyntax (a b : nat) (F : arity (radd a (S b))) {kp : SortKleisli a b F} := {
  svar : forall K, var (focus K) -> F @ K;
  slaws : sort_laws a b F svar kp;
  (** How payloads are weakened along the other sorts' binders. *)
  sweak : weakening a b F svar kp }.

Class FamKleisli (aT bT : nat) (s : mask) (F : arity (radd (lkept s aT) (S (rkept s aT bT))))
    (T : arity (radd aT (S bT))) :=
  fkleisli : fam_kl_in aT bT s F T.

Class FamSyntax (aT bT : nat) (s : mask) (F : arity (radd (lkept s aT) (S (rkept s aT bT))))
    {kp : SortKleisli _ _ F} {sy : SortSyntax _ _ F} (T : arity (radd aT (S bT))) {kt : FamKleisli aT bT s F T} :=
  flaws : fam_laws aT bT s F svar kp T kt.

Arguments skleisli {a b F kp} B M f {K L} x t : rename.
Arguments svar {a b F kp sy} K v : rename.
Arguments fkleisli {aT bT s F T kt} B M f {K L} x t : rename.

(** ** All the laws at once

    [kleisli_induction] proves law records ([sort_laws], [fam_laws]),
    any number of them joined by [/\], which it splits first.  Without
    [with], each record is proved by its own induction; [with S], all of
    them together by [S], their combined induction scheme (for mutually
    recursive Kleisli functions).  [using Lc] adds the carrier's laws [Lc],
    for families.  Each law is proved exactly as by hand (below,
    [kl_ty_ext] and so on):
    - the record's statement is put into the hand-written lemma's form:
      the scopes one sort at a time unfold to numbers ([cbn [sall vall]]),
      and the term's type [F @ ⟪…⟫] computes to the user's [ty k];
    - then [induction t] (or [apply S], for both families at once);
      [intros; cbn; f_equal], and each case is closed by [easy]
      (computation, or the induction hypothesis at the witness or one more
      binder down) or, in a family, by one law of the carrier, tried in a
      fixed order ([kp_ext], [kp_unit], [kp_rebase], [kp_assoc] when
      the mask keeps every sort, [rebase_restrict], [assoc_restrict]
      otherwise), each by [simple apply].
    The [var] law is computation.  There is no search: a case is one of
    these or the tactic fails on it, and that law is written by hand.

    It suffices when the Kleisli function is structural: its variable
    case is the morphism at the witness; each other case is a constructor
    whose arguments are a recursive call at the witness or [under t] of
    it (of the same function or, for mutual families, the other one), the
    carrier's Kleisli function at [x‹…›], or the argument unchanged.  After
    [f_equal] each such argument is one of those goals. *)

(** A case that is none of the expected kinds. *)
Ltac kleisli_case close :=
  first [ close
        | lazymatch goal with |- ?g =>
            fail 1 "kleisli_induction: cannot close" g
                   "(a call of another family's Kleisli function needs its laws:"
                   "using <its laws>, or with <the combined scheme> for mutual families)"
          end ].

(** One law: the hand proof. *)
Ltac kleisli_law_ind close :=
  intros until t; cbn [sall vall];
  (* the term, the last hypothesis *)
  match goal with u : _ |- _ => cbn in u; induction u end;
  intros; cbn; f_equal; kleisli_case close.

(** The closing step in a family: computation and the induction
    hypotheses, or one law of the carrier [Lc]. *)
Ltac kleisli_close_carrier Lc :=
  first [ easy
        | solve [simple apply (kp_ext Lc); assumption]
        | solve [simple apply (kp_unit Lc)]
        | solve [simple apply (kp_rebase Lc)]
        | solve [simple apply (kp_assoc Lc)]
        | solve [simple apply (rebase_restrict Lc)]
        | solve [simple apply (unit_restrict Lc)]
        | solve [simple apply (assoc_restrict Lc)] ].

Ltac kleisli_not_laws :=
  fail 0 "kleisli_induction: the goal is not law records (sort_laws, fam_laws)"
         "joined by /\".

(** One record by its own induction; [close] ends each case. *)
Ltac kleisli_one close :=
  idtac; lazymatch goal with
  | |- sort_laws _ _ _ _ _ => split; [reflexivity | kleisli_law_ind close ..]
  | |- fam_laws _ _ _ _ _ _ _ _ => split; kleisli_law_ind close
  | |- _ => kleisli_not_laws
  end.

(** The goal is law records joined by [/\]. *)
Ltac kleisli_check G :=
  lazymatch G with
  | ?A /\ ?B => kleisli_check A; kleisli_check B
  | sort_laws _ _ _ _ _ => idtac
  | fam_laws _ _ _ _ _ _ _ _ => idtac
  | _ => kleisli_not_laws
  end.

(** Every conjunction split; [tac] on each record. *)
Ltac kleisli_split0 tac :=
  lazymatch goal with
  | |- _ /\ _ => split; kleisli_split0 tac
  | |- _ => tac
  end.

Ltac kleisli_split tac := lazymatch goal with |- ?G => kleisli_check G end; kleisli_split0 tac.

(** All the records proved together, by the combined induction scheme
    [S]: each record is built from four joint laws, each the conjunction
    of every record's (in the goal's shape), and each joint law is one
    [apply S], whose cases have the induction hypotheses of every family.
    At each conjunction the joint laws are split ([sall_proj1],
    [sall_proj2]); a record is built from its part. *)
Ltac kleisli_record e r u a :=
  lazymatch goal with
  | |- sort_laws ?na ?nb ?F ?tv ?kp =>
      refine (Build_sort_laws na nb F tv kp (fun _ _ _ _ _ _ _ => eq_refl) e r u a)
  | |- fam_laws ?aT ?bT ?s ?F ?tv ?kp ?T ?k =>
      refine (Build_fam_laws aT bT s F tv kp T k e r u a)
  | |- _ => kleisli_not_laws
  end.

Ltac kleisli_build e r u a :=
  lazymatch goal with
  | |- _ /\ _ =>
      let e1 := fresh "e" in let r1 := fresh "r" in let u1 := fresh "u" in let a1 := fresh "a" in
      let e2 := fresh "e" in let r2 := fresh "r" in let u2 := fresh "u" in let a2 := fresh "a" in
      refine (let e1 := fun B M f g E => sall_proj1 _ _ (e B M f g E) in
              let e2 := fun B M f g E => sall_proj2 _ _ (e B M f g E) in
              let r1 := fun B M f K1 L1 x1 => sall_proj1 _ _ (r B M f K1 L1 x1) in
              let r2 := fun B M f K1 L1 x1 => sall_proj2 _ _ (r B M f K1 L1 x1) in
              let u1 := fun B => sall_proj1 _ _ (u B) in
              let u2 := fun B => sall_proj2 _ _ (u B) in
              let a1 := fun B M Mi g f => sall_proj1 _ _ (a B M Mi g f) in
              let a2 := fun B M Mi g f => sall_proj2 _ _ (a B M Mi g f) in
              conj _ _);
      [ kleisli_build e1 r1 u1 a1 | kleisli_build e2 r2 u2 a2 ]
  | |- _ => kleisli_record e r u a
  end.

(** The carrier's sorts, read off the first record. *)
Ltac kleisli_sorts G k :=
  lazymatch G with
  | ?R /\ _ => kleisli_sorts R k
  | sort_laws ?na ?nb _ _ _ => k na nb
  | fam_laws ?aT ?bT ?s _ _ _ _ _ => k (lkept s aT) (rkept s aT bT)
  | _ => kleisli_not_laws
  end.

Ltac kleisli_together scheme close na nb :=
  let e := fresh "e" in let r := fresh "r" in let u := fresh "u" in let a := fresh "a" in
  (* the joint laws (shelved), then the records from them *)
  unshelve (refine (
    let e : forall (B : scopes na nb) (M : nat) (f g : morph na nb _ B M), (forall K L x v, f K L x v = g K L x v) ->
              sall (fun K : scopes na nb => _) := _ in
    let r : forall (B : scopes na nb) (M : nat) (f : morph na nb _ B M) K1 L1 (x1 : descent na nb B M K1 L1),
              sall (fun K : scopes na nb => _) := _ in
    let u : forall B : scopes na nb, sall (fun K : scopes na nb => _) := _ in
    let a : forall (B : scopes na nb) (M : nat) Mi (g : morph na nb _ (refocus B Mi) M) (f : morph na nb _ B Mi),
              sall (fun K : scopes na nb => _) := _ in
    _);
    kleisli_build e r u a);
  (* then each joint law, by the scheme *)
  intros; cbn [sall vall]; apply scheme; intros; cbn; f_equal; kleisli_case close.

(** Without a carrier's laws, a family's record is an error. *)
Ltac kleisli_one_sort :=
  idtac; lazymatch goal with
  | |- fam_laws _ _ _ _ _ _ _ _ =>
      fail 0 "kleisli_induction: a family's laws use its carrier's:"
             "kleisli_induction using <the carrier's sort_laws>"
  | |- _ => kleisli_one easy
  end.

Tactic Notation "kleisli_induction" := kleisli_split ltac:(kleisli_one_sort).
Tactic Notation "kleisli_induction" "using" constr(Lc) := kleisli_split ltac:(kleisli_one ltac:(kleisli_close_carrier Lc)).
Tactic Notation "kleisli_induction" "with" constr(scheme) :=
  lazymatch goal with |- ?G => kleisli_check G; kleisli_sorts G ltac:(fun na nb => kleisli_together scheme easy na nb) end.
Tactic Notation "kleisli_induction" "with" constr(scheme) "using" constr(Lc) :=
  lazymatch goal with |- ?G => kleisli_check G;
    kleisli_sorts G ltac:(fun na nb => kleisli_together scheme ltac:(kleisli_close_carrier Lc) na nb) end.

(** ** System F *)

Inductive ty (N : nat) : Type :=
| tyvar (v : var N)
| tyarr (A B : ty N)
| tyall (B : ty (S N)).

Arguments tyvar {N} v.
Arguments tyarr {N} A B.
Arguments tyall {N} B.

Inductive tm (N K : nat) : Type :=
| tmvar (v : var K)
| lam (A : ty N) (b : tm N (S K))
| app (t u : tm N K)
| tlam (b : tm (S N) K)
| tapp (t : tm N K) (A : ty N).

Arguments tmvar {N K} v.
Arguments lam {N K} A b.
Arguments app {N K} t u.
Arguments tlam {N K} b.
Arguments tapp {N K} t A.

(** The user's three Kleisli functions.  Sorts: types 0, terms 1. *)

(** Types, focused on their one sort. *)
Fixpoint kl_ty {B M} (f : morph 0 0 ty B M) {K L} (x : descent 0 0 B M K L) (A : ty @ K) : ty @ out K L :=
  match A with
  | tyvar v => f K L x v
  | tyarr A A' => tyarr (kl_ty f x A) (kl_ty f x A')
  | tyall A => tyall (kl_ty f (under 0 x) A)
  end.

(** Terms, focused on term variables. *)
Fixpoint kl_tm {B M} (f : morph 1 0 tm B M) {K L} (x : descent 1 0 B M K L) (t : tm @ K) : tm @ out K L :=
  match t with
  | tmvar v => f K L x v
  | lam A u => lam A (kl_tm f (under 1 x) u)
  | app t u => app (kl_tm f x t) (kl_tm f x u)
  | tlam u => tlam (kl_tm f (under 0 x) u)
  | tapp t A => tapp (kl_tm f x t) A
  end.

(** Terms, focused on type variables.  Types are inside terms, over the
    first of their sorts ([x‹+ -›]). *)
Fixpoint kl_tmty {B : scopes 0 1} {M} (f : morph 0 0 ty _ M)
    {K L} (x : descent 0 1 B M K L) (t : tm @ K) : tm @ out K L :=
  match t with
  | tmvar v => tmvar v
  | lam A u => lam (kl_ty f x‹+ -› A) (kl_tmty f (under 1 x) u)
  | app t u => app (kl_tmty f x t) (kl_tmty f x u)
  | tlam u => tlam (kl_tmty f (under 0 x) u)
  | tapp t A => tapp (kl_tmty f x t) (kl_ty f x‹+ -› A)
  end.


(** ** Their laws: routine inductions *)

(** Concrete zippers, for the laws' statements: [⟪ l | k | r ⟫], the sorts
    left of the focus (nearest first), the focus, the sorts right of it. *)
Declare Custom Entry vec.
Notation "[ ]" := tt (in custom vec at level 0).
Notation "[ x ; .. ; y ]" := (pair x .. (pair y tt) ..) (in custom vec at level 0, x constr at level 200, y constr at level 200).
Notation "⟪ l | k | r ⟫" := (pair l (pair k r)) (at level 0, l custom vec at level 0, r custom vec at level 0, k constr at level 200).

(** Each law by induction on the term; under a binder, the induction
    hypothesis at the witness one binder down. *)

Lemma kl_ty_ext {B M} (f g : morph 0 0 ty B M) (H : forall K L x v, f K L x v = g K L x v) :
  forall n (A : ty n) l (x : descent 0 0 B M ⟪[] | n | []⟫ l), kl_ty f x A = kl_ty g x A.
Proof. intros n A; induction A; intros; cbn; f_equal; easy. Qed.

Lemma kl_ty_rebase {B M} (f : morph 0 0 ty B M) {K1 L1} (x1 : descent 0 0 B M K1 L1) :
  forall n (A : ty n) l (x : descent 0 0 K1 L1 ⟪[] | n | []⟫ l),
  kl_ty (rebase_m 0 0 x1 f) x A = kl_ty f (fapp x1 x) A.
Proof. intros n A; induction A; intros; cbn; f_equal; easy. Qed.

Lemma kl_ty_unit B :
  forall n (A : ty n) (x : descent 0 0 B (focus B) ⟪[] | n | []⟫ n),
  kl_ty (unit_m 0 0 ty (fun K v => tyvar v) (B := B)) x A = A.
Proof. intros n A; induction A; intros; cbn; f_equal; easy. Qed.

Lemma kl_ty_assoc {B M} Mi (g : morph 0 0 ty (refocus B Mi) M) (f : morph 0 0 ty B Mi) :
  forall n (A : ty n) l (x : descent 0 0 B M ⟪[] | n | []⟫ l),
  kl_ty (comp_m 0 0 ty (@kl_ty) Mi g f) x A = kl_ty g (fright Mi x) (kl_ty f (fleft Mi x) A).
Proof. intros n A; induction A; intros; cbn; f_equal; easy. Qed.

Definition ty_laws : sort_laws 0 0 ty (fun K v => tyvar v) (@kl_ty) :=
  {| s_var _ _ _ _ _ _ _ := eq_refl; s_ext := @kl_ty_ext; s_rebase := @kl_ty_rebase;
     s_unit := kl_ty_unit; s_assoc := @kl_ty_assoc |}.

(** The same, all at once. *)
Definition tm_laws : sort_laws 1 0 tm (fun K v => tmvar v) (@kl_tm).
Proof. kleisli_induction. Defined.

(** Types inside terms, over the first of their sorts: where [kl_tmty]
    calls [kl_ty], the laws of [kl_ty] (through the restriction). *)
Definition ty_in_tm : mask := true :: false :: nil.
#[export] Typeclasses Transparent ty_in_tm.

Definition tmty_laws : fam_laws 0 1 ty_in_tm ty (fun K v => tyvar v) (@kl_ty) tm (@kl_tmty).
Proof. kleisli_induction using ty_laws. Defined.

(** The instances. *)
#[export] Instance ty_kl : SortKleisli 0 0 ty := @kl_ty.
#[export] Instance ty_sy : SortSyntax 0 0 ty := {| svar K v := tyvar v; slaws := ty_laws; sweak := weak00 _ _ _ |}.
#[export] Instance tm_kl : SortKleisli 1 0 tm := @kl_tm.
#[export] Instance tmty_kl : FamKleisli 0 1 ty_in_tm ty tm := @kl_tmty.
#[export] Instance tmty_sy : FamSyntax 0 1 ty_in_tm ty tm := tmty_laws.

(** Independent records together: each by its own induction. *)
Goal sort_laws 0 0 ty (fun K v => tyvar v) (@kl_ty) /\ sort_laws 1 0 tm (fun K v => tmvar v) (@kl_tm).
Proof. kleisli_induction. Qed.

Goal sort_laws 1 0 tm (fun K v => tmvar v) (@kl_tm) /\ fam_laws 0 1 ty_in_tm ty (fun K v => tyvar v) (@kl_ty) tm (@kl_tmty).
Proof. kleisli_induction using ty_laws. Qed.

(** The tactic proves the hand-written ones too. *)
Goal sort_laws 0 0 ty (fun K v => tyvar v) (@kl_ty).
Proof. kleisli_induction. Qed.

(** ** Using it: substituting at the root *)

Definition subst_tm {B M} (f : morph 1 0 tm B M) (t : tm @ B) : tm @ out B M := kl_tm f here t.

(** ** One mask, any focus

    Three sorts, the inner family having the first and third: focused on
    any of them, the left part (nearest first) and the right part are read
    off by computation. *)
Definition keep13 : mask := true :: false :: true :: nil.

Example mask_at_0 : tl_of keep13 0 = tid /\ tr_of keep13 0 2 = tskip tid.
Proof. split; reflexivity. Qed.

Example mask_at_2 : tl_of keep13 2 = tskip tid /\ tr_of keep13 2 0 = tid.
Proof. split; reflexivity. Qed.

Example zsub_at_2 (r k : nat) x : zsub keep13 (pair (pair r (pair k tt)) (pair x tt) : scopes 2 0) = pair (pair k tt) (pair x tt).
Proof. reflexivity. Qed.
