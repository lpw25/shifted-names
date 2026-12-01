(** * Sorts by one vector of scopes, substitutions as an abstract [sub] *)
From Stdlib Require Import List StrictProp.
From ShiftedNames.Core Require Import Strict Label Var Adjustment Scoped Indexed Syntax.
Import ListNotations.

Set Primitive Projections.
Record both (A B : Type) : Type := pair { first : A; second : B }.
Unset Primitive Projections.
Arguments pair {A B} first second.
Arguments first {A B} _.
Arguments second {A B} _.

(** ** Scopes, in sort order *)
Fixpoint vec (n : nat) : Type := match n with 0 => unit | S n => both nat (vec n) end.

Fixpoint get (n p : nat) : vec n -> nat :=
  match n with 0 => fun _ => 0 | S n => fun v => match p with 0 => first v | S p => get n p (second v) end end.

Fixpoint upd (n p k : nat) : vec n -> vec n :=
  match n with
  | 0 => fun v => v
  | S n => fun v => match p with 0 => pair k (second v) | S p => pair (first v) (upd n p k (second v)) end
  end.

Fixpoint arity (n : nat) : Type := match n with 0 => Type | S n => nat -> arity n end.

Fixpoint uncurry (n : nat) : arity n -> vec n -> Type :=
  match n with 0 => fun F _ => F | S n => fun F v => uncurry n (F (first v)) (second v) end.

Definition fam_at {n} (K : vec n) (F : arity n) : Type := uncurry n F K.
Notation "F @ K" := (fam_at K F) (at level 11, K at level 10, no associativity).

(** ** Masks: which of the sorts a family has *)
Definition hd (s : list bool) : bool := match s with [] => false | b :: _ => b end.
Definition tl (s : list bool) : list bool := match s with [] => [] | _ :: s => s end.

Fixpoint nthb (p : nat) (s : list bool) : bool := match p with 0 => hd s | S p => nthb p (tl s) end.

Fixpoint cnt (s : list bool) (n : nat) : nat :=
  match n with 0 => 0 | S n => if hd s then S (cnt (tl s) n) else cnt (tl s) n end.

Fixpoint restr (s : list bool) (n : nat) : vec n -> vec (cnt s n) :=
  match n with
  | 0 => fun v => v
  | S n => fun v =>
      match hd s as b return vec (if b then S (cnt (tl s) n) else cnt (tl s) n) with
      | true => pair (first v) (restr (tl s) n (second v))
      | false => restr (tl s) n (second v)
      end
  end.

Fixpoint restrS (s : list bool) (n : nat) (S0 : list bool) : list bool :=
  match n with
  | 0 => []
  | S n => if hd s then hd S0 :: restrS (tl s) n (tl S0) else restrS (tl s) n (tl S0)
  end.

(** [t]'s sorts among [s]'s (when [t]'s are among [s]'s). *)
Fixpoint rel (s t : list bool) (n : nat) : list bool :=
  match n with
  | 0 => []
  | S n => if hd s then hd t :: rel (tl s) (tl t) n else rel (tl s) (tl t) n
  end.

(** A family's scopes narrowed to those of a family inside it. *)
Fixpoint rrestr (t u : list bool) (n : nat) : vec (cnt t n) -> vec (cnt u n) :=
  match n with
  | 0 => fun v => v
  | S n =>
      match hd t as b return vec (if b then S (cnt (tl t) n) else cnt (tl t) n) -> vec (if hd u then S (cnt (tl u) n) else cnt (tl u) n) with
      | true => fun v =>
          match hd u as c return vec (if c then S (cnt (tl u) n) else cnt (tl u) n) with
          | true => pair (first v) (rrestr (tl t) (tl u) n (second v))
          | false => rrestr (tl t) (tl u) n (second v)
          end
      | false => fun v =>
          match hd u as c return vec (if c then S (cnt (tl u) n) else cnt (tl u) n) with
          | true => pair 0 (rrestr (tl t) (tl u) n v)
          | false => rrestr (tl t) (tl u) n v
          end
      end
  end.

Fixpoint subset (t s : list bool) (n : nat) : bool :=
  match n with 0 => true | S n => (implb (hd t) (hd s) && subset (tl t) (tl s) n)%bool end.

(** ** A step: each sort's binders gone under; an active sort's input and
    output scopes, an inactive one's the same on both sides *)
Inductive sc : bool -> nat -> nat -> nat -> nat -> Type :=
| act {B M K L} (e : ext B M K L) : sc true B M K L
| pas {B M K} (e : ext B B K K) : sc false B M K K.

Fixpoint dsc (S0 : list bool) (n : nat) : vec n -> vec n -> vec n -> vec n -> Type :=
  match n with
  | 0 => fun _ _ _ _ => unit
  | S n => fun B M K L => both (sc (hd S0) (first B) (first M) (first K) (first L)) (dsc (tl S0) n (second B) (second M) (second K) (second L))
  end.

Fixpoint merge (S0 : list bool) (n : nat) : vec n -> vec n -> vec n :=
  match n with
  | 0 => fun B _ => B
  | S n => fun B M => pair (if hd S0 then first M else first B) (merge (tl S0) n (second B) (second M))
  end.

Fixpoint here (S0 : list bool) (n : nat) : forall B M, dsc S0 n B M B (merge S0 n B M) :=
  match n with
  | 0 => fun _ _ => tt
  | S n => fun B M =>
      pair (match hd S0 as b return sc b (first B) (first M) (first B) (if b then first M else first B) with
            | true => act ext_here
            | false => pas ext_here
            end) (here (tl S0) n (second B) (second M))
  end.

Definition sc_under {b B M K L} (c : sc b B M K L) : sc b B M (S K) (S L) :=
  match c with act e => act (ext_under e) | pas e => pas (ext_under e) end.

Fixpoint under (S0 : list bool) (n t : nat) : forall {B M K L}, dsc S0 n B M K L ->
    dsc S0 n B M (upd n t (S (get n t K)) K) (upd n t (S (get n t L)) L) :=
  match n with
  | 0 => fun _ _ _ _ x => x
  | S n => fun B M K L x =>
      match t with
      | 0 => pair (sc_under (first x)) (second x)
      | S t => pair (first x) (under (tl S0) n t (second x))
      end
  end.

(** Whether no sort of a step is active: then a family goes unchanged. *)
Definition cstep {m b B0 M0 K0 L0} {K L : vec m} (c : sc b B0 M0 K0 L0)
    (r : option (forall P' : arity m, P' @ K -> P' @ L)) : option (forall P : arity (S m), (P K0) @ K -> (P L0) @ L) :=
  match c in sc b1 B1 M1 K1 L1 return option (forall P : arity (S m), (P K1) @ K -> (P L1) @ L) with
  | act _ => None
  | pas _ => match r with Some c => Some (fun P p => c (P _) p) | None => None end
  end.

Fixpoint cut (n : nat) : forall {S0 B M K L}, dsc S0 n B M K L -> option (forall P : arity n, P @ K -> P @ L) :=
  match n with
  | 0 => fun _ _ _ _ _ _ => Some (fun P p => p)
  | S n => fun S0 B M K L x => cstep (first x) (cut n (second x))
  end.

(** A family's step narrowed to the sorts of a family inside it ([u]'s
    among [t]'s). *)
Fixpoint nar (n : nat) (t u S0 : list bool) (B M : vec n) {struct n} :
  forall (K L : vec (cnt t n)), Is_true_s (subset u t n) ->
  dsc (restrS t n S0) (cnt t n) (restr t n B) (restr t n M) K L ->
  dsc (restrS u n S0) (cnt u n) (restr u n B) (restr u n M) (rrestr t u n K) (rrestr t u n L).
Proof.
  destruct n as [|n]; intros K L H x.
  - exact tt.
  - cbn [cnt restr rrestr restrS subset dsc hd first second] in *.
    revert K L H x; destruct (hd t), (hd u); intros K L H x; cbn [implb andb hd first second] in *.
    + exact (pair (first x) (nar n (tl t) (tl u) (tl S0) (second B) (second M) (second K) (second L) H (second x))).
    + exact (nar n (tl t) (tl u) (tl S0) (second B) (second M) (second K) (second L) H (second x)).
    + destruct H.
    + exact (nar n (tl t) (tl u) (tl S0) (second B) (second M) K L H x).
Defined.

Inductive choice (A : SProp) (Bt : Type) : Type := is_act (a : A) | is_pas (b : Bt).
Arguments is_act {A Bt} a.
Arguments is_pas {A Bt} b.

(** One sort's entry: active, or its scope the same on both sides. *)
Definition csel {b B0 M0 K0 L0} (c : sc b B0 M0 K0 L0) : choice (Is_true_s b) (forall P : nat -> Type, P K0 -> P L0) :=
  match c in sc b1 B1 M1 K1 L1 return choice (Is_true_s b1) (forall P : nat -> Type, P K1 -> P L1) with
  | act _ => is_act stt
  | pas _ => is_pas (fun P p => p)
  end.

Fixpoint dsel (n i : nat) : forall {S0 B M K L}, dsc S0 n B M K L ->
    choice (Is_true_s (nthb i S0)) (forall P : nat -> Type, P (get n i K) -> P (get n i L)) :=
  match n with
  | 0 => fun _ _ _ _ _ _ => is_pas (fun P p => p)
  | S n => fun S0 B M K L x =>
      match i with
      | 0 => csel (first x)
      | S i => dsel n i (second x)
      end
  end.

(** The mask of the sorts numbered in [idx], among [n] from [k]. *)
Fixpoint mask_from (k n : nat) (idx : list nat) : list bool :=
  match n with 0 => [] | S n => existsb (Nat.eqb k) idx :: mask_from (S k) n idx end.

(** The number of the [i]th sort a mask keeps. *)
Fixpoint glob (s : list bool) (i : nat) : nat :=
  match s with
  | [] => 0
  | b :: s => if b then match i with 0 => 0 | S i => S (glob s i) end else S (glob s i)
  end.

(** ** The syntax: each sort's family, by the sorts it has *)
Section Syn.
Context {n : nat}.

Record fam : Type := mkfam { f_idx : list nat; f_fam : arity (cnt (mask_from 0 n f_idx) n) }.

Definition f_mask (F : fam) : list bool := mask_from 0 n (f_idx F).

(** A family's step: the step of all the sorts, restricted to its own. *)
Definition kdesc (t : list bool) (S0 : list bool) (B M : vec n) (K L : vec (cnt t n)) : Type :=
  dsc (restrS t n S0) (cnt t n) (restr t n B) (restr t n M) K L.

(** Sort [g]'s part of a morphism (its family [s]), usable when the sort
    is active ([b]). *)
Definition part (s : fam) (g : nat) (S0 : list bool) (B M : vec n) (b : bool) : Type :=
  Is_true_s b -> forall K L, kdesc (f_mask s) S0 B M K L -> var (get _ (cnt (f_mask s) g) K) -> f_fam s @ L.

(** Sort [g]'s bit, seen from its family [s]: whether it is active. *)
Definition lbit (s : fam) (g : nat) (S0 : list bool) : bool := nthb (cnt (f_mask s) g) (restrS (f_mask s) n S0).

Fixpoint morphs (sig : list fam) (g : nat) (S0 : list bool) (B M : vec n) : Type :=
  match sig with
  | [] => unit
  | s :: sig => both (part s g S0 B M (lbit s g S0)) (morphs sig (S g) S0 B M)
  end.

Definition morph (sig : list fam) (S0 : list bool) (B M : vec n) : Type := morphs sig 0 S0 B M.

Fixpoint msel (sig : list fam) (o g : nat) (S0 : list bool) (B M : vec n) : Type :=
  match sig with
  | [] => unit
  | s :: sig => match g with 0 => part s o S0 B M (lbit s o S0) | S g => msel sig (S o) g S0 B M end
  end.

Fixpoint mget (sig : list fam) (o g : nat) {S0 B M} : morphs sig o S0 B M -> msel sig o g S0 B M :=
  match sig with
  | [] => fun f => f
  | s :: sig => fun f => match g with 0 => first f | S g => mget sig (S o) g (second f) end
  end.

(** ** Substitutions

    From a family's scopes [K] to [L]: which sorts are substituted, their
    morphism, and the binders gone under. *)
Set Primitive Projections.
Record sub (sig : list fam) (F : fam) (K L : vec (cnt (f_mask F) n)) : Type := mksub {
  sS : list bool; sB : vec n; sM : vec n; sf : morph sig sS sB sM; sx : kdesc (f_mask F) sS sB sM K L }.
Unset Primitive Projections.
Arguments mksub {sig F K L} sS sB sM sf sx.
Arguments sS {sig F K L} _.
Arguments sB {sig F K L} _.
Arguments sM {sig F K L} _.
Arguments sf {sig F K L} _.
Arguments sx {sig F K L} _.

(** Under a binder of sort [i] (numbered among the family's sorts). *)
Definition up {sig F K L} (i : nat) (f : sub sig F K L) : sub sig F (upd _ i (S (get _ i K)) K) (upd _ i (S (get _ i L)) L) :=
  mksub (sS f) (sB f) (sM f) (sf f) (under _ _ i (sx f)).

(** A variable of sort [g] (the family's own): the morphism's image if
    the sort is substituted, else the variable, by the constructor [c]. *)
Definition at_var_gen {sig} (s : fam) (g : nat) {K L} (f : sub sig s K L)
    (p : part s g (sS f) (sB f) (sM f) (nthb (cnt (f_mask s) g) (restrS (f_mask s) n (sS f))))
    (c : forall K', var (get _ (cnt (f_mask s) g) K') -> f_fam s @ K')
    (v : var (get _ (cnt (f_mask s) g) K)) : f_fam s @ L :=
  match dsel _ (cnt (f_mask s) g) (sx f) with
  | is_act H => p H K L (sx f) v
  | is_pas co => c L (co var v)
  end.

(** A family inside: its function along the step narrowed to its sorts,
    or the subterm unchanged when none of them is substituted. *)
Definition on_gen {sig} {F F' : fam} {K L} (f : sub sig F K L)
    (kl : forall K' L', sub sig F' K' L' -> f_fam F' @ K' -> f_fam F' @ L')
    (A : f_fam F' @ rrestr (f_mask F) (f_mask F') n K) (H : Is_true_s (subset (f_mask F') (f_mask F) n))
    : f_fam F' @ rrestr (f_mask F) (f_mask F') n L :=
  let x' := nar n (f_mask F) (f_mask F') (sS f) (sB f) (sM f) K L H (sx f) in
  match cut _ x' with
  | Some c => c (f_fam F') A
  | None => kl _ _ (mksub (sS f) (sB f) (sM f) (sf f) x') A
  end.

End Syn.

Arguments fam : clear implicits.
Arguments mkfam {n} & f_idx f_fam.
Arguments sub {n} sig F K L.
Arguments mksub {n sig F K L} sS sB sM sf sx.
Arguments sS {n sig F K L} _.
Arguments sB {n sig F K L} _.
Arguments sM {n sig F K L} _.
Arguments sf {n sig F K L} _.
Arguments sx {n sig F K L} _.

Arguments on_gen {n sig F F' K L} f kl A H.
Notation on f kl A := (on_gen f kl A stt).

Definition sub_fam {n sig F K L} (f : @sub n sig F K L) : fam n := F.

(** The variable case: [i] is the variable's sort among the family's. *)
Notation at_var i f c v :=
  (at_var_gen _ (glob (f_mask (sub_fam f)) i) f (mget _ 0 (glob (f_mask (sub_fam f)) i) (sf f) : part _ _ _ _ _ _) (fun _ w => c w) v).
