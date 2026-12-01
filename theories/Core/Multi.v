(** Prototype: sorts by their full vector, a fixed set of active sorts. *)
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

(** The scopes first, so that they fix the number of sorts. *)
Definition fam {n} (K : vec n) (F : arity n) : Type := uncurry n F K.
Notation "F @ K" := (fam K F) (at level 11, K at level 10, no associativity).

(** ** Masks *)
Definition hd (s : list bool) : bool := match s with [] => false | b :: _ => b end.
Definition tl (s : list bool) : list bool := match s with [] => [] | _ :: s => s end.

Fixpoint nthb (p : nat) (s : list bool) : bool := match p with 0 => hd s | S p => nthb p (tl s) end.

(** The number of sorts kept among the first [n]. *)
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

(** ** A step: each sort's binders gone under; an active sort's input and
    output scopes, an inactive one's the same on both sides. *)
Inductive sc : bool -> nat -> nat -> nat -> nat -> Type :=
| act {B M K L} (e : ext B M K L) : sc true B M K L
| pas {B M K} (e : ext B B K K) : sc false B M K K.

Fixpoint dsc (S0 : list bool) (n : nat) : vec n -> vec n -> vec n -> vec n -> Type :=
  match n with
  | 0 => fun _ _ _ _ => unit
  | S n => fun B M K L => both (sc (hd S0) (first B) (first M) (first K) (first L)) (dsc (tl S0) n (second B) (second M) (second K) (second L))
  end.

(** The output scopes at the root: an active sort's output base, an
    inactive one's input. *)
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

Fixpoint under (S0 : list bool) (n t : nat) : forall {B M K L}, dsc S0 n B M K L -> dsc S0 n B M (upd n t (S (get n t K)) K) (upd n t (S (get n t L)) L) :=
  match n with
  | 0 => fun _ _ _ _ x => x
  | S n => fun B M K L x =>
      match t with
      | 0 => pair (sc_under (first x)) (second x)
      | S t => pair (first x) (under (tl S0) n t (second x))
      end
  end.
Arguments under {S0 n} t {B M K L} x.

(** Restricting a step to a family's sorts. *)
Fixpoint thin (r : list bool) (n : nat) : forall {S0 B M K L}, dsc S0 n B M K L ->
    dsc (restrS r n S0) (cnt r n) (restr r n B) (restr r n M) (restr r n K) (restr r n L) :=
  match n with
  | 0 => fun _ _ _ _ _ x => x
  | S n => fun S0 B M K L x =>
      match hd r as b return
        dsc (if b then hd S0 :: restrS (tl r) n (tl S0) else restrS (tl r) n (tl S0)) (if b then S (cnt (tl r) n) else cnt (tl r) n)
          (match b as b0 return vec (if b0 then S (cnt (tl r) n) else cnt (tl r) n) with
           | true => pair (first B) (restr (tl r) n (second B)) | false => restr (tl r) n (second B) end)
          (match b as b0 return vec (if b0 then S (cnt (tl r) n) else cnt (tl r) n) with
           | true => pair (first M) (restr (tl r) n (second M)) | false => restr (tl r) n (second M) end)
          (match b as b0 return vec (if b0 then S (cnt (tl r) n) else cnt (tl r) n) with
           | true => pair (first K) (restr (tl r) n (second K)) | false => restr (tl r) n (second K) end)
          (match b as b0 return vec (if b0 then S (cnt (tl r) n) else cnt (tl r) n) with
           | true => pair (first L) (restr (tl r) n (second L)) | false => restr (tl r) n (second L) end)
      with
      | true => pair (first x) (thin (tl r) n (second x))
      | false => thin (tl r) n (second x)
      end
  end.

(** Whether the step leaves the sorts of [r] alone: if so, a family over
    them goes unchanged. *)
Fixpoint cut (r : list bool) (n : nat) : forall {S0 B M K L}, dsc S0 n B M K L ->
    option (forall P : arity (cnt r n), P @ restr r n K -> P @ restr r n L) :=
  match n with
  | 0 => fun _ _ _ _ _ _ => Some (fun P p => p)
  | S n => fun S0 B M K L x =>
      let rest := cut (tl r) n (second x) in
      match hd r as b return
        option (forall P : arity (if b then S (cnt (tl r) n) else cnt (tl r) n),
          P @ (match b as b0 return vec (if b0 then S (cnt (tl r) n) else cnt (tl r) n) with
               | true => pair (first K) (restr (tl r) n (second K)) | false => restr (tl r) n (second K) end) ->
          P @ (match b as b0 return vec (if b0 then S (cnt (tl r) n) else cnt (tl r) n) with
               | true => pair (first L) (restr (tl r) n (second L)) | false => restr (tl r) n (second L) end))
      with
      | false => rest
      | true =>
          match first x in sc b0 B0 M0 K0 L0 return
            option (forall P', P' @ restr (tl r) n (second K) -> P' @ restr (tl r) n (second L)) ->
            option (forall P : arity (S (cnt (tl r) n)), (P K0) @ restr (tl r) n (second K) -> (P L0) @ restr (tl r) n (second L))
          with
          | act _ => fun _ => None
          | pas _ => fun r0 => match r0 with Some c => Some (fun P p => c (P _) p) | None => None end
          end rest
      end
  end.

(** A family inside another: its function along the step restricted to
    its sorts, unless none of them is active. *)
Definition on (r : list bool) {n S0 B M K L} (x : dsc S0 n B M K L) {P : arity (cnt r n)}
    (k : dsc (restrS r n S0) (cnt r n) (restr r n B) (restr r n M) (restr r n K) (restr r n L) -> P @ restr r n K -> P @ restr r n L)
    (t : P @ restr r n K) : P @ restr r n L :=
  match cut r n x with Some c => c P t | None => k (thin r n x) t end.

(** One sort's entry: active, or its scope the same on both sides. *)
Inductive choice (A : SProp) (Bt : Type) : Type := is_act (a : A) | is_pas (b : Bt).
Arguments is_act {A Bt} a.
Arguments is_pas {A Bt} b.

Fixpoint dsel (n i : nat) : forall {S0 B M K L}, dsc S0 n B M K L ->
    choice (Is_true_s (nthb i S0)) (forall P : nat -> Type, P (get n i K) -> P (get n i L)) :=
  match n with
  | 0 => fun _ _ _ _ _ _ => is_pas (fun P p => p)
  | S n => fun S0 B M K L x =>
      match i with
      | 0 => match first x in sc b B0 M0 K0 L0 return choice (Is_true_s b) (forall P : nat -> Type, P K0 -> P L0) with
             | act _ => is_act stt
             | pas _ => is_pas (fun P p => p)
             end
      | S i => dsel n i (second x)
      end
  end.

(** ** The syntax: each sort's family, the sorts it has, and its own
    place among them *)
Record sinfo (n : nat) : Type := { s_mask : list bool; s_pos : nat; s_fam : arity (cnt s_mask n) }.
Arguments s_mask {n} _.
Arguments s_pos {n} _.
Arguments s_fam {n} _.

Section Syn.
Context {n : nat}.

(** A family over the sorts [t]: its step, restricted. *)
Definition kdesc (t : list bool) (S0 : list bool) (B M : vec n) (K L : vec (cnt t n)) : Type :=
  dsc (restrS t n S0) (cnt t n) (restr t n B) (restr t n M) K L.

(** One sort's part of a morphism: its variables' images. *)
Definition body (si : sinfo n) (S0 : list bool) (B M : vec n) : Type :=
  forall K L, kdesc (s_mask si) S0 B M K L -> var (get _ (s_pos si) K) -> s_fam si @ L.

(** A sort's part, usable when the sort is active ([b]). *)
Definition part (si : sinfo n) (S0 : list bool) (B M : vec n) (b : bool) : Type := Is_true_s b -> body si S0 B M.

(** A morphism: a part for each sort, used only when it is active. *)
Fixpoint morphs (sig : list (sinfo n)) (S0 Sc : list bool) (B M : vec n) : Type :=
  match sig with
  | [] => unit
  | si :: sig => both (part si S0 B M (hd Sc)) (morphs sig S0 (tl Sc) B M)
  end.

Definition morph (sig : list (sinfo n)) (S0 : list bool) (B M : vec n) : Type := morphs sig S0 S0 B M.

Fixpoint msel (sig : list (sinfo n)) (g : nat) (S0 Sc : list bool) (B M : vec n) : Type :=
  match sig with
  | [] => unit
  | si :: sig => match g with 0 => part si S0 B M (hd Sc) | S g => msel sig g S0 (tl Sc) B M end
  end.

Fixpoint mget (sig : list (sinfo n)) (g : nat) {S0 Sc B M} : morphs sig S0 Sc B M -> msel sig g S0 Sc B M :=
  match sig with
  | [] => fun f => f
  | si :: sig => fun f => match g with 0 => first f | S g => mget sig g (second f) end
  end.

(** A variable of the sort of [si], in its own family: the morphism's
    image if the sort is active, else the variable. *)
Definition at_var_gen (si : sinfo n) {S0 B M} (fc : part si S0 B M (nthb (s_pos si) (restrS (s_mask si) n S0)))
    {K L} (x : kdesc (s_mask si) S0 B M K L)
    (c : forall K', var (get _ (s_pos si) K') -> s_fam si @ K') (v : var (get _ (s_pos si) K)) : s_fam si @ L :=
  match dsel _ (s_pos si) x with
  | is_act H => fc H K L x v
  | is_pas co => c L (co var v)
  end.

End Syn.

Notation at_var sig g f x c v := (at_var_gen _ (mget sig g f : part _ _ _ _ _) x c v).
