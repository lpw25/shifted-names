(** * A family's sorts, reversed

    A family over sorts [s0 … sn] is, read the other way, a family over
    [sn … s0]: its zippers swap their two sides ([zswap]), its descents
    likewise ([sswap]), and at any given number of sorts it is the same
    type ([mirror F @ K] is [F @ zswap K] by computation).  So whatever
    the library knows for other sorts on one side of a family, it knows
    for the other side: the mirror's Kleisli functions, laws and
    weakening are the family's, read through [zswap], found by search at
    the user's sorts (where the vectors are written out; a vector of no
    sorts is a [unit], which has no eta, so the laws are stated after
    taking the zippers and witnesses apart).

    The user states a pair's law with the second sort on the left of the
    first as the law on the mirror ([Commute q (mirror F) tv]); the
    weakenings with other sorts to the right ([weakening 0 b]) are the
    mirrors' ([weak10], [weak20]). *)

From Stdlib Require Import Arith List StrictProp.
From ShiftedNames.Core Require Import Label Var Adjustment Scoped Indexed Sorts Subst PMap Pair Weak.

(** ** Vectors and families reversed *)

Fixpoint vsnoc (n : nat) : vec n -> nat -> vec (S n) :=
  match n with 0 => fun _ x => pair x tt | S n => fun v x => pair (first v) (vsnoc n (second v) x) end.

Fixpoint vrev (n : nat) : vec n -> vec n :=
  match n with 0 => fun v => v | S n => fun v => vsnoc n (vrev n (second v)) (first v) end.

Fixpoint curry (n : nat) : (vec n -> Type) -> arity n :=
  match n with 0 => fun G => G tt | S n => fun G x => curry n (fun v => G (pair x v)) end.

(** The family with its sorts the other way. *)
Definition mirror {n} (F : arity n) : arity n := curry n (fun v => uncurry n F (vrev n v)).
Arguments mirror {n} & F.

Definition zswap {a b} (z : scopes a b) : scopes b a := pair (zright z) (pair (focus z) (zleft z)).

Definition sswap {a b B M K L} (x : step a b B M K L) : step b a (zswap B) M (zswap K) L :=
  pair (second (second x)) (pair (first (second x)) (first x)).

(** A mask over [n] sorts, written out and reversed. *)
Fixpoint mask_full (n : nat) (s : mask) : mask :=
  match n with 0 => nil | S n => hd false s :: mask_full n (tl s) end.
Definition mask_rev (n : nat) (s : mask) : mask := List.rev (mask_full n s).

Lemma vall_intro n (Q : vec n -> Prop) : (forall v, Q v) -> vall n Q.
Proof.
  revert Q; induction n as [|n IH]; cbn; intros Q H; [exact (H tt)|].
  intros k; apply IH; intros v; exact (H (pair k v)).
Qed.

Lemma sall_intro {a b} (Q : scopes a b -> Prop) : (forall z, Q z) -> sall Q.
Proof. intros H; apply vall_intro; intros l k; apply vall_intro; intros r; exact (H (pair l (pair k r))). Qed.

(** Zippers and witnesses taken apart, at the user's sorts. *)
Ltac flat_all :=
  repeat match goal with
  | w : unit |- _ => destruct w
  | w : wit 0 _ _ _ _ |- _ => destruct w
  | w : wit (S _) _ _ _ _ |- _ => destruct w as [? w]
  | w : step _ _ _ _ _ _ |- _ => destruct w as [? [? ?]]
  | z : scopes _ _ |- _ => destruct z as [? [? ?]]
  | v : vec 0 |- _ => destruct v
  | v : vec (S _) |- _ => destruct v as [? v]
  end.

(** ** The mirror's Kleisli functions and laws

    Each built by a hint, given its class's type by a constant (an
    instance's type must be its class, syntactically). *)

Definition as_skl {a b F} (k : sort_kl a b F) : SortKleisli a b F := k.
Definition as_fkl {aT bT s F T} (k : fam_kl_in aT bT s F T) : FamKleisli aT bT s F T := k.
Definition as_fsy {aT bT s F kp sy T kt} (H : fam_laws aT bT s F (@svar _ _ F kp sy) kp T kt) : @FamSyntax aT bT s F kp sy T kt := H.

Ltac mirror_skl :=
  lazymatch goal with |- @SortKleisli ?b ?a (@mirror _ ?F) =>
    let kp := constr:(_ : SortKleisli a b F) in
    exact (@as_skl b a (mirror F) (fun B M f K L x t =>
             @skleisli a b F kp (zswap B) M (fun K0 L0 x0 v => f (zswap K0) L0 (sswap x0) v) (zswap K) L (sswap x) t))
  end.

(** A law record of the family, read on the mirror. *)
Ltac mirror_sort_laws H :=
  constructor;
  [ intros B M f K L x v;
    abstract exact (s_var _ _ _ _ _ H (zswap B) M (fun K0 L0 x0 v0 => f (zswap K0) L0 (sswap x0) v0) (zswap K) L (sswap x) v)
  | intros B M f g E; apply sall_intro; intros K t L x;
    pose proof (sall_elim _ (s_ext _ _ _ _ _ H (zswap B) M (fun K0 L0 x0 v0 => f (zswap K0) L0 (sswap x0) v0)
                  (fun K0 L0 x0 v0 => g (zswap K0) L0 (sswap x0) v0) (fun K0 L0 x0 v0 => E (zswap K0) L0 (sswap x0) v0))
                  (zswap K) t L (sswap x)) as E'; abstract (first [ assumption | flat_all; assumption ])
  | intros B M f K1 L1 x1; apply sall_intro; intros K t L x;
    pose proof (sall_elim _ (s_rebase _ _ _ _ _ H (zswap B) M (fun K0 L0 x0 v0 => f (zswap K0) L0 (sswap x0) v0)
                  (zswap K1) L1 (sswap x1)) (zswap K) t L (sswap x)) as E'; abstract (first [ assumption | flat_all; assumption ])
  | intros B; apply sall_intro; intros K t x;
    pose proof (sall_elim _ (s_unit _ _ _ _ _ H (zswap B)) (zswap K) t (sswap x)) as E'; abstract (first [ assumption | flat_all; assumption ])
  | intros B M Mi g f; apply sall_intro; intros K t L x;
    pose proof (sall_elim _ (s_assoc _ _ _ _ _ H (zswap B) M Mi (fun K0 L0 x0 v0 => g (zswap K0) L0 (sswap x0) v0)
                  (fun K0 L0 x0 v0 => f (zswap K0) L0 (sswap x0) v0)) (zswap K) t L (sswap x)) as E'; abstract (first [ assumption | flat_all; assumption ]) ].

(** A weakening of the family, read on the mirror (or back). *)
Ltac mirror_weak w0 :=
  let w := fresh "w" in
  pose (w := w0);
  refine {| wks Kl Kl' Kr Kr' wl wr k u := @wks _ _ _ _ _ w Kr Kr' Kl Kl' wr wl k u |};
  [ intros Kl Kr k u; pose proof (wks_here w Kr Kl k u) as E; abstract (first [ assumption | flat_all; assumption ])
  | intros Kl Kl' Kl'' Kr Kr' Kr'' wl1 wl2 wr1 wr2 k u; pose proof (wks_app w wr1 wr2 wl1 wl2 k u) as E; abstract (first [ assumption | flat_all; assumption ])
  | intros Kl Kl' Kr Kr' wl wr k v; pose proof (wks_var w wr wl k v) as E; abstract (first [ assumption | flat_all; assumption ])
  | intros Kl Kl' Kr Kr' wl wr k l h T; pose proof (wks_kleisli w Kr Kr' Kl Kl' wr wl k l h T) as E; abstract (first [ assumption | flat_all; assumption ]) ].

Ltac mirror_ssy :=
  lazymatch goal with |- @SortSyntax ?b ?a (@mirror ?n ?F) ?kp' =>
    let sy := constr:(_ : SortSyntax a b F) in
    let tv' := eval cbv beta in (fun K v => @svar a b F _ sy (zswap K) v) in
    exact (@Build_SortSyntax b a (@mirror n F) kp' tv'
             ltac:(mirror_sort_laws (@slaws a b F _ sy))
             ltac:(first [ exact _ | mirror_weak (@sweak a b F _ sy) ]))
  end.

(** A family function of the family, read on the mirror: its carrier
    mirrored too when it has sorts other than its focus. *)
Ltac mirror_fkl :=
  lazymatch goal with |- @FamKleisli ?aT' ?bT' ?s' ?C' (@mirror ?n ?T) =>
    let kt := constr:(_ : FamKleisli bT' aT' _ _ T) in
    lazymatch type of kt with FamKleisli _ _ ?s ?C _ =>
      let sr := eval compute in (mask_rev n s) in
      unify s' sr;
      let others := eval compute in (lkept s bT' + rkept s bT' aT') in
      lazymatch others with
      | 0 => unify C' C;
             exact (@as_fkl aT' bT' sr C (mirror T) (fun B M f K L x t => @fkleisli bT' aT' s C T kt (zswap B) M f (zswap K) L (sswap x) t))
      | _ => let nC := eval compute in (S others) in
             unify C' (@mirror nC C);
             exact (@as_fkl aT' bT' sr (@mirror nC C) (mirror T) (fun B M f K L x t => @fkleisli bT' aT' s C T kt (zswap B) M
                                           (fun K0 L0 x0 v => f (zswap K0) L0 (sswap x0) v) (zswap K) L (sswap x) t))
      end
    end
  end.

Ltac mirror_fam_laws H :=
  constructor;
  [ intros B M f g E; apply sall_intro; intros K t L x;
    first [ pose proof (sall_elim _ (f_ext _ _ _ _ _ _ _ _ H (zswap B) M f g E) (zswap K) t L (sswap x)) as E'
          | pose proof (sall_elim _ (f_ext _ _ _ _ _ _ _ _ H (zswap B) M (fun K0 L0 x0 v0 => f (zswap K0) L0 (sswap x0) v0)
                          (fun K0 L0 x0 v0 => g (zswap K0) L0 (sswap x0) v0) (fun K0 L0 x0 v0 => E (zswap K0) L0 (sswap x0) v0))
                          (zswap K) t L (sswap x)) as E' ];
    abstract (first [ assumption | flat_all; assumption ])
  | intros B M f K1 L1 x1; apply sall_intro; intros K t L x;
    first [ pose proof (sall_elim _ (f_rebase _ _ _ _ _ _ _ _ H (zswap B) M f (zswap K1) L1 (sswap x1)) (zswap K) t L (sswap x)) as E'
          | pose proof (sall_elim _ (f_rebase _ _ _ _ _ _ _ _ H (zswap B) M (fun K0 L0 x0 v0 => f (zswap K0) L0 (sswap x0) v0)
                          (zswap K1) L1 (sswap x1)) (zswap K) t L (sswap x)) as E' ];
    abstract (first [ assumption | flat_all; assumption ])
  | intros B; apply sall_intro; intros K t x;
    pose proof (sall_elim _ (f_unit _ _ _ _ _ _ _ _ H (zswap B)) (zswap K) t (sswap x)) as E'; abstract (first [ assumption | flat_all; assumption ])
  | intros B M Mi g f; apply sall_intro; intros K t L x;
    first [ pose proof (sall_elim _ (f_assoc _ _ _ _ _ _ _ _ H (zswap B) M Mi g f) (zswap K) t L (sswap x)) as E'
          | pose proof (sall_elim _ (f_assoc _ _ _ _ _ _ _ _ H (zswap B) M Mi (fun K0 L0 x0 v0 => g (zswap K0) L0 (sswap x0) v0)
                          (fun K0 L0 x0 v0 => f (zswap K0) L0 (sswap x0) v0)) (zswap K) t L (sswap x)) as E' ];
    abstract (first [ assumption | flat_all; assumption ]) ].

Ltac mirror_fsy :=
  lazymatch goal with |- @FamSyntax ?aT' ?bT' ?s' ?C' ?kc ?sc (@mirror ?n ?T) ?kt' =>
    let kt := constr:(_ : FamKleisli bT' aT' _ _ T) in
    lazymatch type of kt with FamKleisli _ _ ?s ?C _ =>
      let fx := constr:(_ : FamSyntax bT' aT' s C T) in
      apply as_fsy; mirror_fam_laws fx
    end
  end.

#[export] Hint Extern 2 (SortKleisli _ _ (mirror _)) => mirror_skl : typeclass_instances.
#[export] Hint Extern 2 (SortSyntax _ _ (mirror _)) => mirror_ssy : typeclass_instances.
#[export] Hint Extern 2 (FamKleisli _ _ _ _ (mirror _)) => mirror_fkl : typeclass_instances.
#[export] Hint Extern 2 (FamSyntax _ _ _ _ (mirror _)) => mirror_fsy : typeclass_instances.

(** ** Other sorts to the right: the mirror's weakening *)

Ltac weak_right :=
  lazymatch goal with |- @weakening ?a ?b ?F ?tv ?kp =>
    lazymatch F with mirror _ => fail | _ => idtac end;
    let tv' := eval cbv beta in (fun K v => tv (zswap K) v) in
    let kp' := constr:(_ : SortKleisli b a (mirror F)) in
    let w := constr:(_ : weakening b a (mirror F) tv' kp') in
    transparent_abstract (mirror_weak w)
  end.

#[export] Hint Extern 3 (weakening 0 (S _) _ _ _) => weak_right : typeclass_instances.
