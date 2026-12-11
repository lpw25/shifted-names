(** * Chains of relation steps as data

    [names] takes a relation goal [R σ Γ Δ] through many binders and
    weakenings at once: each level is a step lemma (under a binder, past
    an entry, past an empty binding).  Built as one term, the steps name
    the adjustments and contexts between them, which the kernel would
    type again at each level; bound by [let]s, the kernel substitutes
    each into the type of what follows, which grows by a level each
    time.  Here the steps are data, a list, and one lemma
    ([chain_sound]) gives the relation at the adjustment and contexts
    the list computes ([ch_s], [ch_g], [ch_d]).  The proof is linear in
    the number of steps as a tree, not only as a graph (no step repeats
    what is below it), and so is the kernel's check of it against the
    goal, which unfolds the functions one step at a time.

    The step lemmas, and the forms each step builds, are parameters,
    each read off its lemma's statement.  A binder's equation between
    the entries is carried by its step, so it must not mention the
    adjustment. *)

From Stdlib Require Import List.
From ShiftedNames.Core Require Import Label.
Import ListNotations.

Inductive cstep {V : Type} (E : V -> V -> Prop) : Type :=
| SLift (x y : label) (A B : V) (e : E A B)
| SPeel (y : label) (B : V)
| SSkip (y : label).

Arguments SLift {V E} x y A B e.
Arguments SPeel {V E} y B.
Arguments SSkip {V E} y.

Section Chain.

Context {Ad C V : Type} (Rel : Ad -> C -> C -> Prop) (E : V -> V -> Prop).

(** Under a binder [x] to [y], entries [A] and [B]. *)
Context (Ls : Ad -> label -> label -> Ad) (Lg : C -> label -> V -> C) (Ld : C -> label -> V -> C)
  (Hl : forall s g d x y A B, E A B -> Rel s g d -> Rel (Ls s x y) (Lg g x A) (Ld d y B)).

(** Past an entry [y] of the target. *)
Context (Ws : Ad -> label -> Ad) (Wd : C -> label -> V -> C)
  (Hw : forall s g d y B, Rel s g d -> Rel (Ws s y) g (Wd d y B)).

(** Past an empty binding of the target. *)
Context (Ks : Ad -> label -> Ad) (Kd : C -> label -> C)
  (Hk : forall s g d y, Rel s g d -> Rel (Ks s y) g (Kd d y)).

(** The list is outermost first. *)
Fixpoint ch_s (l : list (cstep E)) (s0 : Ad) : Ad :=
  match l with
  | [] => s0
  | SLift x y _ _ _ :: l => Ls (ch_s l s0) x y
  | SPeel y _ :: l => Ws (ch_s l s0) y
  | SSkip y :: l => Ks (ch_s l s0) y
  end.

Fixpoint ch_g (l : list (cstep E)) (g0 : C) : C :=
  match l with
  | [] => g0
  | SLift x _ A _ _ :: l => Lg (ch_g l g0) x A
  | _ :: l => ch_g l g0
  end.

Fixpoint ch_d (l : list (cstep E)) (d0 : C) : C :=
  match l with
  | [] => d0
  | SLift _ y _ B _ :: l => Ld (ch_d l d0) y B
  | SPeel y B :: l => Wd (ch_d l d0) y B
  | SSkip y :: l => Kd (ch_d l d0) y
  end.

Theorem chain_sound l s0 g0 d0 : Rel s0 g0 d0 -> Rel (ch_s l s0) (ch_g l g0) (ch_d l d0).
Proof.
  intros H; induction l as [|st l IH]; [exact H|].
  destruct st as [x y A B e|y B|y]; cbn [ch_s ch_g ch_d].
  - exact (Hl _ _ _ _ _ _ _ e IH).
  - exact (Hw _ _ _ _ _ IH).
  - exact (Hk _ _ _ _ IH).
Qed.

End Chain.

(** The kernel compares the goal's forms with what these compute: they
    are unfolded first. *)
Strategy expand [ch_s ch_g ch_d].
