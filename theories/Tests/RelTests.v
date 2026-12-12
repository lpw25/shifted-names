(** * [names] on relation goals

    Rewritten, not solved: split over the source's entries and empty
    bindings, an entry at a variable of the target and the identity gone
    by the kit's variable rule, empty bindings the target adds gone by
    the kit, and, but for [names_equiv], binders and entries the target
    adds; what is left is closed by [assumption]. *)
From Stdlib Require Import String.
From ShiftedNames.Core Require Import Label Var Adjustment Indexed Syntax Names Context Single SingleSubst SingleNames NamesTac Renaming.
From ShiftedNames.Examples Require Import Lambda.
Open Scope string_scope.

Section T.
Context {V : Type} (P Q : ctx V -> tm 0 -> V -> Prop) {KP : Kit P}.

(** Under a binder: the relation below it. *)
Goal forall Γ Δ (σ : sub 0 0) x A, σ ∷ Γ ⇒[P] Δ -> ⟦ x | R \ x | R[σ] ⟧ ∷ Γ & x ~ A ⇒[P] (Δ & x ~ A)%ctx.
Proof. intros. names. lazymatch goal with |- σ ∷ Γ ⇒[P] Δ => assumption end. Qed.

Goal forall Γ Δ (σ : sub 0 0) x y A, σ ∷ Γ ⇒[P] Δ -> ⟦ x | R \ y | R[σ] ⟧ ∷ Γ & x ~ A ⇒[P] (Δ & y ~ A)%ctx.
Proof. intros. names. assumption. Qed.

(** Past weakenings of the target, twice. *)
Goal forall Γ Δ (σ : sub 0 0) y z B C, σ ∷ Γ ⇒[P] Δ -> σ ⨾ ⟦ \ y as _ ⟧ ⨾ ⟦ \ z as _ ⟧ ∷ Γ ⇒[P] (Δ & y ~ B & z ~ C)%ctx.
Proof. intros. names. lazymatch goal with |- σ ∷ Γ ⇒[P] Δ => assumption end. Qed.

(** The weakenings in another order than the target's entries: put in
    its order (labels known, so that the pass shows they commute). *)
Goal forall Γ Δ (σ : sub 0 0) B C, σ ∷ Γ ⇒[P] Δ -> σ ⨾ ⟦ \ "a" as _ ⟧ ⨾ ⟦ \ "b" as _ ⟧ ∷ Γ ⇒[P] (Δ & "b" ~ B & "a" ~ C)%ctx.
Proof. intros. names. lazymatch goal with |- σ ∷ Γ ⇒[P] Δ => assumption end. Qed.

(** The identity, weakened, and a renaming: gone. *)
Goal forall (Γ : ctx V) y B, ⟦ \ y as _ ⟧ ∷ Γ ⇒[P] (Γ & y ~ B)%ctx.
Proof. intros. names. Qed.

Goal forall (Γ : ctx V) x y B, ⟦ x \ y ⟧ ∷ Γ & x ~ B ⇒[P] (Γ & y ~ B)%ctx.
Proof. intros. names. Qed.

(** A singleton: the term's goal. *)
Goal forall (Γ : ctx V) x (u : tm 0) A, ⟦ x := u ⟧ ∷ Γ & x ~ A ⇒[P] Γ.
Proof. intros. names. lazymatch goal with |- P Γ u A => idtac end. Abort.

(** An entry is left as it is. *)
Goal forall Γ Δ (σ : sub 0 0) x A, σ ∷ Γ & x ~ A ⇒[P] Δ -> σ ∷ ∅ & x ~ A ⇒[P] Δ.
Proof. intros. names. lazymatch goal with |- P Δ _ A => idtac end. Abort.

(** Without a kit: the relation as it is, the identity's variable case. *)
Goal forall Γ Δ (σ : sub 0 0), σ ∷ Γ ⇒[Q] Δ -> σ ∷ Γ ⇒[Q] Δ.
Proof. intros. names. assumption. Qed.

Goal forall (Γ : ctx V), ⟦⟧ ∷ Γ ⇒[Q] Γ.
Proof.
  intros. names.
  lazymatch goal with |- forall v A, _ -> Q Γ _ A => idtac end.
Abort.

Goal forall Γ Δ (σ : sub 0 0) x A, σ ∷ Γ ⇒[Q] Δ -> ⟦ x | R \ x | R[σ] ⟧ ∷ Γ & x ~ A ⇒[Q] (Δ & x ~ A)%ctx.
Proof. intros. names. lazymatch goal with |- Q _ _ A => idtac end. Abort.

(** Not under a binder whose labels differ: split. *)
Goal forall Γ Δ (σ : sub 0 0) x y A, σ ∷ Γ ⇒[P] Δ -> ⟦ x | R \ y | R[σ] ⟧ ∷ Γ & x ~ A ⇒[P] (Δ & x ~ A)%ctx.
Proof.
  intros. names.
  lazymatch goal with |- P (Δ & x ~ A)%ctx _ A => idtac end.
Abort.

(** [names_equiv]: binders and weakenings kept, the entries split. *)
Goal forall Γ Δ (σ : sub 0 0) y z B C, σ ∷ Γ ⇒[P] Δ -> σ ⨾ ⟦ \ y as _ ⟧ ⨾ ⟦ \ z as _ ⟧ ∷ Γ ⇒[P] (Δ & y ~ B & z ~ C)%ctx.
Proof.
  intros. names_equiv.
  lazymatch goal with |- _ ∷ Γ ⇒[P] (Δ & y ~ B & z ~ C)%ctx => idtac end.
Abort.

Goal forall Γ Δ (σ : sub 0 0) x A, σ ∷ Γ ⇒[P] Δ -> ⟦ x | R \ x | R[σ] ⟧ ∷ Γ & x ~ A ⇒[P] (Δ & x ~ A)%ctx.
Proof.
  intros. names_equiv.
  lazymatch goal with |- _ ∷ Γ ⇒[P] (Δ & x ~ A)%ctx => idtac end.
Abort.

(** Empty bindings.  Past one the target adds: an equivalence, so
    [names_equiv] takes it too. *)
Goal forall (Γ : ctx V) y, ⟦ \ y as _ ⟧ ∷ Γ ⇒[P] (Γ & y)%ctx.
Proof. intros. names_equiv. Qed.

Goal forall Γ Δ (σ : sub 0 0) y z, σ ∷ Γ ⇒[P] Δ -> σ ⨾ ⟦ \ y as _ ⟧ ⨾ ⟦ \ z as _ ⟧ ∷ Γ ⇒[P] (Δ & y & z)%ctx.
Proof. intros. names_equiv. lazymatch goal with |- σ ∷ Γ ⇒[P] Δ => assumption end. Qed.

(** Past an entry: its value forgotten, which [names_equiv] does not
    do; then past the empty binding. *)
Goal forall Γ Δ (σ : sub 0 0) y z B, σ ∷ Γ ⇒[P] Δ -> σ ⨾ ⟦ \ y as _ ⟧ ⨾ ⟦ \ z as _ ⟧ ∷ Γ ⇒[P] (Δ & y ~ B & z)%ctx.
Proof.
  intros. names_equiv.
  lazymatch goal with |- _ ∷ Γ ⇒[P] (Δ & y ~ B)%ctx => idtac end.
  names. assumption.
Qed.

(** In the source: nothing to relate. *)
Goal forall (Γ : ctx V) x, ⟦⟧ ∷ Γ & x ⇒[P] (Γ & x)%ctx.
Proof. intros. names_equiv. Qed.

Goal forall Γ Δ (σ : sub 0 0) x y, σ ∷ Γ ⇒[P] Δ -> ⟦ x | R \ y | R[σ] ⟧ ∷ Γ & x ⇒[P] (Δ & y)%ctx.
Proof. intros. names_equiv. lazymatch goal with |- σ ∷ Γ ⇒[P] Δ => assumption end. Qed.

End T.

(** The renaming judgement's kit is the library's. *)
Goal forall (Γ Δ : ctx nat) (σ : sub 0 0) x A, σ ∷ Γ ⇒[is_var] Δ -> ⟦ x | R \ x | R[σ] ⟧ ∷ Γ & x ~ A ⇒[is_var] (Δ & x ~ A)%ctx.
Proof. intros. names. assumption. Qed.
