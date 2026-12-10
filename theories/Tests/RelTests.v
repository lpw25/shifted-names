(** * [names] on relation goals

    Closed from hypotheses weakened past the target's new entries, from
    the identity, split over the source's entries, an entry closed by a
    hypothesis, the kit's variable rule, or a relation at its variable;
    goals that do not follow are left. *)
From Stdlib Require Import String.
From ShiftedNames.Core Require Import Label Var Adjustment Indexed Syntax Names Context Single SingleSubst SingleNames.
From ShiftedNames.Examples Require Import Lambda.
Open Scope string_scope.

Section T.
Context {V : Type} (P Q : ctx V -> tm 0 -> V -> Prop) {KP : Kit P}.

(** Under a binder. *)
Goal forall Γ Δ (σ : sub 0 0) x A, σ ∷ Γ ⇒[P] Δ -> ⟦ x | R \ x | R[σ] ⟧ ∷ Γ & x ~ A ⇒[P] (Δ & x ~ A)%ctx.
Proof. intros. names. Qed.

Goal forall Γ Δ (σ : sub 0 0) x y A, σ ∷ Γ ⇒[P] Δ -> ⟦ x | R \ y | R[σ] ⟧ ∷ Γ & x ~ A ⇒[P] (Δ & y ~ A)%ctx.
Proof. intros. names. Qed.

(** Weakening the target, twice. *)
Goal forall Γ Δ (σ : sub 0 0) y z B C, σ ∷ Γ ⇒[P] Δ -> σ ⨾ ⟦ \ y as _ ⟧ ⨾ ⟦ \ z as _ ⟧ ∷ Γ ⇒[P] (Δ & y ~ B & z ~ C)%ctx.
Proof. intros. names. Qed.

(** The identity, weakened, and a renaming. *)
Goal forall (Γ : ctx V) y B, ⟦ \ y as _ ⟧ ∷ Γ ⇒[P] (Γ & y ~ B)%ctx.
Proof. intros. names. Qed.

Goal forall (Γ : ctx V) x y B, ⟦ x \ y ⟧ ∷ Γ & x ~ B ⇒[P] (Γ & y ~ B)%ctx.
Proof. intros. names. Qed.

(** A singleton: the term's goal is a hypothesis. *)
Goal forall (Γ : ctx V) x (u : tm 0) A, P Γ u A -> ⟦ x := u ⟧ ∷ Γ & x ~ A ⇒[P] Γ.
Proof. intros. names. Qed.

(** An entry from a relation at its variable. *)
Goal forall Γ Δ (σ : sub 0 0) x A, σ ∷ Γ & x ~ A ⇒[P] Δ -> σ ∷ ∅ & x ~ A ⇒[P] Δ.
Proof. intros. names. Qed.

(** Without a kit: hypotheses as they are, the variable case left. *)
Goal forall Γ Δ (σ : sub 0 0), σ ∷ Γ ⇒[Q] Δ -> σ ∷ Γ ⇒[Q] Δ.
Proof. intros. names. Qed.

Goal forall (Γ : ctx V), ⟦⟧ ∷ Γ ⇒[Q] Γ.
Proof.
  intros. names.
  lazymatch goal with |- forall v A, _ -> Q Γ _ A => idtac end.
Abort.

(** What does not follow is left. *)
Goal forall Γ Δ (σ : sub 0 0) x y A, σ ∷ Γ ⇒[P] Δ -> ⟦ x | R \ y | R[σ] ⟧ ∷ Γ & x ~ A ⇒[P] (Δ & x ~ A)%ctx.
Proof.
  intros. names.
  lazymatch goal with |- P (Δ & x ~ A)%ctx _ A => idtac end.
Abort.

Goal forall (Γ : ctx V) x (u : tm 0) A, ⟦ x := u ⟧ ∷ Γ & x ~ A ⇒[P] Γ.
Proof. intros. names. lazymatch goal with |- P Γ u A => idtac end. Abort.

End T.

(** The renaming judgement's kit is the library's. *)
Goal forall (Γ Δ : ctx nat) (σ : sub 0 0) x A, σ ∷ Γ ⇒[ren] Δ -> ⟦ x | R \ x | R[σ] ⟧ ∷ Γ & x ~ A ⇒[ren] (Δ & x ~ A)%ctx.
Proof. intros. names. Qed.
