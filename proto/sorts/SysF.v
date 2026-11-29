(** * Prototype: System F's terms, weakened along type binders

    Substituting terms, a payload under type binders has its types
    shifted, by the user's [kl_tmty]: the weakening is built from it
    ([weak_left1]), given the commuting law of [kl_tmty] and [kl_tm],
    proved by [commute_proof].
    Build with
      rocq compile -R theories ShiftedNames -Q proto/sorts Proto proto/sorts/Focus.v
      rocq compile -R theories ShiftedNames -Q proto/sorts Proto proto/sorts/MSubst.v
      rocq compile -R theories ShiftedNames -Q proto/sorts Proto proto/sorts/Weak.v
      rocq compile -R theories ShiftedNames -Q proto/sorts Proto proto/sorts/SysF.v *)

From Stdlib Require Import Arith Lia StrictProp.
From ShiftedNames.Core Require Import Strict Label Var Scoped Indexed.
From Proto Require Import Focus MSubst Commute Weak.

(** Types past terms: the one commuting law of the pair. *)
#[export] Instance tm_commute : Commute (fun K v => (tmvar v : tm @ K)).
Proof. commute_instance. Qed.

(** Term substitution: its weakening is part of its class. *)
#[export] Instance tm_sy : SortSyntax 1 0 tm :=
  {| svar K v := tmvar v; slaws := tm_laws; sweak := weak_left1 (fun K v => (tmvar v : tm @ K)) |}.

(** ** Checks *)

(** The substitution law [names] uses, for terms at [G] type variables. *)
Definition tm_law (G : nat) := subst_law (na := 1) (nb := 0) (F := tm) ⟪[G] | 0 | []⟫.

Definition subst_tm {G N M} (ad : adj (fun K => tm G K) N M) (t : tm G N) : tm G M :=
  kl_tm (apply (na := 1) (nb := 0) (F := tm) ⟪[G] | 0 | []⟫ ad) here t.

From Stdlib Require Import String.
Open Scope string_scope.

(** A named variable under a type binder: the payload's free type
    variable is shifted past it, by computation. *)
Example named_under_tlam :
  subst_tm ⟦ "x" := (lam (tyvar bvar0) (tmvar bvar0) : tm 1 0) ⟧ (tlam (tmvar (fvar "x" 0)) : tm 1 0)
  = tlam (lam (tyvar (@mk_var 2 (mk_rvar None 1) stt)) (tmvar bvar0)).
Proof. reflexivity. Qed.
