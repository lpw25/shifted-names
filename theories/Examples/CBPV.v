(** * Call-by-push-value: mutually inductive families with one sort

    Values and computations are mutually inductive, with one sort of
    variable (value variables).  Values are that sort's family;
    computations are a family over the same sort (the mask keeping it),
    with values as their carrier.  The two Kleisli functions are mutually
    recursive, so their laws are proved together, by the combined
    induction scheme.  Substitution is [v [a]] on values and [c {{ a }}]
    on computations. *)

From Stdlib Require Import Arith List StrictProp.
From ShiftedNames.Core Require Import Label Var Adjustment Laws Scoped Indexed Syntax Sorts Subst Names SubstNames.

(** ** The syntax *)

Inductive val (N : nat) : Type :=
| vvar (v : var N)
| vunit
| vpair (a b : val N)
| vthunk (c : comp N)
with comp (N : nat) : Type :=
| cret (v : val N)
| cbind (c : comp N) (k : comp (S N))
| clam (c : comp (S N))
| capp (c : comp N) (v : val N)
| cforce (v : val N)
| csplit (v : val N) (c : comp (S (S N))).

Arguments vvar {N} v.
Arguments vunit {N}.
Arguments vpair {N} a b.
Arguments vthunk {N} c.
Arguments cret {N} v.
Arguments cbind {N} c k.
Arguments clam {N} c.
Arguments capp {N} c v.
Arguments cforce {N} v.
Arguments csplit {N} v c.

Scheme val_mut := Induction for val Sort Prop with comp_mut := Induction for comp Sort Prop.
Combined Scheme val_comp_mut from val_mut, comp_mut.

(** ** The user's two Kleisli functions, mutually recursive *)

Fixpoint kl_val {B M} (f : morph 0 0 val B M) {K L} (x : descent 0 0 B M K L) (v : val @ K) : val @ out K L :=
  match v with
  | vvar v => f K L x v
  | vunit => vunit
  | vpair a b => vpair (kl_val f x a) (kl_val f x b)
  | vthunk c => vthunk (kl_comp f x c)
  end
with kl_comp {B M} (f : morph 0 0 val B M) {K L} (x : descent 0 0 B M K L) (c : comp @ K) : comp @ out K L :=
  match c with
  | cret v => cret (kl_val f x v)
  | cbind c k => cbind (kl_comp f x c) (kl_comp f (under 0 x) k)
  | clam c => clam (kl_comp f (under 0 x) c)
  | capp c v => capp (kl_comp f x c) (kl_val f x v)
  | cforce v => cforce (kl_val f x v)
  | csplit v c => csplit (kl_val f x v) (kl_comp f (under 0 (under 0 x)) c)
  end.

(** ** Their laws, together *)

(** Computations are over the one sort, kept. *)
Definition all_sorts : mask := cons true nil.
#[export] Typeclasses Transparent all_sorts.

Definition vc_laws :
  sort_laws 0 0 val (fun K v => vvar v) (@kl_val)
  /\ fam_laws 0 0 all_sorts val (fun K v => vvar v) (@kl_val) comp (@kl_comp).
Proof. kleisli_induction with val_comp_mut. Defined.

(** ** The instances *)

#[export] Instance val_kl : SortKleisli 0 0 val := @kl_val.
#[export] Instance val_sy : SortSyntax 0 0 val := {| svar K v := vvar v; slaws := proj1 vc_laws; sweak := weak00 _ _ _ |}.
#[export] Instance comp_kl : FamKleisli 0 0 all_sorts val comp := @kl_comp.
#[export] Instance comp_sy : FamSyntax 0 0 all_sorts val comp := proj2 vc_laws.

(** ** Substitutions *)

Notation vsub N M := (adj val N M).

Declare Scope cbpv_scope.
Notation "v [ a ]" := ((sub0 (na := 0) (nb := 0) (F := val) ⟪[] | 0 | []⟫ _ _ (a : adj val _ _) v : val _))
  (at level 1, left associativity, only parsing) : cbpv_scope.
Notation "c {{ a }}" := ((fsub0 (aT := 0) (bT := 0) (s := all_sorts) (F := val) (T := comp) ⟪[] | 0 | []⟫ _ _ (a : adj val _ _) c : comp _))
  (at level 1, left associativity, only parsing) : cbpv_scope.
Open Scope cbpv_scope.
Notation "v [ a ]" := (skleisli _ _ (apply (na := 0) (nb := 0) (F := val) _ a) here v)
  (at level 1, left associativity, format "v [ a ]", only printing).
Notation "c {{ a }}" := (fkleisli (T := comp) _ _ (apply (na := 0) (nb := 0) (F := val) _ a) here c)
  (at level 1, left associativity, format "c {{ a }}", only printing).

(** ** [names] *)

Example sub_clam {N M} (a : vsub N M) (c : comp (S N)) :
  (clam c) {{ a }} = clam (c {{ lift a }}).
Proof. cbn; names; reflexivity. Qed.

Example sub_cbind {N M} (a : vsub N M) (c : comp N) (k : comp (S N)) :
  (cbind c k) {{ a }} = cbind (c {{ a }}) (k {{ lift a }}).
Proof. cbn; names; reflexivity. Qed.

Example sub_csplit {N M} (a : vsub N M) (v : val N) (c : comp (S (S N))) :
  (csplit v c) {{ a }} = csplit (v [a]) (c {{ lift (lift a) }}).
Proof. cbn; names; reflexivity. Qed.

Example sub_vthunk {N M} (a : vsub N M) (c : comp N) :
  (vthunk c) [a] = vthunk (c {{ a }}).
Proof. cbn; names; reflexivity. Qed.

Example csub_fuse {N M P} (a : vsub M P) (b : vsub N M) (c : comp N) :
  c {{ b }} {{ a }} = c {{ b ⨾ a }}.
Proof. names; reflexivity. Qed.

Theorem copen_close {N} x (c : comp N) : c {{ ⟦ x \ · ⟧ }} {{ ⟦ · \ x ⟧ }} = c.
Proof. names; reflexivity. Qed.

Theorem cinst_subst_lift {N M} (v : val M) (a : vsub N M) (c : comp (S N)) :
  c {{ lift a }} {{ ⟦ · := v ⟧ }} = c {{ ⟦ · := v | a ⟧ }}.
Proof. names; reflexivity. Qed.

(** Payloads are values, substituted as values. *)
Example csub_mat x y (v w : val 0) (s : vsub 0 0) (c : comp 0) :
  c {{ ⟦ x := v ⟧ }} {{ ⟦ y := w ⟧ }} {{ s }} = c {{ ⟦ x := (v [⟦ y := w ⟧ ⨾ s]); y := (w [s]) | s ⟧ }}.
Proof. names; reflexivity. Qed.

(** A value variable substituted, inside a computation. *)
Example sub_cret_var x (v : val 0) :
  (cret (vvar (fvar x 0))) {{ ⟦ x := v ⟧ }} = cret v.
Proof. cbn; names; reflexivity. Qed.
