(** * Extension witnesses

    [ext N M K L]: "[K] and [L] are [N] and [M] under the same number of
    binders", the witness a Kleisli function carries for one sort as it
    goes under binders ([ext_under]), so it never does index arithmetic.
    The focused sort's part of a descent ([Sorts]) is one. *)

From Stdlib Require Import Arith Lia StrictProp.
From ShiftedNames.Core Require Import Label Var Adjustment Scoped Indexed.

(** ** Extension witnesses *)

Inductive ext (N M : nat) : nat -> nat -> Type :=
| ext_here : ext N M N M
| ext_under {K L} : ext N M K L -> ext N M (S K) (S L).

Arguments ext_here {N M}.
Arguments ext_under {N M K L} e.

(** The number of binders a witness stands for.  (Extraction makes the
    witness itself that number.) *)
Fixpoint ext_depth {N M K L} (e : ext N M K L) : nat :=
  match e with
  | ext_here => 0
  | ext_under e' => S (ext_depth e')
  end.

Lemma ext_depth_K {N M K L} (e : ext N M K L) : K = ext_depth e + N.
Proof. induction e; cbn; lia. Qed.

Lemma ext_depth_L {N M K L} (e : ext N M K L) : L = ext_depth e + M.
Proof. induction e; cbn; lia. Qed.

(** Moving the base under one more binder, and back. *)
Fixpoint ext_shift {N M K L} (e : ext N M K L) : ext (S N) (S M) (S K) (S L) :=
  match e with
  | ext_here => ext_here
  | ext_under e' => ext_under (ext_shift e')
  end.

Fixpoint ext_unshift {N M K L} (e : ext (S N) (S M) K L) : ext N M K L :=
  match e with
  | ext_here => ext_under ext_here
  | ext_under e' => ext_under (ext_unshift e')
  end.

Lemma ext_unshift_shift {N M K L} (e : ext N M K L) : ext_unshift (ext_shift e) = ext_under e.
Proof. induction e; cbn; [reflexivity|rewrite IHe; reflexivity]. Qed.

(** Composing witnesses: [N ⇝ K] then [K ⇝ K']. *)
Fixpoint ext_app {N M K L K' L'} (e1 : ext N M K L) (e2 : ext K L K' L') : ext N M K' L' :=
  match e2 in ext _ _ K0 L0 return ext N M K0 L0 with
  | ext_here => e1
  | ext_under e2' => ext_under (ext_app e1 e2')
  end.

Lemma ext_depth_app {N M K L K' L'} (e1 : ext N M K L) (e2 : ext K L K' L') :
  ext_depth (ext_app e1 e2) = ext_depth e2 + ext_depth e1.
Proof. induction e2; cbn; [reflexivity|rewrite IHe2; reflexivity]. Qed.

Lemma ext_depth_shift {N M K L} (e : ext N M K L) : ext_depth (ext_shift e) = ext_depth e.
Proof. induction e; cbn; [reflexivity|rewrite IHe; reflexivity]. Qed.

Lemma ext_app_shift {N M K L} (e : ext N M K L) :
  ext_app (ext_under ext_here) (ext_shift e) = ext_under e.
Proof. induction e; cbn; [reflexivity|rewrite IHe; reflexivity]. Qed.

(** Splitting a witness [N ⇝ P] through a middle base [M]. *)
Fixpoint ext_mid {N P K L} (M : nat) (e : ext N P K L) : nat :=
  match e with
  | ext_here => M
  | ext_under e' => S (ext_mid M e')
  end.

Fixpoint ext_left {N P K L} (M : nat) (e : ext N P K L) : ext N M K (ext_mid M e) :=
  match e as e0 in ext _ _ K0 L0 return ext N M K0 (ext_mid M e0) with
  | ext_here => ext_here
  | ext_under e' => ext_under (ext_left M e')
  end.

Fixpoint ext_right {N P K L} (M : nat) (e : ext N P K L) : ext M P (ext_mid M e) L :=
  match e as e0 in ext _ _ K0 L0 return ext M P (ext_mid M e0) L0 with
  | ext_here => ext_here
  | ext_under e' => ext_under (ext_right M e')
  end.

Lemma ext_depth_left {N P K L} M (e : ext N P K L) : ext_depth (ext_left M e) = ext_depth e.
Proof. induction e; cbn; [reflexivity|rewrite IHe; reflexivity]. Qed.

Lemma ext_depth_right {N P K L} M (e : ext N P K L) : ext_depth (ext_right M e) = ext_depth e.
Proof. induction e; cbn; [reflexivity|rewrite IHe; reflexivity]. Qed.

(** Variables move along a witness [N ⇝ N] unchanged. *)
Lemma ext_same_wf {N K L} (e : ext N N K L) v : wf_var K v = true -> wf_var L v = true.
Proof.
  pose proof (ext_depth_K e) as HK; pose proof (ext_depth_L e) as HL.
  assert (K = L) as -> by lia; auto.
Qed.

Definition ext_var {N K L} (e : ext N N K L) (v : var K) : var L :=
  mk_var (var_raw v) (Is_true_s_intro (ext_same_wf e _ (Is_true_s_elim (var_ok v)))).

Lemma ext_var_same {N K} (e : ext N N K K) (v : var K) : ext_var e v = v.
Proof. apply var_eq; reflexivity. Qed.
