(** * Indexed adjustments: the public layer

    [adj T N M] is an adjustment from [N] to [M] bound variables: an
    adjustment with an SProp proof that it is scoped.  Equality is Leibniz,
    and two scoped adjustments are equal exactly when they agree on the
    variables in scope ([extensionality]).

    Users write and see adjustments as context forms (see "Context forms"
    below), composed with [∘]; [⟦⟧] is the identity.  [lift σ] and
    [lift_free x σ] are abbreviations for [⟦ · | σ ⟧] and [⟦ x | σ ⟧].  Bound
    and named labels have separate syntax ([·] and a [label]), so users
    never see [option label]. *)

From Stdlib Require Import Arith List Lia Bool StrictProp String.
From ShiftedNames.Core Require Import Label Var Adjustment Laws Scoped.
From Ltac2 Require Ltac2.


(** Primitive, so a variable is its raw variable and proof by
    computation; with the proof in [SProp], two variables with the same
    raw variable are convertible (renaming within the same scope is the
    identity by computation). *)
Set Primitive Projections.
Record var (M : nat) : Type :=
  mk_var { var_raw : rvar; var_ok : Is_true_s (wf_var M var_raw) }.
Unset Primitive Projections.

Arguments mk_var {M} _ _.
Arguments var_raw {M} _.
Arguments var_ok {M} _.

Lemma var_eq {M} (v w : var M) : var_raw v = var_raw w -> v = w.
Proof. destruct v, w; cbn; intros ->; reflexivity. Qed.

(** The [i]-th bound variable, and the free name [x₍ᵢ₎]. *)
Definition bvar {M} (i : nat) (H : Is_true_s (Nat.ltb i M)) : var M := @mk_var M (mk_rvar None i) H.
Definition bvar0 {M} : var (S M) := @mk_var (S M) (mk_rvar None 0) stt.
Definition fvar {M} (x : label) (i : nat) : var M := @mk_var M (mk_rvar (Some x) i) stt.

(** *** Notation for variables

    A named variable prints as its label with its index as a superscript:
    [x] for [x₀] (a label is coerced to its first variable), [x¹] to [x⁹],
    and [x ^ n] otherwise.  Bound variables are [·], [·¹], ..., [· ^ n]. *)

(** The scope of a bound variable is taken from where it is used, before
    its proof of being in scope is checked. *)
Arguments bvar {M} & i H.

Definition lvar {M} (x : label) : var M := fvar x 0.
Coercion lvar : label >-> var.

Declare Scope var_scope.
Delimit Scope var_scope with var.
Bind Scope var_scope with var.

Notation "x ¹" := (fvar x 1) (at level 1, format "x ¹") : var_scope.
Notation "'·' ¹" := (bvar 1 stt) (only parsing) : var_scope.
Notation "'·' ¹" := (bvar 1 _) (only printing, format "· ¹") : var_scope.
Notation "x ²" := (fvar x 2) (at level 1, format "x ²") : var_scope.
Notation "'·' ²" := (bvar 2 stt) (only parsing) : var_scope.
Notation "'·' ²" := (bvar 2 _) (only printing, format "· ²") : var_scope.
Notation "x ³" := (fvar x 3) (at level 1, format "x ³") : var_scope.
Notation "'·' ³" := (bvar 3 stt) (only parsing) : var_scope.
Notation "'·' ³" := (bvar 3 _) (only printing, format "· ³") : var_scope.
Notation "x ⁴" := (fvar x 4) (at level 1, format "x ⁴") : var_scope.
Notation "'·' ⁴" := (bvar 4 stt) (only parsing) : var_scope.
Notation "'·' ⁴" := (bvar 4 _) (only printing, format "· ⁴") : var_scope.
Notation "x ⁵" := (fvar x 5) (at level 1, format "x ⁵") : var_scope.
Notation "'·' ⁵" := (bvar 5 stt) (only parsing) : var_scope.
Notation "'·' ⁵" := (bvar 5 _) (only printing, format "· ⁵") : var_scope.
Notation "x ⁶" := (fvar x 6) (at level 1, format "x ⁶") : var_scope.
Notation "'·' ⁶" := (bvar 6 stt) (only parsing) : var_scope.
Notation "'·' ⁶" := (bvar 6 _) (only printing, format "· ⁶") : var_scope.
Notation "x ⁷" := (fvar x 7) (at level 1, format "x ⁷") : var_scope.
Notation "'·' ⁷" := (bvar 7 stt) (only parsing) : var_scope.
Notation "'·' ⁷" := (bvar 7 _) (only printing, format "· ⁷") : var_scope.
Notation "x ⁸" := (fvar x 8) (at level 1, format "x ⁸") : var_scope.
Notation "'·' ⁸" := (bvar 8 stt) (only parsing) : var_scope.
Notation "'·' ⁸" := (bvar 8 _) (only printing, format "· ⁸") : var_scope.
Notation "x ⁹" := (fvar x 9) (at level 1, format "x ⁹") : var_scope.
Notation "'·' ⁹" := (bvar 9 stt) (only parsing) : var_scope.
Notation "'·' ⁹" := (bvar 9 _) (only printing, format "· ⁹") : var_scope.
Notation "x ^ n" := (fvar x n) : var_scope.
Notation "x" := (fvar x 0) (only printing, at level 1, x at level 0) : var_scope.
Notation "'·' ^ n" := (bvar n _) (only printing, at level 30) : var_scope.
Notation "'·'" := bvar0 : var_scope.
(** Terms come in a family [T K], [K] the bound variables a term may
    have; the raw layer stores them as [{K & T K}], whose scope is [K]. *)
#[global] Instance sig_scope {T : nat -> Type} : TermScope {K & T K} | 0 := fun u => projT1 u.

(** ** Scoped adjustments *)

Record adj (T : nat -> Type) (N M : nat) : Type :=
  mk_adj { adj_raw : radj {K & T K}; adj_ok : Is_true_s (@scoped _ sig_scope N M adj_raw) }.

Arguments mk_adj {T N M} _ _.
Arguments adj_raw {T N M} _.
Arguments adj_ok {T N M} _.

Lemma adj_eq {T N M} (a b : adj T N M) : adj_raw a = adj_raw b -> a = b.
Proof. destruct a, b; cbn; intros ->; reflexivity. Qed.

(** Where an input goes: a variable, or a term [u] of scope [K] whose
    variables are moved by the adjustment [ρ] from [K]. *)
Inductive target (T : nat -> Type) (M : nat) : Type :=
| Rename (w : var M)
| Bind {K} (u : T K) (ρ : adj T K M).

Arguments Rename {T M} _.
Arguments Bind {T M K} _ _.

Definition to_target {T M} (t : target T M) : rtarget {K & T K} :=
  match t with
  | Rename w => RRename (var_raw w)
  | @Bind _ _ K u ρ => RBind (existT T K u) (adj_raw ρ)
  end.

Lemma to_target_wf {T M} (t : target T M) : result_wf M (rtarget_result (to_target t)) = true.
Proof.
  destruct t as [w|K u ρ]; cbn [to_target rtarget_result].
  - rewrite result_wf_inl; apply Is_true_s_elim, var_ok.
  - rewrite result_wf_inr; apply Is_true_s_elim, (adj_ok ρ).
Qed.

Section Indexed.

Context {T : nat -> Type}.

Local Abbreviation TT := {K & T K}.

Lemma adj_scoped {N M} (a : adj T N M) : scoped N M (adj_raw a) = true.
Proof. apply Is_true_s_elim, adj_ok. Qed.

Definition apply {N M} (a : adj T N M) (v : var N) : rresult TT := rapply (adj_raw a) (var_raw v).

Theorem apply_wf {N M} (a : adj T N M) (v : var N) : result_wf M (apply a v) = true.
Proof.
  apply (proj2 (proj1 (scoped_spec N M (adj_raw a)) (adj_scoped a))), Is_true_s_elim, var_ok.
Qed.

(** Applying an adjustment to a variable: a variable or a term. *)
Definition apply_var {N M} (a : adj T N M) (v : var N) : target T M :=
  match apply a v as r return result_wf M r = true -> target T M with
  | inl w => fun H => Rename (mk_var w (Is_true_s_intro H))
  | inr (x, ρ) => fun H => Bind (projT2 x) (mk_adj (T := T) (N := projT1 x) ρ (Is_true_s_intro H))
  end (apply_wf a v).

(** What a variable becomes, given what to make of a variable and of a
    term with its payload adjustment: the node [names] evaluates. *)
Definition eval {N M R} (f : var M -> R) (g : forall K, adj T K M -> T K -> R) (a : adj T N M) (v : var N) : R :=
  match apply_var a v with Rename w => f w | Bind u ρ => g _ ρ u end.

Lemma eval_rename {N M R} f g (a : adj T N M) v w : apply_var a v = Rename w -> @eval N M R f g a v = f w.
Proof. unfold eval; intros ->; reflexivity. Qed.

Lemma eval_bind {N M R} f g (a : adj T N M) v K (u : T K) ρ : apply_var a v = Bind u ρ -> @eval N M R f g a v = g K ρ u.
Proof. unfold eval; intros ->; reflexivity. Qed.

Lemma apply_var_rename {N M} (a : adj T N M) (v : var N) (w : var M) :
  rapply (adj_raw a) (var_raw v) = inl (var_raw w) -> apply_var a v = Rename w.
Proof.
  unfold apply_var; generalize (apply_wf a v); unfold apply; intros H E.
  revert H; rewrite E; intros H; f_equal; apply var_eq; reflexivity.
Qed.

(** Scoped adjustments are equal when they agree on the variables in
    scope. *)
Theorem extensionality {N M} (a b : adj T N M) : (forall v : var N, apply a v = apply b v) -> a = b.
Proof.
  intros H; apply adj_eq, (scoped_ext N M); try apply adj_scoped.
  intros v Hv; apply (H (mk_var v (Is_true_s_intro Hv))).
Qed.

Definition identity {N} : adj T N N := mk_adj ridentity (Is_true_s_intro (scoped_identity N)).

Definition compose {N M K} (a : adj T M K) (b : adj T N M) : adj T N K :=
  mk_adj (rcompose (adj_raw a) (adj_raw b))
    (Is_true_s_intro (scoped_compose N M K _ _ (adj_scoped a) (adj_scoped b))).

(** The primitive entries, from which the context forms below are built:
    an output entry for the bound label or a named one, and an input entry
    for the bound label or a named one. *)
Definition out_bound {N M} (a : adj T N M) : adj T N (S M) :=
  mk_adj (rpush_outer None (adj_raw a)) (Is_true_s_intro (scoped_push_outer_none N M _ (adj_scoped a))).

Definition out_free {N M} (x : label) (a : adj T N M) : adj T N M :=
  mk_adj (rpush_outer (Some x) (adj_raw a))
    (Is_true_s_intro (scoped_push_outer_some x N M _ (adj_scoped a))).

Definition in_bound {N M} (t : target T M) (a : adj T N M) : adj T (S N) M :=
  mk_adj (rpush_inner None (to_target t) (adj_raw a))
    (Is_true_s_intro (scoped_push_inner_none N M _ _ (adj_scoped a) (to_target_wf t))).

Definition in_free {N M} (x : label) (t : target T M) (a : adj T N M) : adj T N M :=
  mk_adj (rpush_inner (Some x) (to_target t) (adj_raw a))
    (Is_true_s_intro (scoped_push_inner_some x N M _ _ (adj_scoped a) (to_target_wf t))).

Lemma look_wf {K M} (r : adj T K M) (v : var K) :
  result_wf M (rtarget_result (rapply_target (adj_raw r) (RRename (var_raw v)))) = true.
Proof.
  pose proof (apply_wf r v) as H; unfold apply in H; unfold rapply_target.
  destruct (rapply (adj_raw r) (var_raw v)) as [w|[u ρ]]; exact H.
Qed.

(** An input entry sending the input to wherever [r] sends [v]. *)
Definition in_look_free {N M K} (x : label) (r : adj T K M) (v : var K) (a : adj T N M) : adj T N M :=
  mk_adj (rpush_inner (Some x) (rapply_target (adj_raw r) (RRename (var_raw v))) (adj_raw a))
    (Is_true_s_intro (scoped_push_inner_some x N M _ _ (adj_scoped a) (look_wf r v))).

Definition in_look_bound {N M K} (r : adj T K M) (v : var K) (a : adj T N M) : adj T (S N) M :=
  mk_adj (rpush_inner None (rapply_target (adj_raw r) (RRename (var_raw v))) (adj_raw a))
    (Is_true_s_intro (scoped_push_inner_none N M _ _ (adj_scoped a) (look_wf r v))).

Lemma apply_var_bind {N M K} (a : adj T N M) (v : var N) (u : T K) (b : adj T K M) :
  rapply (adj_raw a) (var_raw v) = inr (existT T K u, adj_raw b) ->
  apply_var a v = Bind u b.
Proof.
  unfold apply_var; generalize (apply_wf a v); unfold apply; intros H E.
  revert H; rewrite E; intros H; f_equal; apply adj_eq; reflexivity.
Qed.

Lemma apply_var_rename_inv {N M} (σ : adj T N M) (v : var N) (w : var M) :
  apply_var σ v = Rename w -> rapply (adj_raw σ) (var_raw v) = inl (var_raw w).
Proof.
  unfold apply_var; generalize (apply_wf σ v); unfold apply.
  destruct (rapply (adj_raw σ) (var_raw v)) as [w0|[u ρ]]; intros H E; [|discriminate].
  injection E as <-; reflexivity.
Qed.

(** [apply_var] is read off the raw result. *)
Lemma to_target_apply_var {N M} (a : adj T N M) (v : var N) :
  rtarget_result (to_target (apply_var a v)) = apply a v.
Proof. unfold apply_var; generalize (apply_wf a v); destruct (apply a v) as [w|[[K u] ρ]]; reflexivity. Qed.

Lemma apply_var_of {N M} (a : adj T N M) (v : var N) (t : target T M) :
  apply a v = rtarget_result (to_target t) -> apply_var a v = t.
Proof.
  intros E; unfold apply_var; generalize (apply_wf a v); rewrite E; intros H.
  destruct t as [w|K u ρ]; cbn; f_equal; first [apply var_eq; reflexivity|apply adj_eq; reflexivity].
Qed.

(** Where [a] renames the named variable [x⁽ⁱ⁾] to a named one. *)
Definition ren_at {N M} (a : adj T N M) (x : label) (i : nat) : option (label * nat) :=
  match apply a (fvar x i) with inl (mk_rvar (Some y) j) => Some (y, j) | _ => None end.

Lemma ren_at_some {N M} (a : adj T N M) x i y j :
  ren_at a x i = Some (y, j) <-> apply_var a (fvar x i) = Rename (fvar y j).
Proof.
  split.
  - unfold ren_at; destruct (apply a (fvar x i)) as [[[y'|] j']|] eqn:E; try discriminate.
    intros H; injection H as <- <-; apply apply_var_rename, E.
  - intros E; apply apply_var_rename_inv in E; unfold ren_at, apply; rewrite E; reflexivity.
Qed.

End Indexed.
(** ** Context forms

    Users write and see adjustments as context forms.

    - The full form [⟦ I \ O ⟧], or [⟦ I | Γ \ O | Γ[σ] ⟧] with a tail.
      [I] is the input context, innermost entry first: an input ([x], or
      [·] for the bound label) is sent to a variable ([x as v]), to a term
      ([x := u]), or, written alone, to the output in the same position
      among the outputs written alone.  [O] is the output context,
      innermost first: [y as a] declares a slot [a] that inputs refer to,
      and [y] alone a positional slot.  The tail [Γ] names the rest of the
      input context; [Γ[σ]] (or just [Γ]) is the rest of the output
      context, the adjustment [σ] applied to it.  Without them the tail is
      the identity.
    - The short form [⟦ I ⟧], or [⟦ I | σ ⟧] with a tail: an input
      written alone is a lift (the label in both contexts, linked), [x :=
      u] a substitution.  [⟦ · | σ ⟧] lifts [σ] under a binder, [⟦ x := u
      ⟧] substitutes [u] for [x], [⟦ · := u ⟧] instantiates.

    Variables [v] in [x as v] are in the scope of their entry's output, and
    so are terms [u] in [x := u], which get the identity payload.  [x :=
    u⟨| σ ⟩] gives [u], of any scope, the payload [σ] into that scope, and
    [x := u⟨ c ⟩] is [x := u⟨| ⟦ c ⟧ ⟩]. *)

(** A slot of an output context of [K] entries: a position in it,
    counting the outputs from the innermost, positional ones included.
    Inputs name slots ([x as a]) or give them by number
    ([x as (mk_slot K n stt)]); [names] reads either. *)
Record slot (K : nat) : Type := mk_slot { slot_ix : nat; slot_ok : Is_true_s (Nat.ltb slot_ix K) }.

Arguments slot_ix {K} _.

(** The name of a tail. *)
Inductive tname : Type := tname_tt.

(** The universe of the families of contexts, named so that the entries'
    instances below take their family in it too: an instance with a
    universe of its own would add a constraint between the two to every
    statement that elaborates a form before its family is known (as
    each form is, see [elab_form]). *)
Universe ctx_u.

Section Context.

Context {T : nat -> Type@{ctx_u}}.

(** A variable of an output's scope seen past a new innermost bound or
    named output: how an output context ([octx_probe]) gives its
    variables.  Outside the forms, this is [rn_var] of the weakening
    ([RenamingBase.rn_var_weaken_raw]). *)
#[local] Lemma shift_bound_ok {M} (v : var M) : Is_true_s (wf_var (S M) (shift_rvar (mk_rvar None 0) (var_raw v))).
Proof.
  apply Is_true_s_intro; pose proof (Is_true_s_elim (var_ok v)) as H.
  destruct v as [[[y|] i] Hv]; unfold shift_rvar, wf_var in *; cbn in *; [reflexivity|].
  apply Nat.ltb_lt in H; apply Nat.ltb_lt; lia.
Qed.

#[local] Lemma shift_free_ok {M} y (v : var M) : Is_true_s (wf_var M (shift_rvar (mk_rvar (Some y) 0) (var_raw v))).
Proof.
  apply Is_true_s_intro; pose proof (Is_true_s_elim (var_ok v)) as H.
  destruct v as [[[x|] i] Hv]; unfold shift_rvar, wf_var in *; cbn in *;
    [destruct (String.eqb y x && _); reflexivity|exact H].
Qed.

Definition vdummy {M} : var M := fvar EmptyString 0.

(** *** The short form *)

(** [sctx Nb Mb N M] goes from a tail [adj Nb Mb] to [adj N M].  A term
    [u] of [x := u] is in the scope [Mb] of its entry, with the identity
    payload; [x := u⟨| r ⟩] gives its payload [r] from the term's scope,
    and [x := u⟨ c ⟩] is [x := u⟨| ⟦ c ⟧ ⟩]. *)
Inductive sctx : nat -> nat -> nat -> nat -> Type :=
| SEmpty {N M} : sctx N M N M
| SLiftF {Nb Mb N M} (s : sctx Nb Mb N M) (x : label) : sctx Nb Mb N M
| SLiftB {Nb Mb N M} (s : sctx (S Nb) (S Mb) N M) : sctx Nb Mb N M
| SSubF {Nb Mb N M} (s : sctx Nb Mb N M) (x : label) (u : T Mb) : sctx Nb Mb N M
| SSubB {Nb Mb N M} (s : sctx (S Nb) Mb N M) (u : T Mb) : sctx Nb Mb N M
| SRenF {Nb Mb N M} (s : sctx Nb Mb N M) (x : label) (w : var Mb) : sctx Nb Mb N M
| SRenB {Nb Mb N M} (s : sctx (S Nb) Mb N M) (w : var Mb) : sctx Nb Mb N M
| SSubFA {Nb Mb N M} (s : sctx Nb Mb N M) (x : label) {K} (u : T K) (r : adj T K Mb) : sctx Nb Mb N M
| SSubBA {Nb Mb N M} (s : sctx (S Nb) Mb N M) {K} (u : T K) (r : adj T K Mb) : sctx Nb Mb N M
| SLookF {Nb Mb N M K} (s : sctx Nb Mb N M) (x : label) (w : var K) (r : adj T K Mb) : sctx Nb Mb N M
| SLookB {Nb Mb N M K} (s : sctx (S Nb) Mb N M) (w : var K) (r : adj T K Mb) : sctx Nb Mb N M.

Inductive sclosed (N M : nat) : Type :=
| STail {Nb Mb} (s : sctx Nb Mb N M) (σ : adj T Nb Mb).

Arguments STail {N M Nb Mb} s σ.

Fixpoint sctx_den {Nb Mb N M} (s : sctx Nb Mb N M) : adj T Nb Mb -> adj T N M :=
  match s in sctx Nb Mb N M return adj T Nb Mb -> adj T N M with
  | SEmpty => fun X => X
  | SLiftF s x => fun X => sctx_den s (in_free x (Rename (fvar x 0)) (out_free x X))
  | SLiftB s => fun X => sctx_den s (in_bound (Rename bvar0) (out_bound X))
  | SSubF s x u => fun X => sctx_den s (in_free x (Bind u identity) X)
  | SSubB s u => fun X => sctx_den s (in_bound (Bind u identity) X)
  | SRenF s x w => fun X => sctx_den s (in_free x (Rename w) X)
  | SRenB s w => fun X => sctx_den s (in_bound (Rename w) X)
  | SSubFA s x u r => fun X => sctx_den s (in_free x (Bind u r) X)
  | SSubBA s u r => fun X => sctx_den s (in_bound (Bind u r) X)
  | SLookF s x w r => fun X => sctx_den s (in_look_free x r w X)
  | SLookB s w r => fun X => sctx_den s (in_look_bound r w X)
  end.

(** *** The full form

    A slot is a position in the output context: [slot K] for an output
    context of [K] entries, innermost first.  The output context binds a
    name for each of its positions written [y as a], and input entries
    refer to slots by those names.  A term is in the output scope. *)

(** Input contexts, innermost entry first, built by adding entries on the
    outside: [ictx K M Nb N P] goes from a tail with [Nb] inputs to [N]
    inputs, into the output scope [M], with [K] slots and [P] positional
    entries. *)
Inductive ictx (K M : nat) : nat -> nat -> nat -> Type :=
| IEmpty {N} : ictx K M N N 0
| IPosF {Nb N P} (i : ictx K M Nb N P) (x : label) : ictx K M Nb N (S P)
| IPosB {Nb N P} (i : ictx K M (S Nb) N P) : ictx K M Nb N (S P)
| IRenF {Nb N P} (i : ictx K M Nb N P) (x : label) (c : slot K) : ictx K M Nb N P
| IRenB {Nb N P} (i : ictx K M (S Nb) N P) (c : slot K) : ictx K M Nb N P
| ISubF {Nb N P} (i : ictx K M Nb N P) (x : label) (u : T M) : ictx K M Nb N P
| ISubB {Nb N P} (i : ictx K M (S Nb) N P) (u : T M) : ictx K M Nb N P
| ISubFA {Nb N P} (i : ictx K M Nb N P) (x : label) {L} (u : T L) (r : adj T L M) : ictx K M Nb N P
| ISubBA {Nb N P} (i : ictx K M (S Nb) N P) {L} (u : T L) (r : adj T L M) : ictx K M Nb N P.

(** Output contexts, innermost entry first, over the input context: the
    indices are the positional outputs so far, the output scope at the
    outer edge of the entries so far, their number, and the tail name the
    input context uses, if any. *)
Inductive octx (K Nt N M P : nat) : nat -> nat -> nat -> option tname -> Type :=
| OEnd (i : ictx K M Nt N P) : octx K Nt N M P 0 M 0 None
| OEndT (g : tname) (i : ictx K M Nt N P) : octx K Nt N M P 0 M 0 (Some g)
| OPosF {Po J n b} (o : octx K Nt N M P Po J n b) (y : label) : octx K Nt N M P (S Po) J (S n) b
| OPosB {Po J n b} (o : octx K Nt N M P Po (S J) n b) : octx K Nt N M P (S Po) J (S n) b
| ONamF {Po J n b} (y : label) (k : slot K -> octx K Nt N M P Po J n b) : octx K Nt N M P Po J (S n) b
| ONamB {Po J n b} (k : slot K -> octx K Nt N M P Po (S J) n b) : octx K Nt N M P Po J (S n) b
| OShort (s : sctx Nt Nt N M) : octx K Nt N M P 0 Nt 0 None
| OShortT (c : sclosed N M) : octx K Nt N M P 0 Nt 0 None.

Arguments IEmpty {K M N}.
Arguments IPosF {K M Nb N P} i x.
Arguments IPosB {K M Nb N P} i.
Arguments IRenF {K M Nb N P} i x c.
Arguments IRenB {K M Nb N P} i c.
Arguments ISubF {K M Nb N P} i x u.
Arguments ISubB {K M Nb N P} i u.
Arguments ISubFA {K M Nb N P} i x {L} u r.
Arguments ISubBA {K M Nb N P} i {L} u r.
Arguments OEnd {K Nt N M P} i.
Arguments OEndT {K Nt N M P} g i.
Arguments OPosF {K Nt N M P Po J n b} o y.
Arguments OPosB {K Nt N M P Po J n b} o.
Arguments ONamF {K Nt N M P Po J n b} y k.
Arguments ONamB {K Nt N M P Po J n b} k.
Arguments OShort {K Nt N M P} s.
Arguments OShortT {K Nt N M P} c.

(** The input context over [X], with [env] the variables of the slots and
    [pos] those of the positional ones, both innermost first. *)
Fixpoint ictx_den {K M Nb N P} (i : ictx K M Nb N P) (env : list (var M))
  : list (var M) -> adj T Nb M -> adj T N M :=
  let f (c : slot K) := nth (slot_ix c) env vdummy in
  match i in ictx _ _ Nb N P return list (var M) -> adj T Nb M -> adj T N M with
  | IEmpty => fun _ X => X
  | @IPosF _ _ _ _ P i x => fun pos X => ictx_den i env pos (in_free x (Rename (nth P pos vdummy)) X)
  | @IPosB _ _ _ _ P i => fun pos X => ictx_den i env pos (in_bound (Rename (nth P pos vdummy)) X)
  | IRenF i x c => fun pos X => ictx_den i env pos (in_free x (Rename (f c)) X)
  | IRenB i c => fun pos X => ictx_den i env pos (in_bound (Rename (f c)) X)
  | ISubF i x u => fun pos X => ictx_den i env pos (in_free x (Bind u identity) X)
  | ISubB i u => fun pos X => ictx_den i env pos (in_bound (Bind u identity) X)
  | ISubFA i x u r => fun pos X => ictx_den i env pos (in_free x (Bind u r) X)
  | ISubBA i u r => fun pos X => ictx_den i env pos (in_bound (Bind u r) X)
  end.

(** The slot at position [n] of an output context of [K] entries. *)
Definition slot_at {K n} (H : S n <= K) : slot K := mk_slot K n (Is_true_s_intro (proj2 (Nat.ltb_lt n K) H)).

(** Where the entries inside [o] take a variable at its outer edge. *)
Fixpoint octx_probe {K Nt N M P Po J n b} (o : octx K Nt N M P Po J n b) : n <= K -> var J -> var M :=
  match o in octx _ _ _ _ _ _ J n _ return n <= K -> var J -> var M with
  | OEnd _ | OEndT _ _ => fun _ v => v
  | OPosF o y => fun H v => octx_probe o (Nat.lt_le_incl _ _ H) (mk_var _ (shift_free_ok y v))
  | OPosB o => fun H v => octx_probe o (Nat.lt_le_incl _ _ H) (mk_var _ (shift_bound_ok v))
  | ONamF y k => fun H v => octx_probe (k (slot_at H)) (Nat.lt_le_incl _ _ H) (mk_var _ (shift_free_ok y v))
  | ONamB k => fun H v => octx_probe (k (slot_at H)) (Nat.lt_le_incl _ _ H) (mk_var _ (shift_bound_ok v))
  | OShort _ | OShortT _ => fun _ _ => vdummy
  end.

(** The entries from the outermost in, over [X]: [env] collects the
    variables of the slots, [pos] those of the positional ones. *)
Fixpoint octx_den {K Nt N M P Po J n b} (o : octx K Nt N M P Po J n b)
  : n <= K -> list (var M) -> list (var M) -> adj T Nt J -> adj T N M :=
  match o in octx _ _ _ _ _ _ J n _
        return n <= K -> list (var M) -> list (var M) -> adj T Nt J -> adj T N M with
  | OEnd i | OEndT _ i => fun _ env pos X => ictx_den i env pos X
  | OPosF o y => fun H env pos X =>
      let a := octx_probe o (Nat.lt_le_incl _ _ H) (fvar y 0) in
      octx_den o (Nat.lt_le_incl _ _ H) (a :: env) (a :: pos) (out_free y X)
  | OPosB o => fun H env pos X =>
      let a := octx_probe o (Nat.lt_le_incl _ _ H) bvar0 in
      octx_den o (Nat.lt_le_incl _ _ H) (a :: env) (a :: pos) (out_bound X)
  | ONamF y k => fun H env pos X =>
      let o := k (slot_at H) in
      let a := octx_probe o (Nat.lt_le_incl _ _ H) (fvar y 0) in
      octx_den o (Nat.lt_le_incl _ _ H) (a :: env) pos (out_free y X)
  | ONamB k => fun H env pos X =>
      let o := k (slot_at H) in
      let a := octx_probe o (Nat.lt_le_incl _ _ H) bvar0 in
      octx_den o (Nat.lt_le_incl _ _ H) (a :: env) pos (out_bound X)
  | OShort s => fun _ _ _ X => sctx_den s X
  | OShortT (STail s σ) => fun _ _ _ _ => sctx_den s σ
  end.

Definition cform_id {K Nt N M P} (o : octx K Nt N M P P Nt K None) : adj T N M :=
  octx_den o (le_n K) nil nil identity.

(** With a tail: the output context's type records the tail name the
    input context used, which must be the one bound here. *)
Definition cform {K Nt Mt N M P} (o : forall g : tname, octx K Nt N M P P Mt K (Some g)) (σ : adj T Nt Mt) : adj T N M :=
  octx_den (o tname_tt) (le_n K) nil nil σ.

End Context.

Arguments IEmpty {T K M N}.
Arguments IPosF {T K M Nb N P} i x.
Arguments IPosB {T K M Nb N P} i.
Arguments IRenF {T K M Nb N P} i x c.
Arguments IRenB {T K M Nb N P} i c.
Arguments ISubF {T K M Nb N P} i x u.
Arguments ISubB {T K M Nb N P} i u.
Arguments ISubFA {T K M Nb N P} i x {L} u r.
Arguments ISubBA {T K M Nb N P} i {L} u r.
Arguments OEnd {T K Nt N M P} i.
Arguments OEndT {T K Nt N M P} g i.
Arguments OPosF {T K Nt N M P Po J n b} o y.
Arguments OPosB {T K Nt N M P Po J n b} o.
Arguments ONamF {T K Nt N M P Po J n b} y k.
Arguments ONamB {T K Nt N M P Po J n b} k.
Arguments OShort {T K Nt N M P} s.
Arguments OShortT {T K Nt N M P} c.
Arguments SEmpty {T N M}.
Arguments SLiftF {T Nb Mb N M} s x.
Arguments SLiftB {T Nb Mb N M} s.
Arguments SSubF {T Nb Mb N M} s x u.
Arguments SSubB {T Nb Mb N M} s u.
Arguments SRenF {T Nb Mb N M} s x w%_var.
Arguments SRenB {T Nb Mb N M} s w%_var.
Arguments SSubFA {T Nb Mb N M} s x {K} u r.
Arguments SSubBA {T Nb Mb N M} s {K} u r.
Arguments SLookF {T Nb Mb N M K} s x w%_var r.
Arguments SLookB {T Nb Mb N M K} s w%_var r.
Arguments STail {T N M Nb Mb} s σ.

(** *** Entries shared by both forms

    The input entries are written the same way in both forms; which form
    they build is decided by the type expected of them: an output context
    after [\] expects a full-form input context, and a context form with
    no [\] a short-form one. *)

Class CNil (C : Type) := cnil : C.
Class CEnt (C R : Type) := cent : C -> label -> R.
Class CBnd (C R : Type) := cbnd : C -> R.
Class CSub (U C R : Type) := csub : C -> label -> U -> R.
Class CSubB (U C R : Type) := csubb : C -> U -> R.
Class CSubA (T : nat -> Type) (M : nat) (C R : Type) := csuba : C -> label -> forall {L}, T L -> adj T L M -> R.
Class CSubBA (T : nat -> Type) (M : nat) (C R : Type) := csubba : C -> forall {L}, T L -> adj T L M -> R.
Class CRen (V C R : Type) := cren : C -> label -> V -> R.
Class CRenB (V C R : Type) := crenb : C -> V -> R.
#[export] Instance cnil_full {T : nat -> Type@{ctx_u}} {K M N} : CNil (@ictx T K M N N 0) := IEmpty.
#[export] Instance cnil_short {T : nat -> Type@{ctx_u}} {N M} : CNil (@sctx T N M N M) := SEmpty.
#[export] Instance cent_full {T : nat -> Type@{ctx_u}} {K M Nb N P} : CEnt (@ictx T K M Nb N P) (ictx K M Nb N (S P)) := IPosF.
#[export] Instance cent_short {T : nat -> Type@{ctx_u}} {Nb Mb N M} : CEnt (@sctx T Nb Mb N M) (sctx Nb Mb N M) := SLiftF.
#[export] Instance cbnd_full {T : nat -> Type@{ctx_u}} {K M Nb N P} : CBnd (@ictx T K M (S Nb) N P) (ictx K M Nb N (S P)) := IPosB.
#[export] Instance cbnd_short {T : nat -> Type@{ctx_u}} {Nb Mb N M} : CBnd (@sctx T (S Nb) (S Mb) N M) (sctx Nb Mb N M) := SLiftB.
#[export] Instance csub_full {T : nat -> Type@{ctx_u}} {K M Nb N P} : CSub (T M) (@ictx T K M Nb N P) (ictx K M Nb N P) := ISubF.
#[export] Instance csub_short {T : nat -> Type@{ctx_u}} {Nb Mb N M} : CSub (T Mb) (@sctx T Nb Mb N M) (sctx Nb Mb N M) := SSubF.
#[export] Instance csubb_full {T : nat -> Type@{ctx_u}} {K M Nb N P} : CSubB (T M) (@ictx T K M (S Nb) N P) (ictx K M Nb N P) := ISubB.
#[export] Instance csubb_short {T : nat -> Type@{ctx_u}} {Nb Mb N M} : CSubB (T Mb) (@sctx T (S Nb) Mb N M) (sctx Nb Mb N M) := SSubB.
#[export] Instance csuba_full {T : nat -> Type@{ctx_u}} {K M Nb N P} : CSubA T M (@ictx T K M Nb N P) (ictx K M Nb N P) := @ISubFA T K M Nb N P.
#[export] Instance csuba_short {T : nat -> Type@{ctx_u}} {Nb Mb N M} : CSubA T Mb (@sctx T Nb Mb N M) (sctx Nb Mb N M) := @SSubFA T Nb Mb N M.
#[export] Instance csubba_full {T : nat -> Type@{ctx_u}} {K M Nb N P} : CSubBA T M (@ictx T K M (S Nb) N P) (ictx K M Nb N P) := @ISubBA T K M Nb N P.
#[export] Instance csubba_short {T : nat -> Type@{ctx_u}} {Nb Mb N M} : CSubBA T Mb (@sctx T (S Nb) Mb N M) (sctx Nb Mb N M) := @SSubBA T Nb Mb N M.
#[export] Instance cren_full {T : nat -> Type@{ctx_u}} {K M Nb N P} : CRen (slot K) (@ictx T K M Nb N P) (ictx K M Nb N P) := IRenF.
#[export] Instance cren_short {T : nat -> Type@{ctx_u}} {Nb Mb N M} : CRen (var Mb) (@sctx T Nb Mb N M) (sctx Nb Mb N M) := SRenF.
#[export] Instance crenb_full {T : nat -> Type@{ctx_u}} {K M Nb N P} : CRenB (slot K) (@ictx T K M (S Nb) N P) (ictx K M Nb N P) := IRenB.
#[export] Instance crenb_short {T : nat -> Type@{ctx_u}} {Nb Mb N M} : CRenB (var Mb) (@sctx T (S Nb) Mb N M) (sctx Nb Mb N M) := SRenB.
(** *** Notation *)

Declare Custom Entry adj_in.
Declare Custom Entry adj_out.

(** Printing the constructors themselves, as [names] builds them. *)
Notation "i ; x" := (IPosF i x) (only printing, in custom adj_in at level 2, left associativity, x constr at level 0).
Notation "i ; '·'" := (IPosB i) (only printing, in custom adj_in at level 2, left associativity).
Notation "i ; x ':=' u" := (ISubF i x u) (only printing, in custom adj_in at level 2, left associativity, x constr at level 0, u constr at level 0).
Notation "i ; '·' ':=' u" := (ISubB i u) (only printing, in custom adj_in at level 2, left associativity, u constr at level 0).
Notation "x" := (IPosF IEmpty x) (only printing, in custom adj_in at level 1, x constr at level 0).
Notation "'·'" := (IPosB IEmpty) (only printing, in custom adj_in at level 1).
Notation "x 'as' v" := (IRenF IEmpty x v) (only printing, in custom adj_in at level 1, x constr at level 0, v constr at level 1).
Notation "'·' 'as' v" := (IRenB IEmpty v) (only printing, in custom adj_in at level 1, v constr at level 1).
Notation "x ':=' u" := (ISubF IEmpty x u) (only printing, in custom adj_in at level 1, x constr at level 0, u constr at level 0).
Notation "'·' ':=' u" := (ISubB IEmpty u) (only printing, in custom adj_in at level 1, u constr at level 0).
Notation "i ; x" := (SLiftF i x) (only printing, in custom adj_in at level 2, left associativity, x constr at level 0).
Notation "i ; '·'" := (SLiftB i) (only printing, in custom adj_in at level 2, left associativity).
Notation "x" := (SLiftF SEmpty x) (only printing, in custom adj_in at level 1, x constr at level 0).
Notation "'·'" := (SLiftB SEmpty) (only printing, in custom adj_in at level 1).
Notation "i ; x ':=' u" := (SSubF i x u) (only printing, in custom adj_in at level 2, left associativity, x constr at level 0, u constr at level 0).
Notation "i ; '·' ':=' u" := (SSubB i u) (only printing, in custom adj_in at level 2, left associativity, u constr at level 0).
Notation "x ':=' u" := (SSubF SEmpty x u) (only printing, in custom adj_in at level 1, x constr at level 0, u constr at level 0).
Notation "'·' ':=' u" := (SSubB SEmpty u) (only printing, in custom adj_in at level 1, u constr at level 0).
Notation "i ; x 'as' w" := (SRenF i x w) (only printing, in custom adj_in at level 2, left associativity, x constr at level 0, w constr at level 1).
Notation "i ; '·' 'as' w" := (SRenB i w) (only printing, in custom adj_in at level 2, left associativity, w constr at level 1).
Notation "x 'as' w" := (SRenF SEmpty x w) (only printing, in custom adj_in at level 1, x constr at level 0, w constr at level 1).
Notation "'·' 'as' w" := (SRenB SEmpty w) (only printing, in custom adj_in at level 1, w constr at level 1).
Notation "i ; x ':=' u '⟨' '|' r '⟩'" := (SSubFA i x u r) (only printing, in custom adj_in at level 2, left associativity, x constr at level 0, u constr at level 0, r constr at level 200, format "i ;  x  :=  u '⟨' '|'  r  '⟩'").
Notation "i ; '·' ':=' u '⟨' '|' r '⟩'" := (SSubBA i u r) (only printing, in custom adj_in at level 2, left associativity, u constr at level 0, r constr at level 200, format "i ;  ·  :=  u '⟨' '|'  r  '⟩'").
Notation "x ':=' u '⟨' '|' r '⟩'" := (SSubFA SEmpty x u r) (only printing, in custom adj_in at level 1, x constr at level 0, u constr at level 0, r constr at level 200, format "x  :=  u '⟨' '|'  r  '⟩'").
Notation "'·' ':=' u '⟨' '|' r '⟩'" := (SSubBA SEmpty u r) (only printing, in custom adj_in at level 1, u constr at level 0, r constr at level 200, format "·  :=  u '⟨' '|'  r  '⟩'").
Notation "i ; x ':=' u '⟨' '|' r '⟩'" := (ISubFA i x u r) (only printing, in custom adj_in at level 2, left associativity, x constr at level 0, u constr at level 0, r constr at level 200, format "i ;  x  :=  u '⟨' '|'  r  '⟩'").
Notation "i ; '·' ':=' u '⟨' '|' r '⟩'" := (ISubBA i u r) (only printing, in custom adj_in at level 2, left associativity, u constr at level 0, r constr at level 200, format "i ;  ·  :=  u '⟨' '|'  r  '⟩'").
Notation "x ':=' u '⟨' '|' r '⟩'" := (ISubFA IEmpty x u r) (only printing, in custom adj_in at level 1, x constr at level 0, u constr at level 0, r constr at level 200, format "x  :=  u '⟨' '|'  r  '⟩'").
Notation "'·' ':=' u '⟨' '|' r '⟩'" := (ISubBA IEmpty u r) (only printing, in custom adj_in at level 1, u constr at level 0, r constr at level 200, format "·  :=  u '⟨' '|'  r  '⟩'").
Notation "i ; x ':=' u '⟨' c '⟩'" := (SSubFA i x u (cform_id c)) (only printing, in custom adj_in at level 2, left associativity, x constr at level 0, u constr at level 0, c custom adj_out at level 4, format "i ;  x  :=  u '⟨'  c  '⟩'").
Notation "i ; '·' ':=' u '⟨' c '⟩'" := (SSubBA i u (cform_id c)) (only printing, in custom adj_in at level 2, left associativity, u constr at level 0, c custom adj_out at level 4, format "i ;  ·  :=  u '⟨'  c  '⟩'").
Notation "x ':=' u '⟨' c '⟩'" := (SSubFA SEmpty x u (cform_id c)) (only printing, in custom adj_in at level 1, x constr at level 0, u constr at level 0, c custom adj_out at level 4, format "x  :=  u '⟨'  c  '⟩'").
Notation "'·' ':=' u '⟨' c '⟩'" := (SSubBA SEmpty u (cform_id c)) (only printing, in custom adj_in at level 1, u constr at level 0, c custom adj_out at level 4, format "·  :=  u '⟨'  c  '⟩'").
Notation "i ; x ':=' u '⟨' c '⟩'" := (ISubFA i x u (cform_id c)) (only printing, in custom adj_in at level 2, left associativity, x constr at level 0, u constr at level 0, c custom adj_out at level 4, format "i ;  x  :=  u '⟨'  c  '⟩'").
Notation "i ; '·' ':=' u '⟨' c '⟩'" := (ISubBA i u (cform_id c)) (only printing, in custom adj_in at level 2, left associativity, u constr at level 0, c custom adj_out at level 4, format "i ;  ·  :=  u '⟨'  c  '⟩'").
Notation "x ':=' u '⟨' c '⟩'" := (ISubFA IEmpty x u (cform_id c)) (only printing, in custom adj_in at level 1, x constr at level 0, u constr at level 0, c custom adj_out at level 4, format "x  :=  u '⟨'  c  '⟩'").
Notation "'·' ':=' u '⟨' c '⟩'" := (ISubBA IEmpty u (cform_id c)) (only printing, in custom adj_in at level 1, u constr at level 0, c custom adj_out at level 4, format "·  :=  u '⟨'  c  '⟩'").
Notation "i ; x 'as' w '⟨' '|' r '⟩'" := (SLookF i x w r) (in custom adj_in at level 2, left associativity, x constr at level 0, w constr at level 1, r constr at level 200, format "i ;  x  as  w '⟨' '|'  r  '⟩'").
Notation "i ; '·' 'as' w '⟨' '|' r '⟩'" := (SLookB i w r) (in custom adj_in at level 2, left associativity, w constr at level 1, r constr at level 200, format "i ;  ·  as  w '⟨' '|'  r  '⟩'").
Notation "x 'as' w '⟨' '|' r '⟩'" := (SLookF SEmpty x w r) (in custom adj_in at level 1, x constr at level 0, w constr at level 1, r constr at level 200, format "x  as  w '⟨' '|'  r  '⟩'").
Notation "'·' 'as' w '⟨' '|' r '⟩'" := (SLookB SEmpty w r) (in custom adj_in at level 1, w constr at level 1, r constr at level 200, format "·  as  w '⟨' '|'  r  '⟩'").
Notation "i" := (OShort i) (only printing, in custom adj_out at level 3, i custom adj_in at level 2).
Notation "'\'" := (OEnd IEmpty) (only printing, in custom adj_out at level 3).
Notation "'\' y" := (OPosF (OEnd IEmpty) y) (only printing, in custom adj_out at level 3, y constr at level 0).
Notation "'\' y 'as' a" := (ONamF y (fun a => OEnd IEmpty)) (only printing, in custom adj_out at level 3, y constr at level 0, a name).
Notation "'\' '·'" := (OPosB (OEnd IEmpty)) (only printing, in custom adj_out at level 3).
Notation "'\' '·' 'as' a" := (ONamB (fun a => OEnd IEmpty)) (only printing, in custom adj_out at level 3, a name).
Notation "'|' g '\' y" := (OPosF (OEndT g IEmpty) y) (only printing, in custom adj_out at level 3, g constr at level 200, y constr at level 0).
Notation "'|' g '\' y 'as' a" := (ONamF y (fun a => OEndT g IEmpty)) (only printing, in custom adj_out at level 3, g constr at level 200, y constr at level 0, a name).
Notation "'|' g '\' '·'" := (OPosB (OEndT g IEmpty)) (only printing, in custom adj_out at level 3, g constr at level 200).
Notation "'|' g '\' '·' 'as' a" := (ONamB (fun a => OEndT g IEmpty)) (only printing, in custom adj_out at level 3, g constr at level 200, a name).
Notation "'|' g '\'" := (OEndT g IEmpty) (only printing, in custom adj_out at level 3, g constr at level 200).


Notation "i ; x" := (cent i x) (in custom adj_in at level 2, left associativity, x constr at level 0).
Notation "i ; x 'as' v" := (cren i x v) (in custom adj_in at level 2, left associativity, x constr at level 0, v constr at level 1).
Notation "i ; x ':=' u" := (csub i x u) (in custom adj_in at level 2, left associativity, x constr at level 0, u constr at level 0).
Notation "i ; '·'" := (cbnd i) (in custom adj_in at level 2, left associativity).
Notation "i ; '·' 'as' v" := (crenb i v) (in custom adj_in at level 2, left associativity, v constr at level 1).
Notation "i ; '·' ':=' u" := (csubb i u) (in custom adj_in at level 2, left associativity, u constr at level 0).
Notation "x" := (cent cnil x) (in custom adj_in at level 1, x constr at level 0).
Notation "x 'as' v" := (cren cnil x v) (in custom adj_in at level 1, x constr at level 0, v constr at level 1).
Notation "x ':=' u" := (csub cnil x u) (in custom adj_in at level 1, x constr at level 0, u constr at level 0).
Notation "'·'" := (cbnd cnil) (in custom adj_in at level 1).
Notation "'·' 'as' v" := (crenb cnil v) (in custom adj_in at level 1, v constr at level 1).
Notation "'·' ':=' u" := (csubb cnil u) (in custom adj_in at level 1, u constr at level 0).

Notation "i ; x ':=' u '⟨' '|' r '⟩'" := (csuba i x u r) (in custom adj_in at level 2, left associativity, x constr at level 0, u constr at level 0, r constr at level 200).
Notation "i ; '·' ':=' u '⟨' '|' r '⟩'" := (csubba i u r) (in custom adj_in at level 2, left associativity, u constr at level 0, r constr at level 200).
Notation "x ':=' u '⟨' '|' r '⟩'" := (csuba cnil x u r) (in custom adj_in at level 1, x constr at level 0, u constr at level 0, r constr at level 200).
Notation "'·' ':=' u '⟨' '|' r '⟩'" := (csubba cnil u r) (in custom adj_in at level 1, u constr at level 0, r constr at level 200).

Notation "i ; x ':=' u '⟨' c '⟩'" := (csuba i x u (cform_id c)) (in custom adj_in at level 2, left associativity, x constr at level 0, u constr at level 0, c custom adj_out at level 4).
Notation "i ; '·' ':=' u '⟨' c '⟩'" := (csubba i u (cform_id c)) (in custom adj_in at level 2, left associativity, u constr at level 0, c custom adj_out at level 4).
Notation "x ':=' u '⟨' c '⟩'" := (csuba cnil x u (cform_id c)) (in custom adj_in at level 1, x constr at level 0, u constr at level 0, c custom adj_out at level 4).
Notation "'·' ':=' u '⟨' c '⟩'" := (csubba cnil u (cform_id c)) (in custom adj_in at level 1, u constr at level 0, c custom adj_out at level 4).

Notation "o ; y" := (OPosF o y) (in custom adj_out at level 4, left associativity, y constr at level 0).
Notation "o ; y 'as' a" := (ONamF y (fun a => o)) (in custom adj_out at level 4, left associativity, y constr at level 0, a name).
Notation "o ; '·'" := (OPosB o) (in custom adj_out at level 4, left associativity).
Notation "o ; '·' 'as' a" := (ONamB (fun a => o)) (in custom adj_out at level 4, left associativity, a name).
Notation "i" := (OShort i) (in custom adj_out at level 3, i custom adj_in at level 2).
Notation "i '|' σ" := (OShortT (Nt:=0) (STail i σ)) (in custom adj_out at level 3, i custom adj_in at level 2, σ constr at level 200).
Notation "'|' σ" := (OShortT (Nt:=0) (STail cnil σ)) (in custom adj_out at level 3, σ constr at level 200).
Notation "i '\'" := (OEnd i) (in custom adj_out at level 3, i custom adj_in at level 2).
Notation "i '\' y" := (OPosF (OEnd i) y) (in custom adj_out at level 3, i custom adj_in at level 2, y constr at level 0).
Notation "i '\' y 'as' a" := (ONamF y (fun a => OEnd i)) (in custom adj_out at level 3, i custom adj_in at level 2, y constr at level 0, a name).
Notation "i '\' '·'" := (OPosB (OEnd i)) (in custom adj_out at level 3, i custom adj_in at level 2).
Notation "i '\' '·' 'as' a" := (ONamB (fun a => OEnd i)) (in custom adj_out at level 3, i custom adj_in at level 2, a name).
Notation "'\'" := (OEnd cnil) (in custom adj_out at level 3).
Notation "'\' y" := (OPosF (OEnd cnil) y) (in custom adj_out at level 3, y constr at level 0).
Notation "'\' y 'as' a" := (ONamF y (fun a => OEnd cnil)) (in custom adj_out at level 3, y constr at level 0, a name).
Notation "'\' '·'" := (OPosB (OEnd cnil)) (in custom adj_out at level 3).
Notation "'\' '·' 'as' a" := (ONamB (fun a => OEnd cnil)) (in custom adj_out at level 3, a name).
Notation "i '|' g '\'" := (OEndT g i) (in custom adj_out at level 3, i custom adj_in at level 2, g constr at level 200).
Notation "i '|' g '\' y" := (OPosF (OEndT g i) y) (in custom adj_out at level 3, i custom adj_in at level 2, g constr at level 200, y constr at level 0).
Notation "i '|' g '\' y 'as' a" := (ONamF y (fun a => OEndT g i)) (in custom adj_out at level 3, i custom adj_in at level 2, g constr at level 200, y constr at level 0, a name).
Notation "i '|' g '\' '·'" := (OPosB (OEndT g i)) (in custom adj_out at level 3, i custom adj_in at level 2, g constr at level 200).
Notation "i '|' g '\' '·' 'as' a" := (ONamB (fun a => OEndT g i)) (in custom adj_out at level 3, i custom adj_in at level 2, g constr at level 200, a name).
Notation "'|' g '\'" := (OEndT g cnil) (in custom adj_out at level 3, g constr at level 200).
Notation "'|' g '\' y" := (OPosF (OEndT g cnil) y) (in custom adj_out at level 3, g constr at level 200, y constr at level 0).
Notation "'|' g '\' y 'as' a" := (ONamF y (fun a => OEndT g cnil)) (in custom adj_out at level 3, g constr at level 200, y constr at level 0, a name).
Notation "'|' g '\' '·'" := (OPosB (OEndT g cnil)) (in custom adj_out at level 3, g constr at level 200).
Notation "'|' g '\' '·' 'as' a" := (ONamB (fun a => OEndT g cnil)) (in custom adj_out at level 3, g constr at level 200, a name).

(** A context form is elaborated on its own, with its entries' instances
    found then: its output context, [\\] or not, fixes the form of every
    entry. Left to the end of the whole term, the instances of all the
    forms of a chain [⟦ … ⟧ ⨾ ⟦ … ⟧ ⨾ …] would be one search, its goals
    linked through the scopes the forms share, and that search is
    quadratic in its number of goals. The term built is the same. *)
Ltac2 elab_form (c : Ltac2.Init.preterm) : Ltac2.Init.unit :=
  let t := Ltac2.Constr.Pretype.pretype Ltac2.Constr.Pretype.Flags.open_constr_flags_with_tc
             (Ltac2.Constr.Pretype.expected_oftype (Ltac2.Control.goal ())) c in
  (* [t] has the goal's type, as it was elaborated against it *)
  Ltac2.Std.exact_no_check t.

Notation "⟦ c ⟧" := (cform_id ltac2:(elab_form c)) (only parsing, c custom adj_out at level 4).
Notation "⟦ c | g [ σ ] ⟧" := (cform (fun g => ltac2:(elab_form c)) σ)
  (only parsing, c custom adj_out at level 4, g name, σ constr at level 200).
Notation "⟦ c | g ⟧" := (cform (fun g => ltac2:(elab_form c)) identity) (only parsing, c custom adj_out at level 4, g name).
Notation "⟦ c ⟧" := (cform_id c) (only printing, c custom adj_out at level 4, format "⟦  c  ⟧").
Notation "⟦ c | g [ σ ] ⟧" := (cform (fun g => c) σ)
  (only printing, c custom adj_out at level 4, g name, σ constr at level 200, format "⟦  c  |  g [ σ ]  ⟧").
Notation "⟦ c | g ⟧" := (cform (fun g => c) identity) (only printing, c custom adj_out at level 4, g name, format "⟦  c  |  g  ⟧").
Notation "⟦ ⟧" := identity (format "⟦ ⟧").

(** The rewrite database [names] uses besides normalising adjustments:
    the substitution library ([Subst]) adds its laws. *)
Create Rewrite HintDb names_pre.
Create Rewrite HintDb names_node.

Declare Scope adj_scope.
Delimit Scope adj_scope with adj.
Bind Scope adj_scope with adj.
(** Composition in diagrammatic order: [a ⨾ b] is [a], then [b]. *)
Notation "a ⨾ b" := (compose b a) (at level 40, left associativity) : adj_scope.
Global Open Scope adj_scope.

(** Going under a binder, bound or named. *)
Abbreviation lift a := ⟦ · | a ⟧ (only parsing).
Abbreviation lift_free x a := ⟦ x | a ⟧ (only parsing).

Section Laws.

Context {T : nat -> Type}.

Lemma adj_raw_lift {N M} (a : adj T N M) : adj_raw (lift a) = rlift None (adj_raw a).
Proof. reflexivity. Qed.

Lemma adj_raw_lift_free {N M} x (a : adj T N M) : adj_raw (lift_free x a) = rlift (Some x) (adj_raw a).
Proof. reflexivity. Qed.

(** ** Laws *)

Theorem compose_identity_l {N M} (a : adj T N M) : compose identity a = a.
Proof. apply adj_eq, rcompose_identity_l. Qed.

Theorem compose_identity_r {N M} (a : adj T N M) : compose a identity = a.
Proof. apply adj_eq, rcompose_identity_r. Qed.

Theorem compose_assoc {N M K L} (a : adj T K L) (b : adj T M K) (c : adj T N M) :
  compose a (compose b c) = compose (compose a b) c.
Proof. apply adj_eq, rcompose_assoc. Qed.

Theorem lift_identity {N} : lift (@identity T N) = identity.
Proof. apply adj_eq; rewrite adj_raw_lift; apply rlift_identity. Qed.

Theorem lift_compose {N M K} (a : adj T M K) (b : adj T N M) :
  compose (lift a) (lift b) = lift (compose a b).
Proof. apply adj_eq; cbn [adj_raw compose]; rewrite !adj_raw_lift; apply rlift_compose. Qed.

Theorem lift_free_compose {N M K} x (a : adj T M K) (b : adj T N M) :
  compose (lift_free x a) (lift_free x b) = lift_free x (compose a b).
Proof. apply adj_eq; cbn [adj_raw compose]; rewrite !adj_raw_lift_free; apply rlift_compose. Qed.

(** ** Closed adjustments

    An adjustment from no bound variables to none, used at scope [N]: it
    is lifted [N] times (its payloads' tails follow the scope). *)

Fixpoint at_scope {N} : adj T 0 0 -> adj T N N :=
  match N with
  | O => fun a => a
  | S N' => fun a => lift (@at_scope N' a)
  end.

Theorem lift_at_scope {N} (a : adj T 0 0) : lift (@at_scope N a) = @at_scope (S N) a.
Proof. reflexivity. Qed.

Theorem at_scope_compose {N} (a b : adj T 0 0) :
  compose (@at_scope N a) (at_scope b) = at_scope (compose a b).
Proof. induction N as [|N IH]; [reflexivity|]; cbn [at_scope]; rewrite lift_compose, IH; reflexivity. Qed.

End Laws.

(** ** Sharing

    [share r := a in b] is [b] with [r] standing for [a]: the way an
    adjustment that would repeat a sub-adjustment, typically a payload
    several terms have, writes it once.  It binds adjustments only, and
    means the same as [b] with [a] for [r] ([share_eq]). *)

Section Share.

Context {T : nat -> Type}.

Definition share {N M K L} (a : adj T K L) (f : adj T K L -> adj T N M) : adj T N M := f a.

Theorem share_eq {N M K L} (a : adj T K L) (f : adj T K L -> adj T N M) : share a f = f a.
Proof. reflexivity. Qed.

End Share.

(** ** The interface is opaque

    Adjustments are used only through the constructors above and their
    laws: nothing reduces them, so [cbn] and [simpl] leave them as they
    are written, and a [subst] is never blocked on one.  [names] (and the
    library's own proofs, with [Transparent]) look inside. *)

#[global] Opaque identity compose out_bound out_free in_bound in_free cform cform_id at_scope share.

Notation "'share' r ':=' a 'in' b" := (share a (fun r => b))
  (at level 200, r name, a at level 200, b at level 200, format "'[v' 'share'  r  ':='  a  'in' '/' b ']'")
  : adj_scope.
